"""Opt-in Lean replay of the ontology trace and the ResolutionControl results.

Run after building FepSketches. Redirect stdout to retain the JSON receipt.
The two probes use the existing workspace without rebuilding its imports.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Any

from fep_formal.bridge import ontology_trace
from fep_formal.catalogue.generation import fep_all_projection_drift
from fep_formal.formal import formal_aggregate_drift, formal_projection_drift
from fep_formal.lean_source import (
    LEAN_THEOREM_RE,
    is_lean_qualified_name,
    lean_code_without_comments,
)
from fep_formal.output.fsutil import sha256_bytes
from fep_formal.verification import formalism_audit as audit
from fep_formal.verification._jsonutil import load_strict_json
from fep_formal.verification._subprocess import run_process_group
from fep_formal.verification._toolchain import (
    find_executable,
    lean_version_matches_pin,
    toolchain_identity,
)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = ROOT / "lean"
CONTROL = HERE / "ResolutionControl.lean"
THEOREMS = (
    "score_interval",
    "strict_step",
    "band_totals",
    "band_regret",
    "eventual_band",
    "bands_overlap",
    "gain_bracket",
    "band_accuracy",
    "uniform_value",
    "gain_isGLB",
    "policy_gain",
    "cash_narrow",
    "cash_gain",
    "cash_value",
    "cash_unattained",
    "cash_stationary",
    "cash_no_solution",
    "halving_bill",
    "halving_optimal",
    "adaptive_gap",
    "strict_choice",
    "finite_regret",
    "sublinear_budget",
)


def _digest(data: object) -> str:
    return sha256_bytes(
        json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
    )


def _messages(path: Path, output: str) -> dict[int, str]:
    """Require exactly one Lean information message on each probe command line."""
    messages: dict[int, str] = {}
    for line in output.splitlines():
        if not line.strip():
            continue
        message = load_strict_json(line)
        if not isinstance(message, dict) or message.get("severity") != "information":
            raise ValueError(f"{path.name}: unexpected Lean diagnostic: {line[:1024]}")
        number = message["pos"]["line"]
        data = message["data"]
        if (
            Path(message["fileName"]).resolve() != path
            or type(number) is not int
            or number in messages
            or not isinstance(data, str)
            or not data.strip()
            or "sorryAx" in data
        ):
            raise ValueError(f"{path.name}: invalid Lean message on line {number}")
        messages[number] = data
    return messages


def _probe(
    lake: str, path: Path, source: bytes, names: tuple[str, ...]
) -> tuple[dict[str, tuple[str, ...]], dict[str, str]]:
    commands = [f"#check {name}" for name in names]
    commands.extend(f"#print axioms {name}" for name in names)
    first = source.count(b"\n") + 2
    probe = source + b"\n" + ("\n".join(commands) + "\n").encode()
    path.write_bytes(probe)
    result = run_process_group(
        [
            lake,
            *audit._LAKE_OPTIONS,
            "env",
            "lean",
            "-DwarningAsError=true",
            "--json",
            "-R",
            str(path.parent),
            str(path),
        ],
        cwd=LEAN,
        env={**audit._audit_env(LEAN), "TMPDIR": str(path.parent)},
        timeout=300,
    )
    if result.returncode or result.stderr.strip():
        raise ValueError(
            f"{path.name}: Lean exit {result.returncode}: "
            f"{result.stderr[:1000]} {result.stdout[:1000]}"
        )
    messages = _messages(path, result.stdout)
    if set(messages) != set(range(first, first + len(commands))):
        raise ValueError(f"{path.name}: missing or unexpected Lean output lines")
    axiom_lines = []
    for number, name in enumerate(names, first):
        checked = messages[number].split()[0].partition(".{")[0]
        evidence = messages[number + len(names)]
        if checked != name or not evidence.startswith(f"'{name}' "):
            raise ValueError(f"{path.name}: mismatched declaration for {name}")
        axiom_lines.append(evidence)
    axioms, errors = audit.parse_axiom_output("\n".join(axiom_lines), expected=names)
    if errors or set(axioms) != set(names):
        raise ValueError(f"{path.name}: invalid axiom reports: {errors}")
    for name, dependencies in axioms.items():
        unexpected = set(dependencies) - audit._ALLOWED_AXIOMS
        if unexpected:
            raise ValueError(f"{name}: unapproved axioms: {sorted(unexpected)}")
    return axioms, {
        "probe_sha256": sha256_bytes(probe),
        "messages_sha256": _digest(messages),
    }


def verify() -> dict[str, Any]:
    """Resolve the full current union, then check the supplement in isolation."""
    lake = find_executable("lake", LEAN)
    if not lake:
        raise ValueError("Lake unavailable")
    pins = toolchain_identity(LEAN)
    version, error = audit._probe_lean_version(lake, LEAN)
    if (
        error
        or not all(pins.values())
        or not lean_version_matches_pin(version, pins["lean_toolchain"])
    ):
        raise ValueError(error or "missing or mismatched Lean workspace identity")
    drift = (
        *formal_aggregate_drift(ROOT),
        *formal_projection_drift(ROOT),
        *fep_all_projection_drift(ROOT),
    )
    if drift:
        raise ValueError(f"stale Lean projections: {drift}")
    trace = ontology_trace(project_root=ROOT)
    declarations = trace["declarations"]
    names = tuple(sorted(declarations))
    modules = sorted({row["module"] for row in declarations.values()})
    if len(names) != 179 or trace["counts"]["symbols"] != len(names):
        raise ValueError("review the changed ontology declaration inventory")
    if not all(is_lean_qualified_name(n) for n in (*names, *modules)) or not all(
        m.startswith("FepSketches.") for m in modules
    ):
        raise ValueError("invalid trace module or declaration name")
    header = "module\n" + "".join(f"import {m}\n" for m in modules)
    source = CONTROL.read_bytes()
    if (
        tuple(LEAN_THEOREM_RE.findall(lean_code_without_comments(source.decode())))
        != THEOREMS
    ):
        raise ValueError("review the changed ResolutionControl theorem inventory")
    supplement = tuple(f"FEPComposed.ResolutionControl.{name}" for name in THEOREMS)
    if set(names).intersection(supplement):
        raise ValueError("duplicate declaration across probes")
    _, primary, evidence = audit.build_formalism_probe(ROOT)
    with TemporaryDirectory(prefix="ontology-trace-") as directory:
        scratch = Path(directory).resolve()
        traced, main = _probe(
            lake, scratch / "OntologyTrace.lean", header.encode(), names
        )
        extra, control = _probe(lake, scratch / CONTROL.name, source, supplement)
    if CONTROL.read_bytes() != source:
        raise ValueError("ResolutionControl.lean changed during verification")
    return {
        "schema": "fep-formal/ontology-trace-native/v1",
        "scope": "Declaration resolution and axiom inventory in the prepared workspace. No rebuild, semantic equivalence or model execution is certified.",
        "toolchain": pins,
        "lean_version": version,
        "trace_sha256": _digest(trace),
        "binding_sha256": trace["binding_sha256"],
        "methods_sha256": trace["methods_sha256"],
        "exchange_sha256": trace["exchange_sha256"],
        "control_source_sha256": sha256_bytes(source),
        "trace_counts": trace["counts"],
        "modules": modules,
        "module_count": len(modules),
        "outside_formalism_probe": sorted(set(names).difference(primary, evidence)),
        "supplement": supplement,
        "checked": len(traced) + len(extra),
        "probes": {"ontology": main, "resolution_control": control},
        "axiom_policy_version": audit._AXIOM_POLICY_VERSION,
        "allowed_axioms": sorted(audit._ALLOWED_AXIOMS),
        "axioms": {**traced, **extra},
    }


if __name__ == "__main__":
    try:
        receipt = verify()
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        print(f"Ontology verification failed: {error}", file=sys.stderr)
        raise SystemExit(1) from error
    print(json.dumps(receipt, indent=2, sort_keys=True))
