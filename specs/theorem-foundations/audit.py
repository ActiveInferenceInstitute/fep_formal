"""Inventory every theorem in the built Lean library and live Lean research modules."""

from __future__ import annotations

import argparse
import csv
import io
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from links import OWNERS, linked_evidence
from profiles import CERTIFICATES, PROGRAM, Tag, check_limits, limits, parse, totals
from research import compile_research, modules, omission

from fep_formal.catalogue.generation import fep_all_projection_drift
from fep_formal.formal import formal_aggregate_drift, formal_projection_drift
from fep_formal.lean_source import (
    formal_import_graph,
    is_lean_qualified_name,
    lean_code_without_comments,
)
from fep_formal.output.fsutil import atomic_write_text, sha256_file
from fep_formal.verification import formalism_audit as native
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
TEMPLATE = HERE / "Inventory.lean"
POLICY = HERE / "choice-limits.json"


def snapshot() -> tuple[
    dict[str, Path], dict[str, Path], dict[str, str], dict[str, str]
]:
    """Identify physical sources once. Generated library copies have canonical owners."""
    drift = (
        *formal_aggregate_drift(ROOT),
        *formal_projection_drift(ROOT),
        *fep_all_projection_drift(ROOT),
    )
    if drift:
        raise ValueError(f"stale library projections: {drift}")
    graph = formal_import_graph(ROOT)
    kernel = {
        m: Path("lean", *m.split(".")).with_suffix(".lean")
        for m in ("FepSketches", *graph.order)
    }
    files = sorted(
        p.relative_to(ROOT)
        for directory in ("specs", "tests")
        for p in (ROOT / directory).rglob("*.lean")
    )
    other = modules(files)
    if set(other) & set(kernel):
        raise ValueError("research module shadows a library module")
    omitted = {str(p): reason for p in files if (reason := omission(p))}
    all_lean = {p.relative_to(ROOT) for p in (LEAN / "FepSketches").rglob("*.lean")}
    if set(kernel.values()) != all_lean | {Path("lean/FepSketches.lean")}:
        raise ValueError("unreviewed Lean workspace files")
    inputs = [
        *kernel.values(),
        *OWNERS,
        *(
            p.relative_to(ROOT)
            for p in (ROOT / "src/fep_formal/formal").rglob("*.lean")
        ),
        *files,
        Path("lean/lakefile.lean"),
        Path("lean/lean-toolchain"),
        Path("lean/lake-manifest.json"),
        *(p.relative_to(ROOT) for p in HERE.glob("*.py")),
    ]
    if POLICY.exists():
        inputs.append(POLICY.relative_to(ROOT))
    hashes = {}
    for path in sorted(inputs):
        if (ROOT / path).resolve() != ROOT / path or not (ROOT / path).is_file():
            raise ValueError(f"invalid inventory input: {path}")
        hashes[path.as_posix()] = sha256_file(ROOT / path)
    return kernel, other, omitted, hashes


def _run(command: list[str], env: dict[str, str], cwd: Path, timeout: int = 900) -> str:
    result = run_process_group(command, cwd=cwd, timeout=timeout, env=env)
    if result.returncode or result.stderr.strip():
        raise ValueError(
            f"{command[0]} failed: {(result.stdout + result.stderr)[-3000:]}"
        )
    return result.stdout


def prepare(kernel: dict[str, Path]) -> tuple[str, dict[str, str], Tag]:
    pins = toolchain_identity(LEAN)
    lake = find_executable("lake", LEAN)
    lean = find_executable("lean", LEAN)
    if not lake or not lean or not all(pins.values()):
        raise ValueError("missing pinned Lean or Lake")
    env = native._audit_env(LEAN)
    # Bound parallel elaboration when the audit shares a runner with other checks.
    env["LEAN_NUM_THREADS"] = "2"
    version, error = native._probe_lean_version(lake, LEAN)
    if (
        error
        or not lean_version_matches_pin(version, pins["lean_toolchain"])
        or _run([lean, "--version"], env, LEAN).strip() != version
    ):
        raise ValueError(error or "Lean compiler version mismatch")
    mathlib = LEAN / ".lake/packages/mathlib"
    if (
        _run(["git", "rev-parse", "HEAD"], env, mathlib).strip()
        != pins["mathlib_revision"]
    ):
        raise ValueError("Mathlib checkout does not match Lake")
    args = [lake, *native._LAKE_OPTIONS]
    # Lake's default glob can pick up another local test's temporary probe.
    # Build exactly the source roster that will be inspected.
    _run(
        [*args, "build", *("+" + module for module in sorted(kernel))], env, LEAN, 5400
    )
    paths = _run([*args, "env", "printenv", "LEAN_PATH"], env, LEAN).strip()
    if not paths or "\n" in paths:
        raise ValueError("missing Lake search path")
    env["LEAN_PATH"] = os.pathsep.join(
        str((LEAN / path).resolve()) for path in paths.split(os.pathsep)
    )
    return lean, env, {**pins, "compiler": version}


def probe(
    targets: dict[str, Path],
    owners: dict[str, Path],
    stage: Path,
    lean: str,
    env: dict[str, str],
) -> list[Tag]:
    """Import private declarations from module-mode files and standalone files separately."""
    if not targets.keys() <= owners.keys() or not all(
        is_lean_qualified_name(n) for n in owners
    ):
        raise ValueError("invalid project module name")
    rows = []
    # Independent feasibility studies and their successors share names.
    # Split only on an actual Lean import collision, never drop a module.
    groups: dict[tuple[bool, bool], list[str]] = {}
    for n, p in sorted(targets.items()):
        modular = (
            lean_code_without_comments((ROOT / p).read_text())
            .lstrip()
            .startswith("module\n")
        )
        groups.setdefault(
            (modular, n in {"finite_kernel_category", "ConsumerControls"}), []
        ).append(n)

    def collect(modular: bool, names: list[str]) -> None:
        header = "module\n" if modular else ""
        prefix = "import all " if modular else "import "
        body = TEMPLATE.read_text().replace(
            "-- IMPORTS", "\n".join(prefix + n for n in names)
        )
        body = body.replace("[] -- MODULES", json.dumps(names)).replace(
            "[] -- OWNERS", json.dumps(sorted(owners))
        )
        target = stage / "FepInventoryProbe.lean"
        target.write_text(header + body, encoding="utf-8")
        try:
            output = _run([lean, "-DwarningAsError=true", target.name], env, stage)
        except ValueError as exc:
            if len(names) == 1 or "failed, environment already contains" not in str(
                exc
            ):
                raise
            mid = len(names) // 2
            collect(modular, names[:mid])
            collect(modular, names[mid:])
            return
        rows.extend(parse(output, set(names), owners))

    for (modular, _), names in groups.items():
        collect(modular, names)
    return rows


def verify_program(stage: Path, lean: str, env: dict[str, str]) -> Tag:
    """Check the decision program and strict stability test independently."""
    names = tuple(PROGRAM + n for n in ("plan", "certified", "budget", "marginCheck"))
    path = stage / "FepProgramProbe.lean"
    path.write_text(
        "import PlanStability\n"
        + "".join(f"#print axioms {n}\n" for n in names)
        + "#eval (FEP.ExactControl.sensor 1).certified.val.1\n"
        + "#eval (FEP.ExactControl.StabilityExample.quote true).marginCheck 1\n"
        + "#eval (FEP.ExactControl.StabilityExample.quote true).marginCheck 2\n",
        encoding="utf-8",
    )
    stdout = _run([lean, "-DwarningAsError=true", path.name], env, stage)
    output = stdout.strip().splitlines()
    proofs = "\n".join(output[:-3])
    axioms, errors = native.parse_axiom_output(proofs, expected=names)
    if (
        errors
        or set(axioms) != set(names)
        or axioms[names[0]]
        or not set(axioms[names[1]]) <= {"propext"}
        or axioms[names[2]]
        or axioms[names[3]]
        or output[-3:] != ["true", "true", "false"]
    ):
        raise ValueError(f"unexpected program evidence: {stdout[:600]}")
    return {
        "axioms": axioms,
        "sensor_at_unit_price": True,
        "margin_one": True,
        "margin_two": False,
    }


def inspect(scope: str) -> Tag:
    if Path.cwd() != ROOT:
        raise ValueError("run from the repository root")
    kernel, other, omitted, hashes = snapshot()
    lean, env, pins = prepare(kernel)
    owners = kernel | other
    with TemporaryDirectory(prefix="fep-foundations-") as tmp:
        stage = Path(tmp).resolve()
        rows = probe(kernel, owners, stage, lean, env)
        selected = kernel
        program = None
        if scope == "all":
            selected = owners
            env["LEAN_PATH"] = str(stage) + os.pathsep + env["LEAN_PATH"]
            compile_research(other, stage, lean, env)
            program = verify_program(stage, lean, env)
            rows.extend(probe(other, owners, stage, lean, env))
            if (
                not {r["name"] for r in rows if r["execution"] == "verified-plan"}
                >= CERTIFICATES
            ):
                raise ValueError("failed to verify the exact plan")
    ontology = linked_evidence(rows, ROOT)
    if snapshot() != (kernel, other, omitted, hashes):
        raise ValueError("sources changed during inventory")
    rows.sort(key=lambda r: (r["module"], r["name"]))
    return {
        "schema": "fep-formal/theorem-foundations/v1",
        "scope": scope,
        "pins": pins,
        "program": program,
        "ontology": ontology,
        "allowed_axioms": sorted(native._ALLOWED_AXIOMS),
        "sources": hashes,
        "modules": {n: p.as_posix() for n, p in sorted(selected.items())},
        "omitted": omitted,
        "summary": totals(rows),
        "theorems": rows,
    }


def write_reports(receipt: Tag, directory: Path) -> None:
    directory.mkdir(parents=True, exist_ok=True)
    buf = io.StringIO()
    fields = [
        "module",
        "name",
        "source",
        "line",
        "private",
        "internal",
        "foundation",
        "choice",
        "axioms",
        "statement_axioms",
        "conclusion",
        "realization",
        "execution",
        "definitions",
    ]
    writer = csv.DictWriter(buf, fields, extrasaction="ignore")
    writer.writeheader()
    for r in receipt["theorems"]:
        writer.writerow(
            {
                **r,
                "axioms": " ".join(r["axioms"]),
                "statement_axioms": " ".join(r["statement_axioms"]),
                "definitions": json.dumps(r["definitions"], sort_keys=True),
            }
        )
    atomic_write_text(directory / "theorems.csv", buf.getvalue())
    atomic_write_text(
        directory / "ontology-links.json",
        json.dumps(receipt["ontology"], sort_keys=True, ensure_ascii=False, indent=2)
        + "\n",
    )
    atomic_write_text(
        directory / "inventory.json",
        json.dumps(receipt, sort_keys=True, ensure_ascii=False) + "\n",
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope", choices=["library", "all"], default="all")
    parser.add_argument(
        "--output", type=Path, default=ROOT / "output/theorem-foundations"
    )
    parser.add_argument(
        "--propose-limits",
        action="store_true",
        help="write proposed limits into the output directory for review",
    )
    args = parser.parse_args()
    if args.propose_limits and (args.scope != "all" or args.output.resolve() == HERE):
        raise ValueError("propose limits from a full run in a separate directory")
    receipt = inspect(args.scope)
    if args.propose_limits:
        args.output.mkdir(parents=True, exist_ok=True)
        atomic_write_text(
            args.output / POLICY.name,
            json.dumps(limits(receipt["theorems"]), indent=2) + "\n",
        )
        receipt["policy"] = "proposal"
    else:
        policy = load_strict_json(POLICY.read_text())
        if args.scope == "library":
            policy = {
                m: v
                for m, v in policy.items()
                if m == "FepSketches" or m.startswith("FepSketches.")
            }
        check_limits(receipt["theorems"], policy)
        receipt["policy"] = "passed"
    write_reports(receipt, args.output)
    print(
        json.dumps(
            {**receipt["summary"], "ontology": receipt["ontology"]["summary"]}, indent=2
        )
    )


if __name__ == "__main__":
    main()
