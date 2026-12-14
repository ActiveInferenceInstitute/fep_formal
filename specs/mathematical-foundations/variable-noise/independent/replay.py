"""Compile the independent real proof and report each theorem's dependencies."""

import hashlib
import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULES = (
    "Comparison",
    "Information",
    "Channel",
    "Radii",
    "Extrema",
    "Minimum",
    "Cost",
    "Decision",
    "Attainment",
)
RESULTS = (
    "deterministic_order",
    "fair_order",
    "inverse_order",
    "tie_exact",
    "reversal_exact",
    "preserves_exact",
    "separating_interval",
    "product_range",
    "gap_range",
)
LIBRARY = "7c0386f9da5880977f02eb6d89ebf7540360631fc147b230c32948a7987de5bb"
ALLOWED = {
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "FunctionalExtensionality.functional_extensionality_dep",
    "Classical_Prop.classic",
}


def dependencies(log, names):
    """Audit the ordered Print Assumptions output from the pinned engine."""
    if any(tag in log for tag in ("[Error]", "[Exception]", "[Anomaly]", "Aborted.")):
        raise ValueError(log[-1500:])
    reports = re.findall(r"\[Notice\] Axioms:\s*(.*?)\n----+", log, re.DOTALL)
    checked = {}
    for name, report in zip(names, reports, strict=True):
        axioms = re.findall(r"^\s*([\w.']+)\s+:", report, re.MULTILINE)
        if not axioms or set(axioms) - ALLOWED:
            raise ValueError((name, report))
        checked[name] = sorted(axioms)
    return checked


def signatures(log):
    """Reject missing, duplicated or weakened statements, including changed endpoints."""
    expected = json.loads((HERE / "statements.json").read_text(encoding="utf-8"))
    if set(expected) != set(RESULTS):
        raise ValueError("Unexpected theorem inventory")
    result = {}
    for name in RESULTS:
        matches = re.findall(
            r"\[Notice\] " + name + r"\s+:\s*(.*?)\n----+", log, re.DOTALL
        )
        if len(matches) != 1:
            raise ValueError(f"Expected one signature for {name}")
        signature = " ".join(matches[0].split())
        if signature != expected[name]:
            raise ValueError((name, signature))
        result[name] = signature
    return result


def main():
    exe = shutil.which("jscoq")
    if not exe:
        raise SystemExit("Put jscoq 0.17.1 on PATH with its bundled real library")
    version = subprocess.check_output([exe, "--version"], text=True).strip()
    package = next(
        p / "coq-pkgs/coq-reals.coq-pkg"
        for p in Path(exe).resolve().parents
        if (p / "coq-pkgs/coq-reals.coq-pkg").is_file()
    )
    if (
        version != "0.17.1"
        or hashlib.sha256(package.read_bytes()).hexdigest() != LIBRARY
    ):
        raise ValueError("Unexpected jsCoq version or real library")
    files = {name + ".v": (HERE / (name + ".v")).read_bytes() for name in MODULES}
    source = b"\n".join(files.values()).decode()
    names = re.findall(r"^(?:Theorem|Lemma) (\w+)", source, re.MULTILINE)
    if len(names) != len(set(names)) or len(names) != source.count("Qed."):
        raise ValueError("Check theorem names and proof endings")
    if not {
        *RESULTS,
        "channel_radii",
        "join_constraint",
        "report_law",
        "free_minimum",
        "fixed_minimum",
        "experiment_gap",
        "gap_sign",
        "preference_law",
        "unit_box",
        "branch_three",
        "box_segment",
        "box_product_cap",
    } <= set(names):
        raise ValueError("Missing scientific results")
    if re.search(
        r"\b(?:admit|Admitted|Axiom|Abort|Conjecture|Parameter|Hypothesis)\b", source
    ):
        raise ValueError("Unexpected postulate or unfinished proof")
    proof = source + "".join(f"Print Assumptions {n}.\n" for n in names)
    with tempfile.TemporaryDirectory(prefix="parity-real-") as tmp:
        path = Path(tmp) / "Parity.v"
        path.write_text(proof, encoding="utf-8")
        run = subprocess.run(
            [exe, "run", "--load", str(package), "-l", str(path)],
            cwd=tmp,
            check=False,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=1800,
        )
    if run.returncode:
        raise ValueError(run.stdout[-1500:])
    result = {
        "jscoq": version,
        "library_sha256": LIBRARY,
        "sources": {n: hashlib.sha256(b).hexdigest() for n, b in files.items()},
        "dependencies": dependencies(run.stdout, names),
        "results": signatures(run.stdout),
        "warnings": sorted(
            set(re.findall(r"^\[Warning\].*$", run.stdout, re.MULTILINE))
        ),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
