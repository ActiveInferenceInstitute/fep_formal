"""Compile the finite parity proofs and check all public theorem dependencies."""

import os
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / "lean"
UPSTREAM = (
    "PreferenceChannel",
    "PreferenceBounds",
    "PreferenceThresholds",
    "PreferenceCosts",
)
MODULES = (
    "VariableChannel",
    "ProductComparison",
    "RangeCore",
    "NoiseRange",
    "NoiseOrder",
    "NoiseWidth",
    "NoisePeak",
    "NoiseBoundary",
    "RatioCore",
    "Coordinate",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def inventory():
    """Fail if we add a result without extending the explicit audit."""
    names = []
    for module in MODULES:
        source = (HERE / (module + ".lean")).read_text(encoding="utf-8")
        names.extend(
            module + "." + name
            for name in re.findall(r"^theorem (\w+)", source, re.MULTILINE)
        )
    audit = (HERE / "Audit.lean").read_text(encoding="utf-8")
    commands = re.findall(r"^#print axioms (\S+)$", audit, re.MULTILINE)
    if sorted(names) != sorted(commands) or len(set(names)) != len(names) or not names:
        raise ValueError("public theorem list and Audit.lean differ")
    return set(names)


def validate(names, log):
    """Reject missing, duplicate and non-foundational dependency reports."""
    reported = re.findall(
        r"^'([\w.]+)' depends on axioms: \[([^\]]*)\]$", log, re.MULTILINE
    )
    if len(reported) != len(names) or {name for name, _ in reported} != names:
        raise ValueError("Lean did not report every theorem exactly once")
    for name, values in reported:
        extra = set(values.split(", ")) - ALLOWED
        if extra:
            raise ValueError(f"Unexpected dependencies of {name}: {sorted(extra)}")


def main():
    names = inventory()
    subprocess.run(
        ["lake", "--wfail", "build", "FepSketches.finite_information"],
        cwd=LEAN,
        check=True,
    )
    paths = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=LEAN, text=True
    ).strip()
    with tempfile.TemporaryDirectory(prefix="parity-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, paths]))
        for name in (*UPSTREAM, *MODULES, "Audit"):
            directory = HERE.parent if name in UPSTREAM else HERE
            proc = subprocess.run(
                [
                    "lean",
                    "-R",
                    directory,
                    "-DwarningAsError=true",
                    "-o",
                    Path(tmp) / (name + ".olean"),
                    directory / (name + ".lean"),
                ],
                check=False,
                cwd=LEAN,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            if name == "Audit":
                validate(names, proc.stdout)
    print(f"Verified {len(names)} public theorems with foundational dependencies.")


if __name__ == "__main__":
    main()
