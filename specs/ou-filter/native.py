"""Compile the pinned Q7 input and audit every variance theorem in a fresh directory.

From the repository root run
    (cd lean && lake env python3 -I -B ../specs/ou-filter/native.py)
"""

import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROBE = HERE.parent / "gnn-bridge-q7-continuous-ou-proof" / "generated" / "probe.lean"
DIGEST = "54730472f92737bce66581d713c249f7f655905992285b5c8eb153dea4e7358a"


def compile_study(root):
    for source in (PROBE, HERE / "OUVariance.lean", HERE / "Audit.lean"):
        local = root / source.name
        shutil.copyfile(source, local)
        if source == PROBE and hashlib.sha256(local.read_bytes()).hexdigest() != DIGEST:
            raise ValueError("Q7 coefficient proof differs from the reviewed source")
        result = subprocess.run(
            [
                "lean",
                "-DwarningAsError=true",
                "-o",
                source.stem + ".olean",
                source.name,
            ],
            cwd=root,
            env={
                **os.environ,
                "LEAN_PATH": str(root) + os.pathsep + os.environ["LEAN_PATH"],
            },
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            check=False,
            text=True,
        )
        print(result.stdout, end="")
        result.check_returncode()
    return result.stdout


def audit(output):
    text = (HERE / "OUVariance.lean").read_text(encoding="utf-8")
    general, q7 = text.split("\nnamespace Q7\n")
    expected = {
        prefix + name
        for prefix, section in (("OUVariance.", general), ("OUVariance.Q7.", q7))
        for name in re.findall(r"^theorem (\w+)", section, re.MULTILINE)
    }
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", output)
    if len(reports) != len(expected) or {name for name, _ in reports} != expected:
        raise ValueError("Incomplete or duplicate axiom inventory")
    for name, axioms in reports:
        if not {x.strip() for x in axioms.split(",")} <= {
            "propext",
            "Classical.choice",
            "Quot.sound",
        }:
            raise ValueError(f"Unexpected axiom dependency for {name}")
    print(f"{len(reports)} variance theorems audited")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="ou-variance-") as directory:
        audit(compile_study(Path(directory)))
