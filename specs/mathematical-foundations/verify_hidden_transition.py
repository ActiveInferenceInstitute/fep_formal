"""Replay the hidden transition theorem with Lean and exact small controls."""

import hashlib
import json
import os
import re
import subprocess
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean"
NAMES = frozenset(
    [
        "support",
        "supportedKL",
        "nonnegative",
        "zero",
        "linear",
        "jensen",
        "predictive",
        "balance",
        "strict",
        "weak",
        "ties",
        "simultaneous",
        "attainable",
        "intersection",
        "ordered",
        "possible",
        "uniform",
    ]
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def controls():
    """All probabilities are exact. Entropy terms below use units of log 2."""
    half = Q(1, 2)
    kernel = ((1, 0, 0), (0, 1, 0), (half, half, 0))

    def predict(x):
        return tuple(
            sum(a * b for a, b in zip(x, row, strict=True))
            for row in zip(*kernel, strict=True)
        )

    def entropy(p):
        if sum(p) != 1 or not set(p) <= {0, half, 1}:
            raise ValueError(
                "This exact control only covers binary fair and point laws"
            )
        return sum(x for x in p if x == half)

    def cost(x):
        return sum(
            a * entropy(row) for a, row in zip(x, kernel, strict=True)
        ) - entropy(predict(x))

    x, z = (1, 0, 0), (0, 1, 0)
    u, v = (half, half, 0), (0, 0, 1)
    # The third outcome is always absent. On disjoint point masses each KL
    # against their equal mixture is log 2. Both ambiguity terms vanish.
    if (cost(x), cost(z), cost(u)) != (0, 0, -1):
        raise ValueError("Disjoint support")
    # Coinciding forecasts and zero KL do not force equal conditional entropy.
    if predict(u) != predict(v) or (cost(u), cost(v)) != (-1, 0):
        raise ValueError("Equal forecasts with distinct ambiguity")
    # Use the positive information gain as the unit for the algebra test.
    w = Q(1, 3)
    ties = (-1 / (1 - w), 1 / w)
    for i, g in enumerate(ties):
        m = w * g - 1
        if m != (g, 0)[i] or (-1 / w, 1 / (1 - w))[i] == g:
            raise ValueError("Weight swap failed to move the threshold")
    return {
        "disjoint_gain_in_bits": 1,
        "equal_forecast_gap_in_bits": -1,
        "ties_in_gain_units": list(map(str, ties)),
    }


def verify():
    source = HERE / "HiddenTransition.lean"
    text = source.read_text(encoding="utf-8")
    if set(re.findall(r"^theorem (\w+)", text, re.MULTILINE)) != NAMES:
        raise ValueError("Unexpected theorem inventory")
    manifest = json.loads((LEAN / "lake-manifest.json").read_bytes())
    revision = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    actual = subprocess.check_output(
        ["git", "rev-parse", "HEAD"],
        cwd=LEAN / manifest["packagesDir"] / "mathlib",
        text=True,
    ).strip()
    version = subprocess.check_output(
        ["lake", "env", "lean", "--version"], cwd=LEAN, text=True
    ).strip()
    pin = (LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if actual != revision or not version.startswith(f"Lean (version {pin},"):
        raise ValueError("Unexpected compiler or Mathlib checkout")
    with TemporaryDirectory(prefix="hidden-transition-") as tmp:
        audit = Path(tmp) / source.name
        audit.write_text(
            text
            + "\n"
            + "".join(f"#print axioms HiddenTransition.{k}\n" for k in sorted(NAMES)),
            encoding="utf-8",
        )
        for p in [HERE / "Continuity.lean", audit]:
            args = ["lake", "env", "lean", "-DwarningAsError=true", "-R", str(p.parent)]
            if p != audit:
                args += ["-o", str(Path(tmp) / "Continuity.olean")]
            proc = subprocess.run(
                [*args, str(p)],
                cwd=LEAN,
                env={**os.environ, "LEAN_PATH": tmp},
                capture_output=True,
                text=True,
                timeout=300,
                check=False,
            )
            if proc.returncode:
                raise RuntimeError(proc.stdout + proc.stderr)
        reports = re.findall(
            r"^'HiddenTransition\.(\w+)' depends on axioms: \[([^\]]*)\]$",
            proc.stdout,
            re.MULTILINE,
        )
        deps = {k: sorted(v.split(", ")) for k, v in reports}
        if (
            len(reports) != len(NAMES)
            or set(deps) != NAMES
            or any(set(a) - ALLOWED for a in deps.values())
        ):
            raise ValueError("Unexpected Lean audit report")
    files = [source, HERE / "Continuity.lean", Path(__file__)]
    return {
        "lean": version,
        "mathlib": revision,
        "sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
        "dependencies": deps,
        "controls": controls(),
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
