"""Check finite observation arguments and inspect all Lean theorem dependencies."""

import hashlib
import json
import os
import re
import subprocess
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean"
MODULE = HERE / "Continuity.lean"
GROUPS = {
    "Observation": ("expand", "reduction", "excess", "minimal"),
    "Directed": ("split",),
    "Robustness": (
        "oscillation",
        "tangent",
        "entropyUpper",
        "entropyBound",
        "joint",
        "attain",
        "shiftRange",
        "costRange",
        "reversal",
    ),
    "Filtering": ("agree",),
}
EXPECTED = {f"{group}.{name}" for group, names in GROUPS.items() for name in names}
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}


def preference_controls():
    """Enumerate vertices independently of the constructive two-level score."""
    from itertools import product

    forecasts = [
        (Fraction(a, 4), Fraction(b, 4), Fraction(4 - a - b, 4))
        for a in range(5)
        for b in range(5 - a)
    ]
    cases = 0
    ties = 0
    flips = 0
    for p, q in product(forecasts, repeat=2):
        diff = tuple(y - x for x, y in zip(p, q, strict=True))
        distance = sum(map(abs, diff)) / 2
        for budget in (0, Fraction(1, 2), 1):
            shifts = {
                sum(d * v for d, v in zip(logits, diff, strict=True))
                for logits in product((0, budget), repeat=3)
            }
            radius = budget * distance
            if (min(shifts), max(shifts)) != (-radius, radius):
                raise AssertionError("Incorrect endpoints")
            for gap in (Fraction(-1, 4), Fraction(0), Fraction(1, 4)):
                cases += 1
                flip = any(gap * (gap + z) < 0 for z in shifts)
                if flip != (gap != 0 and abs(gap) < radius):
                    raise AssertionError("Incorrect strict ranking test")
                flips += flip
                if abs(gap) <= radius:
                    ties += 1
                    r = -gap / distance if distance else Fraction(0)
                    score = [(abs(r) + (r if v >= 0 else -r)) / 2 for v in diff]
                    if not all(0 <= d <= budget for d in score):
                        raise AssertionError("Invalid logit budget")
                    if gap + sum(d * v for d, v in zip(score, diff, strict=True)):
                        raise AssertionError("Tie not attained")
    return {"cases": cases, "ties": ties, "strict_reversals": flips}


def controls():
    """Exact boundary checks. The proof itself concerns arbitrary finite dimensions."""

    # Zero innovation with H = 0, R = 0. All scalar gains are optimal.
    def joseph(gain, h, r):
        return (1 - gain * h) ** 2 + gain**2 * r

    if {joseph(g, 0, 0) for g in (-1, 0, 5)} != {1}:
        raise AssertionError("A singular innovation need not select a unique gain.")
    # For H = R = P = 1 the normal equation requires 2K = 1.
    k = Fraction(1, 2)
    for g in (-1, 0, k, 5):
        if joseph(g, 1, 1) - joseph(k, 1, 1) != 2 * (g - k) ** 2:
            raise AssertionError("Incorrect scalar excess")
    # Conditional factors telescope, including the empty observation path.
    x, y, j, b = (
        [1, Fraction(1, 2)],
        [1, Fraction(1, 2)],
        [1, Fraction(3, 8)],
        [Fraction(1, 2)],
    )
    factors = Fraction(1)
    for n in range(2):
        if factors != Fraction(j[n], x[n] * y[n]):
            raise AssertionError("Broken path identity")
        if n == 0:
            factors *= b[n] * x[n] / (j[n] * x[n + 1])
            factors *= j[n + 1] * y[n] / (b[n] * y[n + 1])
    # A constant score has zero oscillation. Unequal total masses break the bound.
    p, q, f = [1, 0], [1, 1], [1, 1]
    delta = sum(v * (b - a) for a, b, v in zip(p, q, f, strict=True))
    if delta != 1 or max(f) - min(f) != 0:
        raise AssertionError("Missing mass counterexample")
    return {
        "singular_gains": 3,
        "positive_innovation_gains": 4,
        "path_lengths": [0, 1],
        "unequal_mass_delta": delta,
        "preference_range": preference_controls(),
    }


def check_reports(transcript):
    reports = re.findall(
        r"^'([\w.]+)' depends on axioms: \[([^\]]*)\]$", transcript, re.MULTILINE
    )
    if len(reports) != len(EXPECTED) or {n for n, _ in reports} != EXPECTED:
        raise ValueError("Unexpected Lean theorem inventory")
    deps = {n: sorted(group.split(", ")) for n, group in reports}
    if any(set(xs) - FOUNDATIONS for xs in deps.values()):
        raise ValueError("Unexpected Lean dependencies")
    return deps


def main():
    source = MODULE.read_text(encoding="utf-8")
    names = re.findall(r"^theorem (\w+)", source, re.MULTILINE)
    if sorted(names) != sorted(n.split(".")[1] for n in EXPECTED):
        raise ValueError("Unexpected source inventory")
    printed = set(re.findall(r"^#print axioms ([\w.]+)$", source, re.MULTILINE))
    if not printed <= EXPECTED:
        raise ValueError("Unexpected audit request")
    manifest = json.loads((LEAN / "lake-manifest.json").read_bytes())
    revision = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    mathlib = LEAN / manifest["packagesDir"] / "mathlib"
    actual = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=mathlib, text=True
    ).strip()
    if actual != revision:
        raise ValueError("Mathlib checkout differs from the repository pin")
    with TemporaryDirectory(prefix="finite-observation-") as tmp:
        audit = Path(tmp) / MODULE.name
        audit.write_text(
            source
            + "\n"
            + "".join(f"#print axioms {n}\n" for n in sorted(EXPECTED - printed)),
            encoding="utf-8",
        )
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "-R", tmp, str(audit)],
            cwd=LEAN,
            text=True,
            capture_output=True,
            env={**os.environ, "LEAN_PATH": ""},
            timeout=300,
            check=False,
        )
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    print(
        json.dumps(
            {
                "controls": controls(),
                "dependencies": check_reports(result.stdout),
                "source_sha256": hashlib.sha256(MODULE.read_bytes()).hexdigest(),
                "toolchain": (LEAN / "lean-toolchain").read_text().strip(),
                "mathlib": revision,
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
