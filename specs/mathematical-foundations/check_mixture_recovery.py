"""Exact rational tests of policy selection followed by feedback execution."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from runpy import run_path


def normalize(masses):
    total = sum(masses)
    return tuple(Q(m, total) for m in masses)


def mean(p, f):
    return sum(x * y for x, y in zip(p, f, strict=True))


def check_mixture(p, q, f, g, budgets):
    common = tuple(map(min, p, q))
    tv = 1 - sum(common)
    delta = abs(mean(p, f) - mean(q, g))
    if any(abs(x - y) > b for x, y, b in zip(f, g, budgets, strict=True)):
        raise ArithmeticError("invalid conditional budget")
    bound = tv + mean(common, tuple(min(1, b) for b in budgets))
    b = min(1, max(budgets))
    if not delta <= bound <= b + (1 - b) * tv <= 1:
        raise ArithmeticError("overlap inequality", p, q, f, g, budgets)
    return delta, bound


def check_grid():
    counts = [0, 0, 0, 0]
    for weights in product(range(4), repeat=3):
        if not sum(weights):
            continue
        p = normalize(weights)
        for r in (Q(1), Q(3, 2), Q(2), Q(3)):
            for scales in product({Q(1), r, r**2}, repeat=3):
                q = normalize([x * y for x, y in zip(p, scales, strict=True)])
                # The tilt lies between 1 and r². No logarithms enter this check.
                d = (r - 1) / (r + 1)
                tv = sum(abs(x - y) for x, y in zip(p, q, strict=True)) / 2
                if tv > d:
                    raise ArithmeticError("posterior bound", p, q, d)
                counts[0] += 1
                counts[1] += 0 < tv == d
                for f, g in (
                    ((1, 0, 1), (Q(1, 2), 0, Q(1, 2))),
                    ((0, 1, Q(1, 2)), (0, Q(1, 3), 1)),
                    ((Q(1, 4), 0, 1), (Q(1, 4), 1, 0)),
                ):
                    budgets = tuple(abs(x - y) for x, y in zip(f, g, strict=True))
                    delta, bound = check_mixture(p, q, f, g, budgets)
                    counts[2] += 1
                    counts[3] += tv > 0 and tv < delta == bound
    return counts


def check_feedback():
    # From the split-label example with prior odds 2 and precision 4.
    p = normalize([2, 1])
    q = normalize([2 * Q(1, 4), 1])
    module = run_path(str(Path(__file__).with_name("check_adaptive_recovery.py")))
    identity, flip, erase = (module[name] for name in ("IDENTITY", "FLIP", "ERASE"))
    a = module["check"](
        (0, 1, 2),
        module["FAIR"],
        (identity, identity, flip),
        (identity, erase, erase),
        (erase, identity, identity),
    )
    # A scores one at final bit zero. B always scores zero.
    f = (sum(row[0] for row in a.fine.values()), 0)
    g = (sum(row[0] for row in a.simulation.values()), 0)
    delta, bound = check_mixture(p, q, f, g, (a.budget, 0))
    if not delta == bound == Q(1, 2):
        raise ArithmeticError("feedback equality", delta, bound)


if __name__ == "__main__":
    check_feedback()
    pairs, attained, tests, exact = check_grid()
    if not attained or not exact:
        raise ArithmeticError("missing sharp examples")
    print(
        f"{pairs} posterior comparisons ({attained} positive equalities), "
        f"{tests} joint bounds ({exact} attained with both terms positive). "
        "Feedback example attains 1/2."
    )
