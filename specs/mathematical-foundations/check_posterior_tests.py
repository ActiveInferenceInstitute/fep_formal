"""Design a fixed binary test family, then sweep previously unseen garblings."""

from fractions import Fraction as Q
from itertools import combinations, pairwise, product
from math import comb
from pathlib import Path
from runpy import run_path


def tv(u, v):
    return sum(abs(x - y) for x, y in zip(u, v, strict=True)) / 2


def design(beliefs):
    """Return a scalar statistic, ordered levels and midpoint test weights."""
    points = set(beliefs)
    dimension = len(beliefs[0])
    # Each nonzero difference polynomial excludes at most dimension - 1 roots.
    for k in range(1, 2 + (dimension - 1) * comb(len(points), 2)):
        score = tuple(Q(k**i, k ** (dimension - 1)) for i in range(dimension))
        levels = {
            b: sum(pi * si for pi, si in zip(b, score, strict=True)) for b in points
        }
        if len(set(levels.values())) == len(points):
            break
    else:
        raise ArithmeticError("no separating projection")
    tests = []
    for a, b in pairwise(sorted(points, key=levels.get)):
        lo, hi = levels[a], levels[b]
        tests.append(((lo + hi) / 2, 2 * tv(a, b) / (hi - lo)))
    for a, b in combinations(points, 2):
        lo, hi = sorted((levels[a], levels[b]))
        cost = sum(w * min(t - lo, hi - t) for t, w in tests if lo < t < hi)
        if cost < tv(a, b):
            raise ArithmeticError("failed coverage", a, b)
    return score, tuple(levels[b] for b in beliefs), tuple(tests)


def inspect(rows, beliefs, plan):
    """Rows contain the unnormalized masses of fine reports at each output."""
    _, levels, tests = plan
    dispersion = bound = Q(0)
    for row in rows:
        mass = sum(row)
        if not mass:
            continue
        barycenter = tuple(
            sum(m * x for m, x in zip(row, col, strict=True)) / mass
            for col in zip(*beliefs, strict=True)
        )
        dispersion += sum(
            m * tv(b, barycenter) for m, b in zip(row, beliefs, strict=True)
        )
        # Independent Bayes risks of the priced statistic before and after pooling.
        for price, weight in tests:
            fine = sum(m * min(x, price) for m, x in zip(row, levels, strict=True))
            coarse = min(
                sum(m * x for m, x in zip(row, levels, strict=True)), mass * price
            )
            bound += 2 * weight * (coarse - fine)
    if not 0 <= dispersion <= bound or (dispersion == 0) != (bound == 0):
        raise ArithmeticError("coverage", rows, dispersion, bound)
    return dispersion, bound


def sweep():
    lib = run_path(str(Path(__file__).with_name("check_decision_sufficiency.py")))
    tested = recoverable = tickets = 0
    for prior, sensor in product(lib["PRIORS"], lib["CHANNELS"]):
        joint = [
            tuple(Q(p * k, 16) for p, k in zip(prior, column, strict=True))
            for column in zip(*sensor, strict=True)
        ]
        keep = [i for i, row in enumerate(joint) if sum(row)]
        beliefs = [tuple(x / sum(joint[i]) for x in joint[i]) for i in keep]
        plan = design(beliefs)
        for g in product(((0, 2), (1, 1), (2, 0)), repeat=len(sensor[0])):
            rows = [tuple(sum(joint[i]) * g[i][z] / 2 for i in keep) for z in range(2)]
            delta, _ = inspect(rows, beliefs, plan)
            if (delta == 0) != lib["check"](prior, sensor, g)[0]:
                raise ArithmeticError("disagrees with independent reverse-channel test")
            recoverable += delta == 0
            tickets += len(plan[2])
            tested += 1
    return tested, tickets, recoverable


def boundaries():
    for count in range(2, 11):
        chain = [(1 - Q(i, count - 1), Q(i, count - 1)) for i in range(count)]
        statistic, levels, tests = design(chain)
        if len(tests) != count - 1:
            raise ArithmeticError("wrong size")
        for j in range(count - 1):
            # Only the j-th interval needs a witness. All others have zero mass.
            row = tuple(Q(int(i in (j, j + 1)), 2) for i in range(count))
            short = (statistic, levels, tests[:j] + tests[j + 1 :])
            try:
                inspect([row], chain, short)
            except ArithmeticError as error:
                if error.args[0] != "coverage" or error.args[-1] != 0:
                    raise
            else:
                raise ArithmeticError("missed necessary adjacent cut", j)
    bit = [(Q(1), Q(0)), (Q(0), Q(1))]
    for n in (2, 10, 100, 1000):
        e = Q(1, n)
        actual, bound = inspect([(e, 1 - e)], bit, design(bit))
        if actual / bound != 1 - e:
            raise ArithmeticError("sharp asymptotic constant")


if __name__ == "__main__":
    samples, tests, successes = sweep()
    boundaries()
    print(
        f"{samples} experiments, {tests} fixed tests, {successes} recoverable. "
        "45 omitted-cut counterexamples and four sharpness checks passed."
    )
