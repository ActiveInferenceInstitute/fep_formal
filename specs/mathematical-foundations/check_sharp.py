"""Exact binary decision losses under garbling, using rational joint columns.

A nonconstant strict cut, up to swapping actions and positive scaling, has
loss difference (p-t)/s where s=max(t,1-t). This is the largest allowed
scale for a given threshold. Between consecutive fine or coarse beliefs
and 1/2 the Bayes risk increase is a ratio of affine functions of t with
positive denominator, so testing the endpoints gives the global optimum.
The charge uses actual joint masses and coarse posterior means. The check
compares it to twice the weighted sum of the adjacent midpoint test losses,
then to twice the sum of weights times the largest such test loss.
"""

from fractions import Fraction as Q
from itertools import combinations, pairwise, product

HALF = Q(1, 2)
GRID = tuple(Q(i, 4) for i in range(5))


def weights(points):
    return [max(u + v, 2 - u - v) for u, v in pairwise(points)]


def risk(law, t):
    """Minimize separately at every report. The action losses are in [0,1]."""
    s = max(t, 1 - t)
    return sum(m * min((1 - p) * t, p * (1 - t)) for p, m in law) / s


def evaluate(points, masses, columns):
    """columns[z][i] is the joint mass of report i and output z."""
    points, masses = tuple(map(Q, points)), tuple(map(Q, masses))
    columns = [tuple(map(Q, col)) for col in columns]
    if (
        len(points) < 2
        or tuple(sorted(set(points))) != points
        or not 0 <= points[0] < points[-1] <= 1
    ):
        raise ValueError("need distinct ordered bit posteriors")
    if sum(masses) != 1 or min(masses) <= 0 or len(points) != len(masses):
        raise ValueError("invalid report masses")
    if any(min(col) < 0 or len(col) != len(points) for col in columns):
        raise ValueError("invalid joint column")
    if tuple(map(sum, zip(*columns, strict=True))) != masses:
        raise ValueError("joint columns do not reconstruct the prescribed masses")
    fine = list(zip(points, masses, strict=True))
    coarse, charge = [], Q(0)
    for col in columns:
        mass = sum(col)
        if mass:
            entries = list(zip(points, col, strict=True))
            mean = sum(p * w for p, w in entries) / mass
            coarse.append((mean, mass))
            charge += sum(w * abs(p - mean) for p, w in entries)
    breakpoints = {Q(0), HALF, Q(1), *points, *(p for p, _ in coarse)}
    losses = [risk(coarse, t) - risk(fine, t) for t in breakpoints]
    mids = [(u + v) / 2 for u, v in pairwise(points)]
    tests = [risk(coarse, t) - risk(fine, t) for t in mids]
    best, mid = max(losses), max(tests)
    costs = weights(points)
    weighted = sum(w * t for w, t in zip(costs, tests, strict=True))
    if not (
        min(losses + tests) >= 0
        and mid <= best
        and charge <= 2 * weighted <= 2 * sum(costs) * mid
        and (charge == 0) == (best == 0)
    ):
        raise ArithmeticError("bound", points, masses, columns, charge, tests, best)
    return charge, tests, best


def sharp_columns(points, masses, ratio):
    """Use half the tightest row allowance and send leftovers to private outputs."""
    points, masses = tuple(map(Q, points)), tuple(map(Q, masses))
    ratio = Q(ratio)
    if ratio < 1:
        raise ValueError("ratio must be at least one")
    n = len(points)
    columns = []
    for i, (u, v) in enumerate(pairwise(points)):
        a, b = (v, u) if u + v >= 1 else (1 - v, 1 - u)
        for j, other, cost in ((i, i + 1, a), (i + 1, i, b)):
            col = [Q(0)] * n
            col[j] = cost / (v - u)
            col[other] = ratio * col[j]
            columns.append(col)
    used = list(map(sum, zip(*columns, strict=True)))
    epsilon = min(m / w for m, w in zip(masses, used, strict=True) if w) / 2
    joint = [[epsilon * w for w in col] for col in columns]
    for i, m in enumerate(masses):
        private = [Q(0)] * n
        private[i] = m - epsilon * used[i]
        joint.append(private)
    return epsilon, joint


def profiles(n):
    return (Q(1, n),) * n, tuple(Q(2 * i, n * (n + 1)) for i in range(1, n + 1))


if __name__ == "__main__":
    # Exhaust row choices on two outputs and on an asymmetric three-output grid.
    channels = (
        ((1, 0), (HALF, HALF), (0, 1)),
        ((Q(1, 3), Q(2, 3), 0), (0, Q(1, 4), Q(3, 4)), (1, 0, 0)),
    )
    count = sharp = zero = strict = 0
    ratios = (1, 2, 10, 1000)
    for size in range(2, len(GRID) + 1):
        for points, masses in product(combinations(GRID, size), profiles(size)):
            for rows in channels:
                for kernel in product(rows, repeat=size):
                    columns = [
                        [m * g for m, g in zip(masses, col, strict=True)]
                        for col in zip(*kernel, strict=True)
                    ]
                    charge, tests, optimum = evaluate(points, masses, columns)
                    count += 1
                    zero += charge == 0
                    strict += max(tests) < optimum
            for ratio in ratios:
                epsilon, columns = sharp_columns(points, masses, ratio)
                charge, tests, optimum = evaluate(points, masses, columns)
                expected = Q(2 * ratio, ratio + 1) * epsilon * sum(weights(points))
                if charge != expected or optimum != epsilon or set(tests) != {epsilon}:
                    raise ArithmeticError(
                        "sharpness", points, masses, ratio, charge, tests, optimum
                    )
                sharp += 1
                if points == GRID and masses[0] == Q(1, 15):
                    print(
                        f"R={ratio}  epsilon=T*=max midpoint={epsilon}  C={charge}  "
                        f"C/(2 sum(W) T*)={charge / (2 * sum(weights(points)) * optimum)}"
                    )
    if (count, zero, strict, sharp) != (4032, 80, 3299, 208):
        raise ArithmeticError("grid coverage", count, zero, strict, sharp)
    print(
        f"{count} general experiments, {zero} zero charges, "
        f"{strict} strict midpoint shortfalls, {sharp} sharp constructions."
    )
