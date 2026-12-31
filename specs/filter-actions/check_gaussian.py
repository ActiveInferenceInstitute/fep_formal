"""Compare irregular filtering with an independent block Gaussian solve."""

from fractions import Fraction as F
from itertools import product
from typing import NamedTuple


class Tick(NamedTuple):
    decay: F
    center: F
    noise: F
    reading: F | None


class Belief(NamedTuple):
    mean: F
    variance: F


# Stationary variance one throughout. With rate one these intervals are
# log(2), log(4), zero and log(8). The second tick is prediction only.
RECORD = (
    Tick(F(1, 2), F(1), F(2), F(-1, 2)),
    Tick(F(1, 4), F(-1), F(1), None),
    Tick(F(1), F(0), F(1, 2), F(3, 4)),
    Tick(F(1, 8), F(1), F(1, 4), F(5, 8)),
)


def update(p: Belief, tick: Tick) -> Belief:
    d, c, noise, y = tick
    mean = c + d * (p.mean - c)
    var = d**2 * p.variance + 1 - d**2
    if y is None:
        return Belief(mean, var)
    gain = var / (var + noise)
    return Belief(mean + gain * (y - mean), (1 - gain) * var)


def propagate(p: Belief, r: Belief, tick: Tick) -> Belief:
    d, _, noise, y = tick
    k = 1 / noise if y is not None else F(0)
    residual = abs(y - update(p, tick).mean) if y is not None else F(0)
    floor = 1 + k * (1 - d**2)
    den = floor + k * d**2 * p.variance
    return Belief(
        (d * r.mean + k * d**2 * r.variance * residual) / floor,
        d**2 * r.variance / (den * floor),
    )


def solve(rows: list[list[F]]) -> list[F]:
    """Gauss-Jordan elimination on a positive definite augmented system."""
    for index in range(len(rows)):
        pivot = rows[index][index]
        if pivot <= 0:
            raise ArithmeticError("expected a positive pivot")
        row = [x / pivot for x in rows[index]]
        rows[index] = row
        for i, other in enumerate(rows):
            if i != index:
                rows[i] = [
                    x - other[index] * y for x, y in zip(other, row, strict=True)
                ]
    return [row[-1] for row in rows]


def batch(p: Belief, ticks: tuple[Tick, ...]) -> Belief:
    """Build the unconditional block, then condition on all available data at once."""
    means, cov = [p.mean], [[p.variance]]
    residuals: dict[int, F] = {}
    for i, (d, c, _, y) in enumerate(ticks, 1):
        means.append(c + d * (means[-1] - c))
        new = [d * v for v in cov[-1]]
        for row, v in zip(cov, new, strict=True):
            row.append(v)
        cov.append([*new, d * new[-1] + 1 - d**2])
        if y is not None:
            residuals[i] = y - means[-1]
    system = [
        [
            *(cov[i][j] + (ticks[i - 1].noise if i == j else F(0)) for j in residuals),
            cov[i][-1],
        ]
        for i in residuals
    ]
    weights = dict(zip(residuals, solve(system), strict=True))
    mean, var = means[-1], cov[-1][-1]
    for i, w in weights.items():
        mean += w * residuals[i]
        var -= w * cov[i][-1]
    return Belief(mean, var)


def gap(p: Belief, a: F, b: F, center: F) -> F:
    """Control zero has center 0. Control one has the given center. Target is 0."""
    risk0 = a**2 * p.variance + 1 - a**2 + (a * p.mean) ** 2
    risk1 = b**2 * p.variance + 1 - b**2 + (b * p.mean + (1 - b) * center) ** 2
    return risk1 - risk0


def compare() -> None:
    priors = [Belief(F(i, 4), F(j, 4)) for i, j in product(range(-4, 5), range(1, 10))]
    corners = [
        p for p in priors if abs(p.mean) == 1 and p.variance in (F(1, 4), F(9, 4))
    ]
    ref, radius = Belief(F(0), F(5, 4)), Belief(F(1), F(1))
    filtered = dict(zip(priors, priors, strict=True))
    for n in range(len(RECORD) + 1):
        if n:
            tick = RECORD[n - 1]
            radius, ref = propagate(ref, radius, tick), update(ref, tick)
            filtered = {p: update(q, tick) for p, q in filtered.items()}
        for p, q in filtered.items():
            if q != batch(p, RECORD[:n]):
                raise ArithmeticError("joint conditioning", n, p, q)
            if (
                abs(q.mean - ref.mean) > radius.mean
                or abs(q.variance - ref.variance) > radius.variance
            ):
                raise ArithmeticError("reference radius", n, p, q)
        if any(
            extreme(q.mean for q in filtered.values())
            != extreme(filtered[p].mean for p in corners)
            for extreme in (min, max)
        ):
            raise ArithmeticError("corner theorem", n)
        for a, b in product((F(1, 4), F(1, 2), F(3, 4)), repeat=2):
            curvature = b**2 - a**2
            slope = 2 * (curvature * ref.mean - b * (1 - b))
            penalty = (
                abs(slope) * radius.mean
                + abs(curvature) * radius.variance
                + max(F(0), -curvature) * radius.mean**2
            )
            lower = gap(ref, a, b, F(-1)) - penalty
            if any(gap(q, a, b, F(-1)) < lower for q in filtered.values()):
                raise ArithmeticError("action bound", n, a, b)
    print("Gaussian: 405 block solves, 3645 risk comparisons, 5 corner checks")


def boundaries() -> None:
    # The same observation and prior mean yield different controls just from variance.
    for y, expected in (
        (F(3, 5), (F(1, 2), F(29, 50))),
        (F(11, 20), (F(19, 40), F(107, 200))),
    ):
        tick = Tick(F(1), F(0), F(1), y)
        low, high = (update(Belief(F(2, 5), F(v)), tick) for v in (1, 9))
        if (low.mean, high.mean) != expected:
            raise ArithmeticError("variance changes gain", y)
        if (
            not gap(low, F(1, 2), F(1, 2), F(-1))
            >= 0
            > gap(high, F(1, 2), F(1, 2), F(-1))
        ):
            raise ArithmeticError("action reversal", y)
    # With unequal control decays every corner can favor the wrong interior action.
    for mean, var in product((-1, 0, 1), (F(1, 4), F(1, 2))):
        g = gap(Belief(F(mean), var), F(1, 4), F(3, 4), F(0))
        if g != (mean**2 + var - 1) / 2 or (g > 0) != (mean != 0):
            raise ArithmeticError("curvature obstruction", mean, var)
    print("Gaussian: exact tie and strict split, unequal-decay corner reversal")


if __name__ == "__main__":
    compare()
    boundaries()
