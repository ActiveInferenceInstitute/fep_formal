"""Numerical cross-checks for sparse and asymmetric decodable refinements."""

from itertools import product
from math import exp, fsum, log

GRID = (0, 0.25, 0.5, 0.75, 1)
TOL = 1e-12


def equal(x, y):
    if abs(x - y) > TOL:
        raise ArithmeticError(x, y)


def kl(p, q):
    return fsum(x * log(x / y) for x, y in zip(p, q, strict=True) if x)


def entropy(p):
    return -fsum(x * log(x) for x in p if x)


def push(p, kernel):
    return tuple(
        fsum(x * y for x, y in zip(p, col, strict=True))
        for col in zip(*kernel, strict=True)
    )


def compose(g, h):
    return tuple(push(row, h) for row in g)


def correct(q, g):
    weights = [x * exp(entropy(row)) for x, row in zip(q, g, strict=True)]
    total = fsum(weights)
    p = tuple(x / total for x in weights)
    return p, push(p, g), log(total)


def increase(p, q, g, r):
    """Evaluate using KL and entropy to avoid differencing large log scores."""
    reported = push(p, g)
    return kl(reported, r) + entropy(reported) - kl(p, q) - entropy(p)


def check_refinements():
    count = strict = certificates = 0
    for x, a in product(GRID, repeat=2):
        q = (x, 1 - x)
        g = ((1, 0, 0), (0, a, 1 - a))
        tilted, corrected, level = correct(q, g)
        for t in GRID:
            p = (t, 1 - t)
            if all(not u or v for u, v in zip(p, q, strict=True)):
                equal(increase(p, q, g, corrected), level)
        for r in (push(q, g), corrected, (1 / 3,) * 3, (0.25, 0.25, 0.5)):
            equal(increase(tilted, q, g, r) - level, kl(corrected, r))
            certificates += 1
        for splits in product(GRID, repeat=3):
            h = tuple(
                tuple((s, 1 - s)[j % 2] if j // 2 == i else 0 for j in range(6))
                for i, s in enumerate(splits)
            )
            _, staged, level2 = correct(corrected, h)
            _, direct, combined = correct(q, compose(g, h))
            gap = level + level2 - combined
            equal(gap, kl(direct, staged))
            # Binary entropies coincide iff the two unordered split pairs agree.
            differs = (
                x != 1
                and a not in (0, 1)
                and abs(splits[1] - 0.5) != abs(splits[2] - 0.5)
            )
            if (gap > TOL) != differs or gap < -TOL:
                raise ArithmeticError(x, a, splits, gap)
            count += 1
            strict += differs
    return certificates, count, strict


def check_obstruction():
    count = exact = 0
    for p, t, a, b in product(GRID[1:-1], GRID[1:-1], GRID, GRID):
        q, r = (p, 1 - p), (t, 1 - t)
        g = ((a, 1 - a), (b, 1 - b))
        forecast = push(q, g)
        # Both policies incur the same outcome KL. Their ambiguities differ.
        independent = kl(forecast, r) + entropy(forecast)
        revealing = kl(forecast, r) + p * entropy(g[0]) + (1 - p) * entropy(g[1])
        change = revealing - independent + entropy(q)
        recoverable = {a, b} == {0, 1}
        if (abs(change) <= TOL) != recoverable or change < -TOL:
            raise ArithmeticError(q, r, g, change)
        count += 1
        exact += recoverable
    return count, exact


if __name__ == "__main__":
    cert, total, strict = check_refinements()
    cases, exact = check_obstruction()
    print(f"{cert} lower certificates, {total} cascades ({strict} strict penalties)")
    print(f"{cases} two-policy comparisons ({exact} preserved contrasts)")
