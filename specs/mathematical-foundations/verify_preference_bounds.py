"""Independent exact preference extrema and direct noisy-parity costs. Python 3.11+."""

from fractions import Fraction as Q
from itertools import product
from math import isclose, log, prod, sqrt

BITS = (0, 1)
PAIRS = tuple(product(BITS, repeat=2))
LAW = {(x, y, x ^ y ^ n): Q((3, 1)[n], 16) for x, y, n in product(BITS, repeat=3)}
FAIR = {0: Q(1, 2), 1: Q(1, 2)}
SCALE = Q(27, 16)


def cost(labels, preference):
    """Compute KL and conditional entropy without using the gap identity."""
    if sum(preference.values()) != 1 or min(preference.values()) <= 0:
        raise ValueError("A normalized positive preference is required")
    conditional = {
        (x, w): sum(
            2 * p for event, p in LAW.items() if event[0] == x and labels(event) == w
        )
        for x in BITS
        for w in preference
    }
    predictive = {w: (conditional[0, w] + conditional[1, w]) / 2 for w in preference}
    assert sum(predictive.values()) == 1
    kl = sum(p * log(p / preference[w]) for w, p in predictive.items())
    return kl - sum(p * log(p) for p in conditional.values()) / 2


def vertices(u):
    """Activate any three box faces and determine the fourth ratio by normalization."""
    if u < 1:
        raise ValueError("U must be at least one")
    for v in product((1 / u, u), repeat=3):
        remainder = 4 - sum(v)
        if 1 / u <= remainder <= u:
            for j in range(4):
                yield (*v[:j], remainder, *v[j:])


def minimum(u):
    return (4 - u - 2 / u) / u if u <= 3 else (4 - 3 / u) / u**3


def fixed_minimum(u):
    return ((2 - 1 / u) / u) ** 2


def direct(separate, ratios):
    preference = dict(zip(PAIRS, (v / 4 for v in ratios), strict=True))
    answer = separate - cost(lambda e: e[1:], preference)
    assert isclose(answer, log(SCALE * prod(ratios)) / 4, rel_tol=0, abs_tol=2e-15)
    return answer


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions to run the controls")
    assert sum(LAW.values()) == 1
    for y, z in PAIRS:
        assert sum(LAW[x, y, z] for x in BITS) == Q(1, 4)
    separate = cost(lambda e: e[1], FAIR) + cost(lambda e: e[2], FAIR)
    assert direct(separate, [Q(1)] * 4) > 0
    count = 0
    segments = 0
    for i in range(701):
        u = 1 + Q(i, 100)
        extrema = set(vertices(u))
        assert min(map(prod, extrema)) == minimum(u)
        for v in extrema:
            assert sum(v) == 4 and 1 / u <= min(v) <= max(v) <= u
            direct(separate, v)
        count += len(extrema)
        lower = 1 / u
        free = (
            (u, 4 - u - 2 / u, lower, lower)
            if u <= 3
            else (4 - 3 / u, lower, lower, lower)
        )
        fixed = (lower, 2 - lower, 2 - lower, lower)
        assert free in extrema and prod(free) == minimum(u)
        assert minimum(u) <= prod(fixed) == fixed_minimum(u)
        for seed in (free, fixed):
            for j in range(11):
                law = tuple((j * x + 10 - j) / 10 for x in seed)
                assert sum(law) == 4 and lower <= min(law) <= max(law) <= u
                if seed == fixed:
                    a, b, c, d = law
                    assert a + b == c + d == a + c == b + d == 2
                assert prod(seed) <= prod(law) <= 1
                direct(separate, law)
                segments += 1
        if u == Q(19, 10):
            assert direct(separate, free) < 0 < direct(separate, fixed)
    assert count == 4393 and segments == 15422
    assert minimum(Q(3)) == Q(1, 9)
    assert SCALE * minimum(Q(1822607, 10**6)) > 1 > SCALE * minimum(Q(1822608, 10**6))
    assert (
        SCALE * fixed_minimum(Q(1922305, 10**6))
        > 1
        > SCALE * fixed_minimum(Q(1922306, 10**6))
    )
    first = (54 + 3 * sqrt(66)) / 43
    second = 1 / (1 - sqrt(1 - 4 / sqrt(27)))
    assert isclose(SCALE * minimum(first), 1, rel_tol=0, abs_tol=2e-15)
    assert isclose(SCALE * fixed_minimum(second), 1, rel_tol=0, abs_tol=2e-15)
    print(f"{count} distinct vertices across 701 bounds, {segments} segment checks")
    print(f"First possible ties at {first:.10f} and {second:.10f}")


if __name__ == "__main__":
    main()
