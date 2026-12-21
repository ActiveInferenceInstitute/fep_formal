"""Exact small instances of pre-commitment under two shared operating conditions."""

from fractions import Fraction as F
from itertools import combinations, product

Pair = tuple[int, int]


def oracle(scores: tuple[F, ...], k: int) -> F:
    return sum(sorted((x for x in scores if x > 0), reverse=True)[:k], F(0))


def primal(losses: list[Pair]) -> tuple[int, F]:
    """Enumerate all decisions, then equalize pairs whose worse endpoints differ."""
    pure = min(max(a, b) for a, b in losses)
    best = F(pure)
    for (a, b), (c, d) in product(losses, repeat=2):
        if a > b and d > c:
            p = F(d - c, a - b + d - c)
            left, right = p * a + (1 - p) * c, p * b + (1 - p) * d
            assert 0 < p < 1 and left == right
            best = min(best, left)
    return pure, best


def dual(scores: tuple[Pair, ...], k: int) -> F:
    """A different construction uses only changes to the ordering of the blended scores."""
    weights = {F(0), F(1)}
    for (a, b), (c, d) in combinations((*scores, (0, 0)), 2):
        slope = (a - b) - (c - d)
        if slope:
            z = F(d - b, slope)
            if 0 < z < 1:
                weights.add(z)
    high = oracle(tuple(F(a) for a, _ in scores), k)
    low = oracle(tuple(F(b) for _, b in scores), k)
    bounds = []
    for z in weights:
        blended = tuple(z * a + (1 - z) * b for a, b in scores)
        t = max(F(0), sorted((*blended, F(0), F(0)), reverse=True)[k])
        price = k * t + sum(max(F(0), v - t) for v in blended)
        assert price == oracle(blended, k)
        bounds.append(z * high + (1 - z) * low - price)
    return max(bounds)


def check(scores: tuple[Pair, ...], k: int) -> tuple[int, F]:
    benefits = [
        (sum(i for i, _ in s), sum(j for _, j in s))
        for m in range(min(k, len(scores)) + 1)
        for s in combinations(scores, m)
    ]
    a = max(x for x, _ in benefits)
    b = max(y for _, y in benefits)
    result = primal([(a - x, b - y) for x, y in benefits])
    assert 0 <= result[1] == dual(scores, k) <= result[0]
    return result


def main() -> None:
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert check(((1, 0), (0, 2)), 1) == (1, F(2, 3))
    assert check(((1, -1),), 1) == (1, F(1, 2))
    assert check(((3, 1), (1, 3)), 2) == (0, 0)
    choices = tuple(product((-1, 0, 1), repeat=2))
    games = strict = 0
    for n in range(4):
        for scores in product(choices, repeat=n):
            for k in range(n + 2):
                pure, mixed = check(scores, k)
                games += 1
                strict += int(mixed < pure)
    print(f"Checked {games} games. Randomization strictly improved {strict}.")


if __name__ == "__main__":
    main()
