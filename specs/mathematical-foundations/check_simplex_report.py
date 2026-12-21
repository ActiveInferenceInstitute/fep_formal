"""Exact three-world comparison of subset lotteries with a score-price dual."""

from fractions import Fraction as F
from itertools import combinations, product

Triple = tuple[int, int, int]
Weights = tuple[F, F, F]
WORLDS = range(3)


def intersection(a: Triple, b: Triple) -> Weights | None:
    """Intersect two homogeneous planes with the probability triangle."""
    x = a[1] * b[2] - a[2] * b[1]
    y = a[2] * b[0] - a[0] * b[2]
    z = a[0] * b[1] - a[1] * b[0]
    total = x + y + z
    if not total:
        return None
    p = F(x, total), F(y, total), F(z, total)
    return p if min(p) >= 0 else None


def losses(offers: tuple[Triple, ...], k: int) -> list[Triple]:
    """Produce pure regrets by exhaustive enumeration of feasible subsets."""
    rewards = [
        tuple(sum(row[w] for row in draw) for w in WORLDS)
        for size in range(min(k, len(offers)) + 1)
        for draw in combinations(offers, size)
    ]
    best = [max(row[w] for row in rewards) for w in WORLDS]
    return sorted({tuple(best[w] - row[w] for w in WORLDS) for row in rewards})


def primal(rows: list[Triple]) -> tuple[F, F, F]:
    """Best pure draw, best pair, best lottery supported on at most three draws."""
    pure = F(min(map(max, rows)))
    pair = pure
    for a, b in combinations(rows, 2):
        for i, j in combinations(WORLDS, 2):
            delta = (a[i] - a[j]) - (b[i] - b[j])
            if delta and 0 < (p := F(b[j] - b[i], delta)) < 1:
                pair = min(pair, max(p * a[w] + (1 - p) * b[w] for w in WORLDS))
    best = pair
    for draws in combinations(rows, 3):
        p = intersection(
            tuple(row[0] - row[1] for row in draws),
            tuple(row[0] - row[2] for row in draws),
        )
        if p is not None:
            values = [sum(p[j] * draws[j][w] for j in WORLDS) for w in WORLDS]
            assert values[0] == values[1] == values[2]
            best = min(best, max(values))
    return pure, pair, best


def top(scores: list[F], k: int) -> F:
    """Charge the first excluded positive score, or zero if there is slack."""
    ordered = sorted((x for x in scores if x > 0), reverse=True)
    d = ordered[k] if k < len(ordered) else F(0)
    value = sum(ordered[:k], F(0))
    assert value == k * d + sum(max(0, x - d) for x in scores)
    return value


def dual(offers: tuple[Triple, ...], k: int) -> F:
    """Search boundaries where scores exchange rank or cross zero."""
    lines = {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
    for a, b in combinations((*offers, (0, 0, 0)), 2):
        lines.add(tuple(a[w] - b[w] for w in WORLDS))
    vertices = {intersection(a, b) for a, b in combinations(lines, 2)}
    oracle = [top([F(row[w]) for row in offers], k) for w in WORLDS]
    return max(
        sum(z[w] * oracle[w] for w in WORLDS)
        - top([sum(z[w] * row[w] for w in WORLDS) for row in offers], k)
        for z in vertices
        if z is not None
    )


def main() -> None:
    if not __debug__:
        raise RuntimeError("This checker requires assertions")
    example = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    assert primal(losses(example, 1)) == (1, 1, F(2, 3))
    assert dual(example, 1) == F(2, 3)
    games = mixed = triple = 0
    grid = (*product((-1, 1), repeat=3), (0, 0, 0))
    for n in range(4):
        for offers in product(grid, repeat=n):
            for k in range(n + 2):
                pure, pair, best = primal(losses(offers, k))
                price = dual(offers, k)
                assert 0 <= best == price <= pair <= pure, (offers, k, best, price)
                games += 1
                mixed += best < pure
                triple += best < pair
    print(
        f"Checked {games} games. Mixed strictly better in {mixed}. Three required in {triple}."
    )


if __name__ == "__main__":
    main()
