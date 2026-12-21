"""Compare direct binary risks with all maximin certificates on small grids."""

from itertools import product

Vector = tuple[int, ...]
CELLS = tuple(product(range(3), range(2)))  # report, state


def tables(n: int) -> tuple[Vector, ...]:
    return tuple(p for p in product(range(n + 1), repeat=6) if sum(p) == n)


def mistakes(rule: Vector) -> Vector:
    # Each entry of the rule is twice the probability of predicting one.
    return tuple(rule[y] if x == 0 else 2 - rule[y] for y, x in CELLS)


def risk(mass: Vector, errors: Vector) -> int:
    return sum(u * e for u, e in zip(mass, errors, strict=True))


def check(source: Vector, k: int) -> tuple[int, int, int, int]:
    # Replace k/4 of source (denominator four) with noise (denominator two).
    # Each target sums to sixteen. Risk numerators have denominator 32.
    targets = [
        tuple((4 - k) * u + 2 * k * v for u, v in zip(source, noise, strict=True))
        for noise in tables(2)
    ]
    assert len(targets) == 21 and all(sum(row) == 16 for row in targets)
    costs = {
        rule: [risk(mass, mistakes(rule)) for mass in targets]
        for rule in product(range(3), repeat=3)
    }
    strict = ties = pooled = guards = 0
    for base in product((0, 2), repeat=3):
        edges = [
            source[2 * y + 1 - a // 2] - source[2 * y + a // 2]
            for y, a in enumerate(base)
        ]
        score = (4 - k) * sum(max(0, g) for g in edges) - 4 * k
        revised = tuple(2 - a if g > 0 else a for a, g in zip(base, edges, strict=True))
        worst = {
            rule: min(i - j for i, j in zip(costs[base], row, strict=True))
            for rule, row in costs.items()
        }
        assert max(worst.values()) == 2 * max(0, score)
        assert worst[revised if score > 0 else base] == max(worst.values())
        strict += score > 0
        ties += score == 0
        pooled += score > 0 and all((4 - k) * g < 4 * k for g in edges)
        for rule, observed in worst.items():
            rates = [abs(b - a) for a, b in zip(base, rule, strict=True)]
            peak = max(rates)
            gain = sum(r * g for r, g in zip(rates, edges, strict=True))
            assert observed == (4 - k) * gain - 4 * k * peak
            assert observed <= peak * score
            if score < 0 and observed >= 0:
                assert rule == base
            if observed == peak * score and k < 4:
                for r, g in zip(rates, edges, strict=True):
                    assert g == 0 or r == (peak if g > 0 else 0)
            guards += 1
    return strict, ties, pooled, guards


def main() -> None:
    if not __debug__:
        raise RuntimeError("Assertions required")
    runs = [check(p, k) for p in tables(4) for k in range(5)]
    assert len(runs) == 630
    total = tuple(map(sum, zip(*runs, strict=True)))
    assert total == (1152, 432, 96, 136080)
    print("Positive, boundary, joint only, fixed policies:", total)
    print("Direct target comparisons:", total[-1] * 21)


if __name__ == "__main__":
    main()
