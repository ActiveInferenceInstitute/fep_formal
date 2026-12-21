"""Exhaustively check finite capacity, prices and the cost of a hard cap.

A coordinate of q counts half-slots. Scores, prices and the deterministic
primal and dual optima are integers. No tolerance or optimizer is used.
"""

from itertools import product

SCORES = (-1, 0, 1, 2)
PRICES = (0, 1, 2, 3)


def exhaustive(values: tuple[int, ...], k: int) -> int:
    """Enumerate every feasible subset, including the empty one."""
    return max(
        sum(x for x, take in zip(values, mask, strict=True) if take)
        for mask in product((False, True), repeat=len(values))
        if sum(mask) <= k
    )


def bound(values: tuple[int, ...], k: int, t: int) -> int:
    return k * t + sum(max(0, v - t) for v in values)


def check_batch(values: tuple[int, ...]) -> int:
    optima = []
    checks = 0
    for k in range(len(values) + 2):
        best = exhaustive(values, k)
        optima.append(best)
        knots = {0} | {v for v in values if v > 0}
        if min(bound(values, k, t) for t in knots) != best:
            raise ArithmeticError("attainment", values, k)
        for q in product((0, 1, 2), repeat=len(values)):
            slack = 2 * k - sum(q)
            if slack < 0:
                continue
            pairs = tuple(zip(values, q, strict=True))
            gain = sum(v * u for v, u in pairs)
            if gain > 2 * best:
                raise ArithmeticError("fractional improvement", values, k, q)
            for t in PRICES:
                gap = 2 * bound(values, k, t) - gain
                mismatch = sum(
                    (2 - u) * max(0, v - t) + u * max(0, t - v) for v, u in pairs
                )
                tight = (t == 0 or slack == 0) and all(
                    (v <= t or u == 2) and (v >= t or u == 0) for v, u in pairs
                )
                if gap != slack * t + mismatch or (gap == 0) != tight:
                    raise ArithmeticError("certificate", values, k, q, t)
                checks += 1
    for i in range(1, len(optima) - 1):
        if optima[i - 1] + optima[i + 1] > 2 * optima[i]:
            raise ArithmeticError("diminishing", values, i)
    return checks


def check_pool() -> tuple[int, int]:
    """Two equally likely batches. A pooled rule can buy twice in one batch."""
    count = strict = 0
    for pair in product(product(SCORES, repeat=2), repeat=2):
        for k in range(3):
            hard = sum(exhaustive(v, k) for v in pair)
            pooled = exhaustive(pair[0] + pair[1], 2 * k)
            dual = min(sum(bound(v, k, t) for v in pair) for t in PRICES)
            common = any(
                all(bound(v, k, t) == exhaustive(v, k) for v in pair) for t in PRICES
            )
            if hard > pooled or pooled != dual or common != (hard == pooled):
                raise ArithmeticError("pooled certificate", pair, k)
            count += 1
            strict += hard < pooled
    return count, strict


if __name__ == "__main__":
    cases = certificates = 0
    for size in range(5):
        for row in product(SCORES, repeat=size):
            certificates += check_batch(row)
            cases += 1
    pairs, losses = check_pool()
    print(f"Checked {cases} batches and {certificates} fractional certificates.")
    print(f"Hard capacity lowered payoff in {losses} of {pairs} pooled comparisons.")
