"""Exact suffix certificates for chronological gains and noisy reset records."""

from collections import Counter
from collections.abc import Callable
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from runpy import run_path

Row = tuple[F, ...]
Kernel = tuple[Row, ...]
ZERO, HALF, ONE = F(0), F(1, 2), F(1)

# Reuse the slice's finite filter without adding a directory to sys.path in -I.
helpers = run_path(str(Path(__file__).with_name("check.py")))
tv: Callable[[Row, Row], F] = helpers["tv"]
reset_kernel: Callable[[F], Kernel] = helpers["reset_kernel"]
update: Callable[[Row, Kernel, Row], tuple[F, Row]] = helpers["update"]


def capped(gains: Row) -> F:
    radius = ONE
    for gain in gains:
        radius = min(ONE, gain * radius)
    return radius


def shortest(gains: Row, threshold: F) -> int | None:
    """Scan backwards until a suffix product is strictly below threshold."""
    value = ONE
    if value < threshold:
        return 0
    for length, gain in enumerate(reversed(gains), 1):
        value *= gain
        if value < threshold:
            return length
    return None


def suffix_radii(gains: Row) -> Row:
    """Recompute each possible restart in chronological order, including empty."""
    return tuple(capped(gains[i:]) for i in range(len(gains), -1, -1))


def exhaustive() -> None:
    grid = (ZERO, F(1, 100), HALF, ONE, F(10))
    tested = 0
    for n in range(6):
        for gains in product(grid, repeat=n):
            products = [prod(gains[i:], start=ONE) for i in range(n, -1, -1)]
            radii = suffix_radii(gains)
            if any(r != min(products[: k + 1]) for k, r in enumerate(radii)):
                raise ArithmeticError("minimum suffix product", gains)
            for threshold in {*products, ZERO, F(1, 20), HALF, F(2)}:
                first = next((k for k, r in enumerate(radii) if r < threshold), None)
                if shortest(gains, threshold) != first:
                    raise ArithmeticError("shortest certificate", gains, threshold)
            tested += 1
    large_first = (F(10), F(1, 100))
    if (
        tested != 3906
        or capped(large_first) != F(1, 100)
        or capped(large_first[::-1]) != F(1, 10)
        or shortest(large_first, F(1, 20)) != 1
        or shortest(large_first[::-1], F(1, 20)) is not None
    ):
        raise ArithmeticError("chronological cap", tested)
    print(f"Memory: {tested} gain lists, including zero and strict cutoffs")


def reset_records() -> None:
    """At each suffix, restart from each vertex and one mixed belief."""
    d = HALF
    kernel = reset_kernel(d)
    left = (ONE, ZERO, ZERO)
    starts = (left, (F(2, 3), ZERO, F(1, 3)), (F(1, 8), F(1, 4), F(5, 8)))
    restarts = (left, (ZERO, ONE, ZERO), (ZERO, ZERO, ONE), starts[-1])
    counts: Counter[int | None] = Counter()
    pairs = 0
    for e in (F(1, 4), HALF, F(3, 4)):
        # Both sensor columns are positive, so every restart is feasible.
        columns = ((HALF, HALF, 1 - e / 2), (HALF, HALF, e / 2))
        # A restart depends only on the suffix, never on the reference gains.
        outcomes: dict[tuple[int, ...], tuple[Row, ...]] = {(): restarts}
        for n in range(1, 6):
            for w in product(range(2), repeat=n):
                outcomes[w] = tuple(
                    update(q, kernel, columns[w[-1]])[1] for q in outcomes[w[:-1]]
                )
        for prior, word in product(starts, product(range(2), repeat=5)):
            p: Row = prior
            factors = []
            for bit in word:
                z, p = update(p, kernel, columns[bit])
                factors.append(d * max(columns[bit]) / z)
            gains = tuple(factors)
            radii = suffix_radii(gains)
            # Guess live or reset with 0-1 loss. The contrast has width 2.
            gap = p[2] - (p[0] + p[1])
            length = shortest(gains, abs(gap) / 2)
            counts[length] += 1
            for k, radius in enumerate(radii):
                certified = 2 * radius < abs(gap)
                if certified != (length is not None and k >= length):
                    raise ArithmeticError("strict cutoff", e, prior, word, k)
                for q in outcomes[word[len(word) - k :]]:
                    if tv(p, q) > radius:
                        raise ArithmeticError("posterior radius", e, word, k, p, q)
                    if certified and gap * (q[2] - (q[0] + q[1])) <= 0:
                        raise ArithmeticError("opposite choice or tie", e, word, k)
                    pairs += 1
            # Guessing the live label cannot be certified for arbitrary
            # restarts. The first two vertices retain opposite preferences.
            a, b = outcomes[word][:2]
            if (
                not (a[0] > a[1] and b[0] < b[1])
                or shortest(gains, abs(p[0] - p[1]) / 2) is not None
            ):
                raise ArithmeticError("persistent disagreement", e, word)
            if (
                e == HALF
                and prior == left
                and word == (0, 1, 0, 1, 1)
                and (gap, radii[4], radii[5], length)
                != (F(15, 19), F(15, 38), F(9, 38), 5)
            ):
                raise ArithmeticError("four-reading equality", gap, radii)
    if counts != {2: 143, 3: 37, 4: 30, 5: 16, None: 62} or pairs != 6912:
        raise ArithmeticError("reset grid", counts, pairs)
    print(f"Memory: {pairs} posterior pairs, 226 strict certificates in 288 records")


if __name__ == "__main__":
    exhaustive()
    reset_records()
