"""Exact randomized tests for independent two-command retries at half reliability.

Positive means deciding for the candidate. The observer sees reports only.
Integer masses use a common denominator. No simulation or logarithmic sorting.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction


def counts(n: int) -> dict[Fraction, tuple[int, int]]:
    """Return likelihood-ratio classes as candidate and comparator numerators."""
    if n < 0:
        raise ValueError("negative episode count")
    rows: dict[Fraction, tuple[int, int]] = {}
    # Passive class, observed command zero on retry, observed command one on retry.
    # Both laws condition identically within the first class.
    for k in range(n + 1):
        part = math.comb(n, k) * 30 ** (n - k)
        for j in range(k + 1):
            mult = part * math.comb(k, j)
            p = mult * 8**j * 2 ** (k - j)
            q = mult * 5**k
            key = Fraction(p, q)
            x, y = rows.get(key, (0, 0))
            rows[key] = x + p, y + q
    if any(total != 40**n for total in map(sum, zip(*rows.values(), strict=True))):
        raise ArithmeticError("unnormalized counts")
    return rows


def best(n: int, alpha: Fraction = Fraction(1, 10)) -> dict:
    """Threshold test of maximum power at exactly the given false-positive rate."""
    if not isinstance(alpha, Fraction) or not 0 < alpha < 1:
        raise ValueError("expected a rational rate strictly between zero and one")
    rows = counts(n)
    scale = 40**n
    left = alpha * scale
    power = 0
    for ratio in sorted(rows, reverse=True):
        p, q = rows[ratio]
        if left <= q:
            coin = left / q
            hit = (power + coin * p) / scale

            def accept(x, coin=coin, ratio=ratio):
                return coin if x == ratio else int(x > ratio)

            # Evaluate the entire threshold decision separately under both laws.
            actual = tuple(
                sum(accept(x) * row[j] for x, row in rows.items()) / scale
                for j in (0, 1)
            )
            if actual != (hit, alpha) or not 0 <= coin <= 1:
                raise ArithmeticError("invalid randomized decision")
            return {
                "n": n,
                "false_positive": alpha,
                "power": hit,
                "cutoff": ratio,
                "tie_probability": coin,
                "classes": len(rows),
            }
        power += p
        left -= q
    raise ArithmeticError("no threshold")


def boundary():
    """More independent episodes may be ignored. Check both sides of the boundary."""
    target = Fraction(9, 10)
    lo, hi = 0, 100
    if best(hi)["power"] < target:
        raise ArithmeticError("unbracketed threshold")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if best(mid)["power"] >= target:
            hi = mid
        else:
            lo = mid
    previous, first = best(lo), best(hi)
    if not previous["power"] < target <= first["power"]:
        raise ArithmeticError("bad boundary")
    return previous, first


if __name__ == "__main__":
    print(
        json.dumps(
            [
                {**r, "power_decimal": format(float(r["power"]), ".10f")}
                for r in boundary()
            ],
            default=str,
            indent=2,
        )
    )
