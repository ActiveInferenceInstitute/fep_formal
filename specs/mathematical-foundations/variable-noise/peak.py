"""Bound both maximizing probabilities with rational logarithm enclosures."""

import argparse
import json
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

OUTPUT = Path(__file__).resolve().with_name("peak.json")
TERMS = 32
STEPS = 72


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def series(q):
    """For 1 <= q <= 2, 0 <= t <= 1/3. Bound the odd-power tail geometrically."""
    require(1 <= q <= 2, "argument outside the reduced interval")
    q = Q(q)
    t = (q - 1) / (q + 1)
    lower = sum(2 * t ** (2 * n + 1) / (2 * n + 1) for n in range(TERMS))
    remainder = 2 * t ** (2 * TERMS + 1) / ((2 * TERMS + 1) * (1 - t * t))
    return lower, lower + remainder


def log_bounds(q):
    """Enclose ln(q) by shifting q into the reduced interval with powers of two."""
    require(q > 0, "logarithm needs a positive argument")
    q = Q(q)
    k = q.numerator.bit_length() - q.denominator.bit_length()
    scale = Q(2) ** k
    if q < scale:
        scale /= 2
        k -= 1
    low, high = series(q / scale)
    shifts = [k * a for a in series(Q(2))]
    return low + min(shifts), high + max(shifts)


def sign(e):
    """Compare the information signal at e with ln(9)/4, using no floats."""
    require(0 <= e <= 1, "flip probability must lie between zero and one")
    e = Q(e)
    terms = [(Q(2), 1), (Q(9), Q(-1, 4)), (e, e), (1 - e, 1 - e)]
    lo, hi = Q(0), Q(0)
    for q, weight in terms:
        if weight:
            left, right = sorted(weight * a for a in log_bounds(q))
            lo += left
            hi += right
    require(lo > 0 or hi < 0, "interval cannot decide sign")
    return 1 if lo > 0 else -1


def as_text(q):
    with localcontext() as ctx:
        ctx.prec = 40
        return format(Decimal(q.numerator) / Decimal(q.denominator), ".20f")


def interval(lo, hi):
    return {
        "lower": str(lo),
        "upper": str(hi),
        "rounded_midpoint": as_text((lo + hi) / 2),
    }


def calculate():
    lo, hi = Q(0), Q(1, 2)
    for _ in range(STEPS):
        x = (lo + hi) / 2
        if sign(x) > 0:
            lo = x
        else:
            hi = x
    bounds = [lo, hi, 1 - hi, 1 - lo]
    signs = [sign(x) for x in bounds]
    require(signs == [1, -1, -1, 1], "signal signs at the maximizing brackets")
    require(0 < lo < hi < Q(1, 2), "maximizers must be interior and distinct")
    scale = 2 ** (STEPS + 1)
    n = isqrt((2 * scale**2) // 3)
    low, high = Q(n, scale), Q(n + 1, scale)
    require(low**2 < Q(2, 3) < high**2, "square-root endpoints")
    require(hi - lo == high - low == Q(1, scale), "bracket width")
    return {
        "flip_probabilities": [interval(lo, hi), interval(1 - hi, 1 - lo)],
        "endpoint_signs": signs,
        "normalized_maximum": interval(low - Q(2, 3), high - Q(2, 3)),
        "width_of_each_bracket": str(hi - lo),
        "terms_per_log": TERMS,
        "bisections": STEPS,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh peak.json")
    args = parser.parse_args()
    raw = (json.dumps(calculate(), sort_keys=True, indent=2) + "\n").encode()
    if args.write:
        OUTPUT.write_bytes(raw)
    require(OUTPUT.read_bytes() == raw, "peak.json differs from exact recomputation")
    print(raw.decode(), end="")


if __name__ == "__main__":
    main()
