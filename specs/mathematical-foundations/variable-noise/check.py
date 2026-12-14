"""Check variable-noise preference onsets with integer signs and rational endpoints."""

import argparse
import csv
import hashlib
import io
import json
import re
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod
from pathlib import Path

CSV = Path(__file__).resolve().with_name("thresholds.csv")
GRID, STEPS = 128, 48
MARGINS = ("free", "fixed")
PAGE = CSV.with_name("index.html")


def check(test, message):
    if not test:
        raise ValueError(message)


def least(u, m):
    """Use the deviation coordinate r, with the free branch changing at u=3."""
    check(u >= 1 and m in MARGINS, "invalid width or margins")
    r = 1 - Q(1) / u
    if m == "fixed":
        return (1 - r**2) ** 2
    return 1 - 2 * r**2 if u <= 3 else (1 - r) ** 3 * (1 + 3 * r)


def sign(e, p):
    """Sign of 4b times the minimum gap, by positive-integer comparison."""
    a, b = e.numerator, e.denominator
    check(0 <= a <= b and p > 0, "invalid noise or product")
    # Empty powers contribute one, including at e=0 and e=1.
    left = p.numerator**b * 2 ** (4 * b) * a ** (4 * a) * (b - a) ** (4 * (b - a))
    right = p.denominator**b * b ** (4 * b)
    return (left > right) - (left < right)


def bracket(e, m):
    lo, hi = Q(1), Q(8)
    check(sign(e, least(hi, m)) == -1, "upper endpoint")
    if sign(e, least(lo, m)) == 0:
        check(e == Q(1, 2), "unexpected singleton tie")
        return lo, lo
    check(sign(e, least(lo, m)) == 1, "lower endpoint")
    for _ in range(STEPS):
        mid = (lo + hi) / 2
        s = sign(e, least(mid, m))
        if s == 0:
            return mid, mid
        if s > 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def vertex_product(u, m):
    """Independent constrained endpoint enumeration up to coordinate permutation."""
    floor = Q(1) / u
    if m == "fixed":
        rows = [(a, 2 - a, 2 - a, a) for a in (floor, 2 - floor)]
    else:
        rows = [(*triple, 4 - sum(triple)) for triple in product((floor, u), repeat=3)]
    return min(prod(row) for row in rows if all(floor <= x <= u for x in row))


def parity_factor(e):
    """Compute exp(4b times the signal) directly from the conditional laws."""
    b = e.denominator
    laws = [
        [(1 - e if x == (y ^ z) else e) / 2 for y, z in product((0, 1), repeat=2)]
        for x in (0, 1)
    ]
    check(all(sum(row) == 1 for row in laws), "channel normalization")
    check(all(sum(col) / 2 == Q(1, 4) for col in zip(*laws, strict=True)), "forecast")
    factor = Q(2) ** (8 * b)
    for row in laws:
        for q in row:
            if q:
                exponent = 2 * b * q
                check(exponent.denominator == 1, "noninteger conditional exponent")
                factor *= q ** int(exponent)
    return factor


def checked_sign(e, u, m, factor):
    p = vertex_product(u, m)
    check(least(u, m) == p, ("minimum", e, u, m))
    s = sign(e, p)
    observed = factor * p**e.denominator
    check(s == (observed > 1) - (observed < 1), ("conditional sign", e, u, m))
    return s


def root_bounds(q):
    """Enclose sqrt(q) by consecutive dyadics with denominator 2^128."""
    scale = 1 << 128
    n = isqrt((q.numerator * scale**2) // q.denominator)
    low, high = Q(n, scale), Q(n + 1, scale)
    check(low**2 <= q < high**2, "integer square root")
    return low, high


def quarter_radicals():
    """Independent bounds on the two analytic cutoffs from PreferenceThresholds."""
    free = tuple((54 + 3 * s) / 43 for s in root_bounds(Q(66)))
    fixed = tuple(
        1 / (1 - root_bounds(1 - 4 / s)[i]) for i, s in enumerate(root_bounds(Q(27)))
    )
    return {"free": free, "fixed": fixed}


def decimal(q):
    with localcontext() as ctx:
        ctx.prec = 48
        return format(Decimal(q.numerator) / Decimal(q.denominator), ".14f")


def calculate():
    table = io.StringIO()
    out = csv.writer(table, lineterminator="\n")
    out.writerow(
        (
            "flip",
            "margins",
            "lower",
            "upper",
            "lower_sign",
            "upper_sign",
            "midpoint_decimal",
            "reversal_witness",
        )
    )
    bands = {}
    # Both free parameterizations agree at the switch, including the vertex route.
    check(least(Q(3), "free") == vertex_product(Q(3), "free") == Q(1, 9), "junction")
    for i in range(GRID + 1):
        e = Q(i, GRID)
        factor = parity_factor(e)
        for m in MARGINS:
            bands[e, m] = bracket(e, m)
        left, right = bands[e, "free"][1], bands[e, "fixed"][0]
        witness = ""
        if e == Q(1, 2):
            check(bands[e, "free"] == bands[e, "fixed"] == (1, 1), "fair endpoint")
        else:
            check(1 < bands[e, "free"][0] <= left < right, ("separation", e))
            witness = (left + right) / 2
            check(
                [checked_sign(e, witness, m, factor) for m in MARGINS] == [-1, 1],
                ("witness", e),
            )
        for m in MARGINS:
            lo, hi = bands[e, m]
            check(1 <= lo <= hi <= 8 and hi - lo <= Q(7, 1 << STEPS), ("width", e, m))
            signs = [checked_sign(e, u, m, factor) for u in (lo, hi)]
            check(signs == ([0, 0] if lo == hi else [1, -1]), ("bracket", e, m))
            out.writerow((e, m, lo, hi, *signs, decimal((hi + lo) / 2), witness))
    for m in MARGINS:
        for i in range(GRID // 2):
            e, nxt = Q(i, GRID), Q(i + 1, GRID)
            check(bands[e, m] == bands[1 - e, m], ("reflection", e, m))
            check(bands[nxt, m][1] < bands[e, m][0], ("strict order", e, m))
    check(
        bands[Q(1, 4), "free"][1] < Q(19, 10) < bands[Q(1, 4), "fixed"][0],
        "quarter-noise separator",
    )
    check(
        [checked_sign(Q(1, 4), Q(19, 10), m, parity_factor(Q(1, 4))) for m in MARGINS]
        == [-1, 1],
        "quarter-noise witness",
    )
    # At e=0 or 1 the signal is ln(2) and the target product is 1/16.
    for e in (Q(0), Q(1)):
        lo, hi = bands[e, "free"]
        check(
            lo > 3 and lo**4 - 64 * lo + 48 < 0 < hi**4 - 64 * hi + 48,
            "deterministic free polynomial",
        )
        lo, hi = bands[e, "fixed"]
        a, b = root_bounds(Q(3))
        check(lo < 4 + 2 * a < 4 + 2 * b < hi, "deterministic fixed radical")
    for m, (a, b) in quarter_radicals().items():
        lo, hi = bands[Q(1, 4), m]
        check(lo < a < b < hi, ("analytic cutoff", m))
    return table.getvalue().encode("ascii"), bands


def render_grid(bands):
    """Render only the embedded data. Keep all surrounding authored HTML intact."""
    grid = []
    for k in range(GRID + 1):
        e = Q(k, GRID)
        free, fixed = (bands[e, m] for m in MARGINS)
        witness = (free[1] + fixed[0]) / 2 if free[1] < fixed[0] else None
        grid.append(
            [
                str(e),
                float(sum(free) / 2),
                float(sum(fixed) / 2),
                float(witness) if witness else None,
            ]
        )
    return json.dumps(grid, separators=(",", ":"))


def check_outputs(data, bands, write=False, table=CSV, html=PAGE):
    """Default mode checks both tracked projections without updating either."""
    page = html.read_text(encoding="utf-8")
    expected, count = re.subn(
        r"(?m)^([ \t]*const grid = )[^;]*;",
        lambda m: m[1] + render_grid(bands) + ";",
        page,
    )
    check(count == 1, "missing or duplicate chart data declaration")
    if write:
        table.write_bytes(data)
        html.write_text(expected, encoding="utf-8")
    check(table.read_bytes() == data, "thresholds.csv differs from exact recomputation")
    check(
        html.read_text(encoding="utf-8") == expected,
        "interactive grid differs from exact recomputation",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write",
        action="store_true",
        help="regenerate thresholds.csv and the chart data after checking",
    )
    args = parser.parse_args()
    data, bands = calculate()
    runs = {
        "flips": GRID + 1,
        "thresholds": len(bands),
        "max_bisections": STEPS,
        "max_width": str(max(hi - lo for lo, hi in bands.values())),
        "singleton_ties": sum(lo == hi for lo, hi in bands.values()),
        "vertex_and_channel_endpoint_signs": 2 * len(bands),
        "separating_witnesses": GRID,
        "reflected_pairs": GRID,
        "adjacent_decreases_to_half": GRID,
        "quarter_analytic_cutoffs_enclosed": 2,
        "deterministic_endpoint_checks": 4,
        "junction_free_product": "1/9",
        "quarter_signs_at_19_over_10": [-1, 1],
        "sha256": hashlib.sha256(data).hexdigest(),
    }
    check_outputs(data, bands, args.write)
    print(json.dumps(runs, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
