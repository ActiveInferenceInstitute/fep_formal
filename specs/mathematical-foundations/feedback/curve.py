"""Information cost across the entire binary decision frontier. Python 3.11+."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import pairwise, product

SYMBOL = "-01"
P = dict(zip(SYMBOL, map(F, ("3/4", "1/5", "1/20")), strict=True))
Q = dict(zip(SYMBOL, map(F, ("3/4", "1/8", "1/8")), strict=True))
MUST = {"0001", "0010", "0100", "1000"}


def histories():
    """Loop over all displayed histories. A valid copy has conditional mass 1/2."""
    rows = {}
    for w in map("".join, product(SYMBOL, repeat=4)):
        for flags in map("".join, product("01", repeat=3)):
            p, q = P[w[0]], Q[w[0]]
            for i, flip in enumerate(flags):
                x = w[i + 1]
                if flip == "1":
                    p *= P[x]
                    q *= Q[x]
                elif x != w[i]:
                    break
            else:
                rows[w, flags] = p / 8, q / 8
    return rows


def restrict(rows, code):
    buckets = defaultdict(lambda: [F(), F()])
    for h, (p, q) in rows.items():
        b = buckets[code(h)]
        b[0] += p
        b[1] += q
    return buckets


def knots(rows):
    by_ratio = defaultdict(lambda: [F(), F()])
    for p, q in rows.values():
        assert p > 0 and q > 0
        bucket = by_ratio[p / q]
        bucket[0] += p
        bucket[1] += q
    x = y = F()
    pts = [(x, y)]
    for _, (p, q) in sorted(by_ratio.items(), reverse=True):
        x += q
        y += p
        pts.append((x, y))
    assert (x, y) == (1, 1)
    return pts


def power(pts, size):
    for (a, b), (x, y) in pairwise(pts):
        if a <= size <= x:
            return b + (size - a) * (y - b) / (x - a)
    raise ValueError(size)


def fifth(h, extra="--00"):
    w, b = h
    if w in MUST:
        return w, int(b == "111")
    if w == extra:
        return w, int(b[2 if w == "--00" else 0])
    return w, None


def witness(rows, encode, pts):
    """Strongest two-history obstruction among all pairs in one class."""
    pairs = []
    for x, (px, qx) in rows.items():
        for y, (py, qy) in rows.items():
            delta = px * qy - py * qx
            if encode(x) == encode(y) and delta > 0:
                pairs.append((delta / (qx + qy), x, y))
    if not pairs:
        return None
    d, x, y = max(pairs)
    c = sum(rows[k][0] for k in [x, y]) / sum(rows[k][1] for k in [x, y])
    a = sum(q for p, q in rows.values() if p > c * q)
    raw = sum(p for p, q in rows.values() if p > c * q)
    assert raw == power(knots(rows), a)
    lost = raw - power(pts, a)
    assert 0 < d <= lost
    return {"accept": x, "reject": y, "lower": d, "cutoff": c, "size": a, "loss": lost}


def study():
    rows = histories()
    from recorder import histories as other

    assert rows == {(w, b): (p, q) for w, b, p, q in other()}
    assert len(rows) == 192
    levels = defaultdict(set)
    for (w, _), (p, q) in rows.items():
        levels[w].add(p / q)
    words = restrict(rows, lambda h: h[0])
    # A zero or blank copy has different effects. Equal consecutive
    # nonblank symbols allow a refresh or a copy with distinct ratios.
    required = {w for w in words if "00" in w or "11" in w}
    assert required == {w for w, s in levels.items() if len(s) > 1}
    assert len(required) == 40
    menu = []
    for w, s in sorted(levels.items()):
        width = (len(s) - 1).bit_length()
        menu.append({"word": w, "ratios": sorted(s), "bits": width, "mass": words[w]})
    assert Counter(map(len, levels.values())) == {1: 41, 2: 28, 3: 8, 4: 4}

    def sufficient(h):
        p, q = rows[h]
        w = h[0]
        return w, sorted(levels[w]).index(p / q)

    compressed = restrict(rows, sufficient)
    assert len(compressed) == 137
    for h, (p, q) in rows.items():
        m, n = compressed[sufficient(h)]
        # The same stochastic inverse reconstructs either input law.
        assert p / m == q / n == (p + q) / (m + n)

    designs = {
        "raw": rows,
        "hidden": words,
        "five": restrict(rows, fifth),
        "alternative": restrict(rows, lambda h: fifth(h, "00--")),
        "all": compressed,
        "ratio_only": restrict(rows, lambda h: rows[h][0] / rows[h][1]),
    }
    curves = {k: knots(v) for k, v in designs.items()}
    assert curves["all"] == curves["raw"] == curves["ratio_only"]
    assert curves["alternative"] == curves["five"]
    sizes = {x for c in curves.values() for x, _ in c} | {F(1, 10)}
    grid = []
    for x in sorted(sizes):
        a, b, c = (power(curves[k], x) for k in ("raw", "five", "hidden"))
        assert a >= b >= c
        grid.append((x, a, b, c))
    # Linear interpolation makes extrema and integrals exact on this grid.
    peaks = {}
    for i, name in [(2, "five"), (3, "hidden")]:
        gaps = [(r[1] - r[i], r[0]) for r in grid]
        d = max(g for g, _ in gaps)
        area = sum((a + b) * (y - x) / 2 for (a, x), (b, y) in pairwise(gaps))
        peaks[name] = {"gap": d, "at": [x for g, x in gaps if g == d], "area": area}
    assert peaks["five"]["gap"] > 0
    for a in map(F, ("0", "1/1000", "1/4", "3/4", "1")):
        for name in ("raw", "five", "hidden", "all"):
            mixture = {
                k: (a * p + (1 - a) * q, q) for k, (p, q) in designs[name].items()
            }
            pts = knots(mixture)
            for x in sizes | {t for t, _ in pts}:
                assert power(pts, x) == a * power(curves[name], x) + (1 - a) * x
    assert (
        power(curves["raw"], F(1, 10))
        == power(curves["five"], F(1, 10))
        == F(482359, 2560000)
    )
    assert power(curves["hidden"], F(1, 10)) == F(89621, 480000)
    assert witness(rows, sufficient, curves["all"]) is None
    return {
        "menu": menu,
        "grid": grid,
        "maxima": peaks,
        "classes": {k: len(v) for k, v in designs.items()},
        "five_pair": witness(rows, fifth, curves["five"]),
        "send": [sum(r["mass"][i] for r in menu if r["bits"]) for i in (0, 1)],
        "mean_bits": [sum(r["mass"][i] * r["bits"] for r in menu) for i in (0, 1)],
    }


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with all assertions enabled")
    print(json.dumps(study(), default=str, indent=2, sort_keys=True))
