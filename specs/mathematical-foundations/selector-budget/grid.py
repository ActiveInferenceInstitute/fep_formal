"""Exact checks of the budget curve against the primal cube and its cut edges."""

import hashlib
import json
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, pairwise, product

ZERO = F(0)
ONE = F(1)


def envelope(p, q, r, b, c):
    roots = {ZERO, ONE}
    for a, d, z in zip(p, q, r, strict=True):
        if a != d and ZERO < (z - d) / (a - d) < ONE:
            roots.add((z - d) / (a - d))
    lines = []
    for t in sorted(roots):
        v = (
            sum(abs(z - t * a - (1 - t) * d) for a, d, z in zip(p, q, r, strict=True))
            / 2
        )
        lines.append((v, t * b + (1 - t) * c, t))
    return lines


def classify(lines):
    flat = [m for v, m, _ in lines if not v]
    rising = [-m / v for v, m, _ in lines if v]
    if any(m <= 0 for m in flat):
        return "blocked", None
    if not rising:
        return "every", None
    return "critical", max(rising)


def final_ray(lines):
    v, b, t = min(lines)
    ratios = [(b - c) / (w - v) for w, c, _ in lines if w > v]
    return max([ZERO, *ratios]), v, b, t


def probes(lines, cutoff, threshold):
    special = {ZERO, ONE, F(2), cutoff}
    if threshold is not None and threshold >= ZERO:
        special.add(threshold)
    for (v, b, _), (w, c, _) in combinations(lines, 2):
        if v != w and (c - b) / (v - w) > ZERO:
            special.add((c - b) / (v - w))
    points = sorted(special)
    special.update((x + y) / 2 for x, y in pairwise(points))
    special.add(points[-1] + 1)
    return sorted(special)


def primal(p, q, r, b, c):
    """Translate each corner by the baseline, then cut edges at equal margins."""
    steps = tuple((z - a, z - d) for z, a, d in zip(r, p, q, strict=True))
    corners = {}
    for bits in product((0, 1), repeat=len(steps)):
        corners[bits] = tuple(
            sum(d * ab[k] for d, ab in zip(bits, steps, strict=True)) for k in (0, 1)
        )

    def value(budget):
        best = min(b, c)
        for bits, (x, y) in corners.items():
            m, n = b + x * budget, c + y * budget
            best = max(best, min(m, n))
            for bit, (s, t) in zip(bits, steps, strict=True):
                if not bit and s != t:
                    increment = (n - m) / (s - t)
                    if 0 <= increment <= budget:
                        assert m + s * increment == n + t * increment
                        best = max(best, m + s * increment)
        return best

    return value


def check(p, q, r, b, c, counts):
    lines = envelope(p, q, r, b, c)
    kind, threshold = classify(lines)
    cutoff, slope, offset, _ = final_ray(lines)
    counts[kind] += 1
    counts["plateau" if slope == 0 else "positive_final_slope"] += 1
    if cutoff > 0:
        counts["delayed_ray"] += 1
    if threshold is not None:
        counts[
            "critical_"
            + (
                "zero"
                if threshold == 0
                else "positive"
                if threshold > 0
                else "negative"
            )
        ] += 1
    value = primal(p, q, r, b, c)
    previous = None
    secant = None
    curve = []
    for budget in probes(lines, cutoff, threshold):
        rho = value(budget)
        costs = [(v * budget + m, v) for v, m, _ in lines]
        assert rho == min(cost for cost, _ in costs)
        active = [v for cost, v in costs if cost == rho]
        assert (budget >= cutoff) == (rho == offset + slope * budget)
        if kind == "critical":
            assert (rho > 0) == (budget > threshold)
            assert (rho == 0) == (budget == threshold)
            assert (rho < 0) == (budget < threshold)
            if budget == threshold:
                counts["closed_boundary_false_wins"] += 1
        else:
            assert (rho > 0) == (kind == "every")
        if kind == "blocked" and all(m + v * budget > 0 for v, m, _ in lines if v):
            counts["dropped_flat_false_wins"] += 1
        if previous is not None:
            last_budget, last_rho, last_slopes = previous
            rate = (rho - last_rho) / (budget - last_budget)
            assert 0 <= max(active) <= rate <= min(last_slopes) <= 1
            assert secant is None or rate <= secant
            secant = rate
        previous = budget, rho, active
        if len(set(active)) > 1:
            counts["kink"] += 1
        counts["budgets"] += 1
        curve.append([str(budget), str(rho)])
    return curve


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    laws = [
        tuple(F(x, 2) for x in xyz)
        for xyz in product(range(3), repeat=3)
        if sum(xyz) == 2
    ]
    counts = Counter()
    digest = hashlib.sha256()
    for p, q, r in product(laws, repeat=3):
        for b, c in product((F(-1, 4), ZERO, F(1, 4)), repeat=2):
            counts["profiles"] += 1
            curve = check(p, q, r, b, c, counts)
            digest.update(
                json.dumps([p, q, r, b, c, curve], default=str).encode() + b"\n"
            )
    assert counts["profiles"] == 1944 and counts["budgets"] == 13896
    assert (counts["blocked"], counts["every"], counts["critical"]) == (444, 6, 1494)
    assert (
        counts["critical_negative"],
        counts["critical_zero"],
        counts["critical_positive"],
    ) == (210, 504, 780)
    assert (
        digest.hexdigest()
        == "34f911216b7919575057891d94aa72ae80a6dcc1e377d271d3ab4c5668013a41"
    )
    assert (
        counts["closed_boundary_false_wins"] > 0
        and counts["dropped_flat_false_wins"] > 0
    )
    print(
        json.dumps(
            {"profiles_sha256": digest.hexdigest(), "counts": counts},
            sort_keys=True,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
