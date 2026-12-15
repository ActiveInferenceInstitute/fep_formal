"""Finite rational check of the optimal common perturbation for two score margins."""

import hashlib
import json
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


def certify(p, q, r, b, budget):
    """Minimize the dual at breakpoints. Recover a common perturbation on the maximizing face."""
    if not all(isinstance(x, (int, F)) for x in (*p, *q, *r, *b, budget)):
        raise TypeError("Use rational inputs")
    p, q, r, b = (tuple(map(F, seq)) for seq in (p, q, r, b))
    budget = F(budget)
    assert len(b) == 2
    assert len(p) == len(q) == len(r) and budget >= 0
    assert all(min(law) >= 0 and sum(law) == 1 for law in (p, q, r))
    weights = {F(0), F(1)}
    for x, y, z in zip(p, q, r, strict=True):
        if x != y:
            root = (z - y) / (x - y)
            if 0 < root < 1:
                weights.add(root)

    def coefficient(w):
        return [z - w * x - (1 - w) * y for x, y, z in zip(p, q, r, strict=True)]

    def pay(w):
        return (
            w * b[0] + (1 - w) * b[1] + budget * sum(abs(t) for t in coefficient(w)) / 2
        )

    upper, w = min((pay(w), w) for w in weights)

    def score(s, j, d):
        return b[j] + sum((z - x) * t for z, x, t in zip(r, s, d, strict=True))

    slopes = [y - x for x, y in zip(p, q, strict=True)]

    def one_sided(side):
        # A zero coefficient leaves the corresponding logit unconstrained.
        d = [
            budget if value > 0 or (not value and side * t > 0) else F(0)
            for value, t in zip(coefficient(w), slopes, strict=True)
        ]
        return d, score(p, 0, d) - score(q, 1, d)

    low, left = one_sided(-1)
    high, right = one_sided(+1)
    assert left <= right
    if w == 0:
        assert right >= 0
        d = high
    elif w == 1:
        assert left <= 0
        d = low
    else:
        assert left <= 0 <= right
        s = -left / (right - left) if left < right else F(0)
        d = [x * (1 - s) + y * s for x, y in zip(low, high, strict=True)]
    assert all(0 <= t <= budget for t in d)
    margins = score(p, 0, d), score(q, 1, d)
    assert min(margins) == upper == w * margins[0] + (1 - w) * margins[1]
    return upper, w, d, margins


def independent(p, q, r, b, budget):
    """Direct primal solution by projecting the full logit box into the margin plane."""
    points = set()
    for d in product((F(0), budget), repeat=len(p)):

        def effect(law, d=d):
            return sum(x * y for x, y in zip(d, law, strict=True))

        points.add((b[0] + effect(r) - effect(p), b[1] + effect(r) - effect(q)))
    best = max(map(min, points))
    for (x, y), (u, v) in combinations(points, 2):
        if (x - y) * (u - v) < 0:
            # Intersect the line segment with the diagonal. Parallel and
            # coincident segments never improve both endpoint minima.
            t = (y - x) / ((u - v) - (x - y))
            assert 0 < t < 1 and x + t * (u - x) == y + t * (v - y)
            best = max(best, x + t * (u - x))
    return (
        best,
        min(map(min, points)),
        min(max(coord) for coord in zip(*points, strict=True)),
    )


def log_bounds(n):
    """Enclose log(n) using 18 positive terms and an explicit geometric remainder."""
    t = F(n - 1, n + 1)
    low = sum(2 * t**k / k for k in range(1, 36, 2))
    return low, low + 2 * t**37 / (37 * (1 - t * t))


def physical():
    # Two equally probable initial states. Action 0 in the first and action 1
    # in the second both lead to a uniform-emission state. The other transitions
    # lead to states emitting outcomes 0 and 1 with certainty, respectively.
    u = (F(1, 3),) * 3
    e0 = (F(1), F(0), F(0))
    e1 = (F(0), F(1), F(0))
    kernel = ((u, e0), (e1, u))

    def predict(selection):
        laws = [kernel[a][s] for s, a in enumerate(selection)]
        return tuple(sum(col) / 2 for col in zip(*laws, strict=True))

    p, q, r = map(predict, [(0, 0), (1, 1), (0, 1)])
    assert (
        p == (F(2, 3), F(1, 6), F(1, 6)) and q == (F(1, 6), F(2, 3), F(1, 6)) and r == u
    )

    # Each row's ambiguity and the predictive entropy are exact linear
    # combinations of log 2 and log 3. Recompute both from the actual masses.
    def cost(selection):
        def entropy(law):
            # -log x represented as a pair (a,b) for a log 2 + b log 3.
            coeff = {F(1): (0, 0), F(1, 3): (0, 1), F(2, 3): (-1, 1), F(1, 6): (1, 1)}
            return tuple(sum(x * coeff[x][i] for x in law if x) for i in range(2))

        rows = [entropy(kernel[a][s]) for s, a in enumerate(selection)]
        return tuple(
            sum(pair) / 2 - h
            for pair, h in zip(
                zip(*rows, strict=True), entropy(predict(selection)), strict=True
            )
        )

    assert cost((0, 1)) == (0, 0)
    assert cost((0, 0)) == cost((1, 1)) == (F(1, 3), F(-1, 2))
    a, A = log_bounds(2)
    c, C = log_bounds(3)
    lower, upper = a / 3 - C / 2, A / 3 - c / 2
    assert F(-319, 1000) < lower < upper < F(-318, 1000)
    for g in (lower, upper):
        for L in (F(1), F(2)):
            rho, w, d, margins = certify(p, q, r, (g, g), L)
            reference, worst, individual = independent(p, q, r, (g, g), L)
            # The minimum is flat. The optimizer takes the first crossing.
            assert w == F(1, 3)
            for weight in (w, F(1, 2), F(2, 3)):
                check_witness(p, q, r, (g, g), L, (rho, weight, d, margins))
            assert d == [0, 0, L] and margins == (rho, rho)
            assert rho == reference == g + L / 6
            assert individual == g + L / 3 and individual > 0
            assert (rho > 0) == (L == 2)
            assert worst == g - L / 3
    return {
        "p0": list(map(str, p)),
        "p1": list(map(str, q)),
        "selected": list(map(str, r)),
        "b": "log(2)/3 - log(3)/2",
        "b_bounds": list(map(str, (lower, upper))),
        "budget_1": "separate positive, joint negative",
        "budget_2": "joint positive",
    }


def subtract(left, right):
    return tuple(a - b for a, b in zip(left, right, strict=True))


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def edge_reference(p, q, r, b, c, width):
    """Evaluate the cube corners and all crossings on its edges."""
    rows = subtract(r, p), subtract(r, q)
    corners = list(product((0, width), repeat=len(r)))
    candidates = list(corners)
    diff = subtract(q, p)
    for d in corners:
        for i, x in enumerate(diff):
            if d[i] or not x:
                continue
            t = (c - b - dot(diff, d)) / x
            if 0 < t < width:
                candidates.append(d[:i] + (t,) + d[i + 1 :])
    return max((min(b + dot(rows[0], d), c + dot(rows[1], d)), d) for d in candidates)


def check_witness(p, q, r, b, budget, result):
    """Check a claimed certificate directly, without running the optimizer."""
    value, weight, d, margins = result
    assert 0 <= weight <= 1 and all(0 <= x <= budget for x in d)
    assert margins == tuple(
        cost + dot(d, r) - dot(d, law) for cost, law in zip(b, (p, q), strict=True)
    )
    assert min(margins) == value
    # The supporting mixture bounds every feasible common vector.
    upper = weight * b[0] + (1 - weight) * b[1]
    for x, y, z in zip(p, q, r, strict=True):
        upper += budget * max(0, z - weight * x - (1 - weight) * y)
    assert value == upper


def negative_controls():
    """Each incorrect prescription must fail the same witness checker."""
    p, q = (1, 0, 0), (0, 1, 0)
    r, b = (F(1, 2), F(1, 2), 0), (F(-1, 4), F(-1, 4))
    value, w, d, margins = certify(p, q, r, b, 1)
    assert value == F(-1, 4) and w == F(1, 2)
    check_witness(p, q, r, b, 1, (value, w, d, margins))
    separate = independent(p, q, r, b, F(1))[2]
    assert separate == F(1, 4)
    mutants = {
        "reversed cost difference": certify(p, q, r, tuple(-x for x in b), 1),
        "endpoints only": (value, F(0), d, margins),
        "two separately optimized margins": (
            separate,
            w,
            (0, 1, 0),
            (separate, separate),
        ),
    }
    for name, bad in mutants.items():
        try:
            check_witness(p, q, r, b, 1, bad)
        except AssertionError:
            continue
        raise ValueError(f"Invalid certificate passed: {name}")
    return sorted(mutants)


def replay(denominator, budgets, expected):
    """Compare the optimizer with a different primal construction on each grid."""
    laws = [
        tuple(F(i, 2) for i in masses)
        for masses in product(range(3), repeat=3)
        if sum(masses) == 2
    ]
    offsets = [F(i, denominator) for i in (-1, 0, 1)]
    counts = Counter()
    digest = hashlib.sha256()
    for p, q, r in product(laws, repeat=3):
        for b, width in product(list(product(offsets, repeat=2)), budgets):
            result = certify(p, q, r, b, width)
            check_witness(p, q, r, b, width, result)
            rho, w, d, margins = result
            if denominator == 4:
                optimum, worst, individual = independent(p, q, r, b, width)
                assert worst == min(
                    cost
                    - width * sum(abs(x - y) for x, y in zip(law, r, strict=True)) / 2
                    for cost, law in zip(b, (p, q), strict=True)
                )
                counts["separate_yes_joint_no"] += int(individual > 0 >= rho)
                counts["nonvertex_witness"] += int(any(0 < t < width for t in d))
            else:
                optimum, point = edge_reference(p, q, r, *b, width)
                assert all(0 <= x <= width for x in point)
                assert rho == certify(q, p, r, b[::-1], width)[0]
                counts["interior_edge_selected"] += int(
                    any(0 < x < width for x in point)
                )
                counts["interior_minimizer_selected"] += int(0 < w < 1)
            assert rho == optimum
            counts["cases"] += 1
            counts["positive" if rho > 0 else "zero" if rho == 0 else "negative"] += 1
            row = tuple(str(x) for x in (*p, *q, *r, *b, width, rho, w, *d, *margins))
            digest.update(("|".join(row) + "\n").encode())
    if dict(counts) != expected:
        raise ValueError(f"Unexpected replay counts: {counts}")
    return {"counts": dict(counts), "digest": digest.hexdigest()}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so every witness check is active")
    return {
        "mutations_rejected": negative_controls(),
        "physical": physical(),
        "segments": replay(
            4,
            (F(0), F(1, 2), F(1)),
            {
                "cases": 5832,
                "positive": 2718,
                "zero": 1566,
                "negative": 1548,
                "separate_yes_joint_no": 54,
                "nonvertex_witness": 276,
            },
        ),
        "edges": replay(
            3,
            (F(0), F(1)),
            {
                "cases": 3888,
                "positive": 1704,
                "zero": 864,
                "negative": 1320,
                "interior_edge_selected": 600,
                "interior_minimizer_selected": 192,
            },
        ),
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
