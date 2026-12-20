"""Direct integer replay of composed TV neighborhoods and joint replacement.

Nominal and perturbed tables use respectively five and ten observations.
Each legal perturbation is evaluated against both baseline cells, all nine
challengers, all four contaminant atoms and five quarter-step budgets. Prefix
minima implement the two independent 'up to' constraints.
"""

import json
from collections import Counter
from itertools import product

N = 5
V = 2 * N
K = 4
CELLS = tuple(product(range(2), repeat=2))


def tables(size):
    return [p for p in product(range(size + 1), repeat=4) if sum(p) == size]


def cost(rule):
    # Rule entries are probabilities of predicting one, in units of one half.
    return tuple(rule[y] if x == 0 else 2 - rule[y] for y, x in CELLS)


def disagreement(r1, r2):
    return sum(abs(i - j) for i, j in zip(r1, r2, strict=True)) // 2


def membership():
    """Enumerate every integer retained subtable of a target.

    Both endpoint tables have total four, then scale by K. At replacement j/K
    we need (K-j)*4 retained units. Search over every allocation dominated
    by the target. No optimizer or deficit formula is used in this search.
    """
    totals = Counter()
    endpoints = tables(4)
    for target in endpoints:
        candidates = [[] for _ in range(4 * K + 1)]
        for retained in product(*(range(K * a + 1) for a in target)):
            candidates[sum(retained)].append(retained)
        for source in endpoints:
            for j in range(K + 1):
                nominal = tuple((K - j) * a for a in source)
                rows = candidates[4 * (K - j)]
                needed = min(disagreement(nominal, r) for r in rows)
                deficit = sum(
                    max(a - K * b, 0) for a, b in zip(nominal, target, strict=True)
                )
                assert needed == deficit
                totals["projections"] += 1
                totals["subtables"] += len(rows)
                for r in range(5):
                    exact = needed <= r * (K - j)
                    outer = K * disagreement(source, target) <= 4 * j + r * (K - j)
                    assert not exact or outer
                    totals["tests"] += 1
                    totals["false_positives_outer"] += outer and not exact
    assert totals["projections"] == len(endpoints) ** 2 * (K + 1)
    assert totals["false_positives_outer"] > 0
    return totals


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    emp = [tuple(2 * x for x in r) for r in tables(N)]
    changed = tables(V)
    assert len(emp) == 56 and len(changed) == 286
    # Each row has V*K mass units. The final risk denominator is 2*V*K.
    targets = [
        [
            [
                tuple((K - j) * a + j * V * int(c == i) for c, a in enumerate(row))
                for i in range(4)
            ]
            for j in range(K + 1)
        ]
        for row in changed
    ]
    rules = tuple(product(range(3), repeat=2))
    costs = {
        r: [
            [
                [sum(a * b for a, b in zip(cost(r), m, strict=True)) for m in group]
                for group in seq
            ]
            for seq in targets
        ]
        for r in rules
    }
    totals = Counter()
    for source in emp:
        by_radius = [[] for _ in range(V + 1)]
        for pos, v in enumerate(changed):
            by_radius[disagreement(source, v)].append(pos)
        for b in product((0, 2), repeat=2):
            gain = [
                source[2 * y + 1 - old // 2] - source[2 * y + old // 2]
                for y, old in enumerate(b)
            ]
            action = tuple(2 - a if g > 0 else a for a, g in zip(b, gain, strict=True))
            g = sum(max(0, x) for x in gain)
            worst = [{q: 2 * V * K for q in rules} for _ in range(K + 1)]
            minimum = V
            for r, group in enumerate(by_radius):
                for h in group:
                    v = changed[h]
                    floor = sum(
                        max(v[2 * y + 1 - a // 2] - v[2 * y + a // 2], 0)
                        for y, a in enumerate(b)
                    )
                    minimum = min(minimum, floor)
                    for j in range(K + 1):
                        for q in rules:
                            diff = min(
                                a - z
                                for a, z in zip(
                                    costs[b][h][j], costs[q][h][j], strict=True
                                )
                            )
                            worst[j][q] = min(worst[j][q], diff)
                            totals["direct_comparisons"] += 4
                assert minimum == max(0, g - 2 * r)
                for j, row in enumerate(worst):
                    if j:
                        for q in rules:
                            row[q] = min(row[q], worst[j - 1][q])
                    predicted = 2 * max(0, (K - j) * (g - 2 * r) - j * V)
                    best = max(row.values())
                    assert best == predicted == row[action if predicted else b]
                    assert (best > 0) == (
                        2 * r < g and j * (V + g - 2 * r) < K * (g - 2 * r)
                    )
                    totals["problems"] += 1
                    totals["strict"] += best > 0
                    totals["equal_break"] += (K - j) * (g - 2 * r) == j * V
                    totals["half_charge_overclaims"] += (K - j) * (
                        g - r
                    ) > j * V and best == 0
                    totals["loss_after_positive_nominal"] += row[action] < 0 and g > 0
                    totals["source_only_failures"] += j == 0 and best == 0 and g > 0
    assert (
        totals["direct_comparisons"]
        == len(emp) * len(changed) * 4 * len(rules) * (K + 1) * 4
    )
    assert totals["problems"] == len(emp) * 4 * (V + 1) * (K + 1)
    print(
        json.dumps(
            {
                "source_tables": len(emp),
                "perturbations": len(changed),
                "games": totals,
                "geometry": membership(),
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
