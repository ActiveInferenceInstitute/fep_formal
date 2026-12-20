"""Small exact binary decision menus for rational posterior vectors."""

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

# File-relative loading keeps the legacy script usable under python -I and
# run_path without changing the caller's module search path.
_data = run_path(str(Path(__file__).with_name("decision_data.py")))
Problem = _data["Problem"]
load = _data["load"]
points = _data["points"]
rational = _data["rational"]
distribution = _data["distribution"]
unique_fields = _data["unique_fields"]


def solve_square(matrix, rhs):
    """Gauss-Jordan elimination over the rationals. Skip singular bases."""
    rows = [[*map(Q, row), Q(b)] for row, b in zip(matrix, rhs, strict=True)]
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [x / scale for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [x - row[j] * y for x, y in zip(row, rows[j], strict=True)]
    return [row[-1] for row in rows]


def signs(size):
    # Swapping the two actions negates all comparisons.
    for tail in product((1, -1), repeat=size - 1):
        yield (1, *tail)


def word(s):
    return "".join("+" if bit > 0 else "-" for bit in s)


def all_cuts(rows):
    """Find matching primal and dual witnesses for each nonconstant sign word."""
    m, d = len(rows), len(rows[0])
    if m == 1:
        return {}
    missing = {s for s in signs(m) if -1 in s}
    found = {}
    states = range(d)
    for k in range(1, min(m, d + 1) + 1):
        for active in combinations(range(m), k):
            for free in combinations(states, k - 1):
                fixed = [j for j in states if j not in free]
                for pattern in signs(k):
                    # A basis uses k tight report constraints and d+1-k tight
                    # box constraints. Check the dual first to prune bases.
                    signed = [
                        [s * q for q in rows[i]]
                        for i, s in zip(active, pattern, strict=True)
                    ]
                    system = [[p[j] for p in signed] for j in free] + [[1] * k]
                    weights = solve_square(system, [0] * (k - 1) + [1])
                    if weights is None or min(weights) < 0:
                        continue
                    dual = [Q(0)] * m
                    for i, w in zip(active, weights, strict=True):
                        dual[i] = w
                    v = [
                        sum(w * p[j] for w, p in zip(weights, signed, strict=True))
                        for j in states
                    ]
                    bound = sum(map(abs, v))
                    if not bound:
                        # The signed average vanishes. Every compatible word
                        # is infeasible, including either global orientation.
                        support = [
                            (i, bit)
                            for i, bit in zip(active, pattern, strict=True)
                            if dual[i]
                        ]
                        for s in tuple(missing):
                            if len({s[i] * bit for i, bit in support}) == 1:
                                found[word(s)] = {
                                    "dual": list(map(str, dual)),
                                    "margin": "0",
                                }
                                missing.remove(s)
                    else:
                        choices = [
                            (1, -1) if not v[j] else (1,) if v[j] > 0 else (-1,)
                            for j in fixed
                        ]
                        for corner in product(*choices):
                            a = [Q(0)] * d
                            for j, bit in zip(fixed, corner, strict=True):
                                a[j] = Q(bit)
                            # Solve sign_i * (p_i dot a) = margin on active rows.
                            matrix = [[p[j] for j in free] + [-1] for p in signed]
                            rhs = [-sum(p[j] * a[j] for j in fixed) for p in signed]
                            solution = solve_square(matrix, rhs)
                            if solution is None or solution[-1] != bound:
                                continue
                            for j, value in zip(free, solution[:-1], strict=True):
                                a[j] = value
                            if max(map(abs, a)) > 1:
                                continue
                            gaps = [sum(p[j] * a[j] for j in states) for p in rows]
                            if min(map(abs, gaps)) < bound:
                                continue
                            orient = 1 if gaps[0] > 0 else -1
                            s = tuple(orient if gap > 0 else -orient for gap in gaps)
                            if s in missing:
                                found[word(s)] = {
                                    "dual": list(map(str, dual)),
                                    "margin": str(bound),
                                    "difference": [str(orient * x) for x in a],
                                }
                                missing.remove(s)
                    if not missing:
                        return found
    if missing:
        raise ArithmeticError(f"uncertified sign patterns: {missing}")
    return found


def menu_layers(m, cuts):
    """Yield each improvement in the best margin with *at most* k tests.

    Each transition splits a previously indistinguishable pair. Such a split
    increases the number of row classes, so m-1 layers always suffice.
    """
    if m == 1:
        yield 0, [], None
        return
    pairs = list(combinations(range(m), 2))
    target = (1 << len(pairs)) - 1
    options = [
        (
            s,
            Q(cut["margin"]),
            sum(1 << j for j, (a, b) in enumerate(pairs) if s[a] != s[b]),
        )
        for s, cut in sorted(cuts.items())
        if "difference" in cut
    ]
    layer = {0: (Q(1), [])}
    best = Q(0)
    for budget in range(1, m):
        future = {}
        for covered, (score, chosen) in layer.items():
            for name, margin, mask in options:
                key, quality = covered | mask, min(score, margin)
                if key != covered and (key not in future or quality > future[key][0]):
                    future[key] = (quality, chosen + [name])
        if target in future and future[target][0] > best:
            best, chosen = future[target]
            yield budget, chosen, str(best)
        layer = future
    if not best:
        raise ArithmeticError("no cover of the distinct posterior pairs")


def best_menu(m, cuts):
    """Stop at the first feasible layer for the original minimum-count API."""
    _, chosen, score = next(menu_layers(m, cuts))
    return chosen, score


def solve(problem):
    rows = points(problem)
    cuts = all_cuts(rows)
    menu, score = best_menu(len(rows), cuts)
    return {
        "points": [list(map(str, row)) for row in rows],
        "cuts": cuts,
        "menu": menu,
        "margin": score,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", help="JSON file containing posterior rows")
    args = parser.parse_args()
    print(json.dumps(solve(load(args.problem)), indent=2, sort_keys=True))
