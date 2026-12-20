"""Small exact binary decision menus for rational posterior vectors."""

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path


def unique_fields(items):
    result = {}
    for name, value in items:
        if name in result:
            raise ValueError(f"duplicate field {name}")
        result[name] = value
    return result


def load(path):
    return json.loads(
        Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique_fields
    )


def rational(value):
    if type(value) not in (int, str):
        raise ValueError(
            "use integers or quoted rationals, never floating-point numbers"
        )
    return Q(value)


def distribution(values, size):
    if not isinstance(values, list) or not size or len(values) != size:
        raise ValueError("missing or inconsistent distribution")
    row = tuple(map(rational, values))
    if min(row) < 0 or sum(row) != 1:
        raise ValueError("probabilities must be nonnegative and sum to one")
    return row


def points(problem):
    """Deduplicate occupied reports in input order. Default to uniform masses."""
    if not isinstance(problem, dict) or set(problem) - {"posteriors", "masses"}:
        raise ValueError("expected posteriors and optional masses")
    raw = problem.get("posteriors")
    if not isinstance(raw, list) or not raw or not isinstance(raw[0], list):
        raise ValueError("need a nonempty matrix of posterior rows")
    rows = [distribution(row, len(raw[0])) for row in raw]
    weights = (
        distribution(problem["masses"], len(rows))
        if "masses" in problem
        else [Q(1, len(rows))] * len(rows)
    )
    return tuple(
        dict.fromkeys(row for row, weight in zip(rows, weights, strict=True) if weight)
    )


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


def best_menu(m, cuts):
    """Dynamic program by number of tests and bit mask of covered pairs."""
    if m == 1:
        return [], None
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
    for _ in range(m - 1):
        future = {}
        for covered, (score, chosen) in layer.items():
            for name, margin, mask in options:
                key, quality = covered | mask, min(score, margin)
                if key != covered and (key not in future or quality > future[key][0]):
                    future[key] = (quality, chosen + [name])
        if target in future:
            score, chosen = future[target]
            return chosen, str(score)
        layer = future
    raise ArithmeticError("no cover of the distinct posterior pairs")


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
