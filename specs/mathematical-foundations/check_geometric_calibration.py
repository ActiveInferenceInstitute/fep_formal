"""Rational comparison of Bayes risk, mean posterior TV and extremal channels.

Coarse posteriors cut the unit box of signed differences into cells.
On each cell, the fine optimum subtracted from the coarse optimum yields
a convex function. Testing all the vertices is sufficient for a maximum.
The calculation uses actual losses, independently of the cut proof.
"""

from fractions import Fraction as Q
from itertools import combinations, product


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def tv(p, q):
    return sum(abs(a - b) for a, b in zip(p, q, strict=True)) / 2


def transpose(rows):
    return list(zip(*rows, strict=True))


def solve(equations):
    """Intersect independent hyperplanes. Discard a dependent system."""
    rows = [list(row) for row in equations]
    for k, _ in enumerate(rows):
        pivot = next((i for i in range(k, len(rows)) if rows[i][k]), None)
        if pivot is None:
            return None
        rows[k], rows[pivot] = rows[pivot], rows[k]
        rows[k] = [Q(x, rows[k][k]) for x in rows[k]]
        for i, row in enumerate(rows):
            if i != k and row[k]:
                rows[i] = [x - row[k] * y for x, y in zip(row, rows[k], strict=True)]
    return tuple(row[-1] for row in rows)


def vertices(coarse, d):
    # Central symmetry permits fixing the first saturated coordinate to +1.
    # A vertex with no saturated coordinates can only be the origin.
    for k in range(min(d - 1, len(coarse)) + 1):
        for planes in combinations(coarse, k):
            for free in combinations(range(d), k):
                fixed = [i for i in range(d) if i not in free]
                for signs in product((-1, 1), repeat=len(fixed) - 1):
                    a = [Q(0)] * d
                    for i, s in zip(fixed, (1, *signs), strict=True):
                        a[i] = Q(s)
                    solution = solve(
                        [(*(p[i] for i in free), -dot(p, a)) for p in planes]
                    )
                    if solution is None or any(abs(x) > 1 for x in solution):
                        continue
                    for i, value in zip(free, solution, strict=True):
                        a[i] = value
                    yield tuple(a)


def risk(law, a):
    left = tuple(max(0, x) for x in a)
    right = tuple(max(0, -x) for x in a)
    return sum(m * min(dot(b, left), dot(b, right)) for b, m in law)


def evaluate(points, masses, columns, menu, coefficient, exhaustive=True):
    if (
        len(set(points)) != len(points)
        or any(min(p) < 0 or sum(p) != 1 for p in points)
        or min(masses) <= 0
        or sum(masses) != 1
        or any(min(z) < 0 for z in columns)
        or tuple(map(sum, transpose(columns))) != masses
        or any(any(abs(x) > 1 for x in a) for a in menu)
    ):
        raise ValueError("invalid experiment")
    fine = tuple(zip(points, masses, strict=True))
    coarse, charge = [], Q(0)
    for col in columns:
        if n := sum(col):
            mean = tuple(dot(col, coord) / n for coord in transpose(points))
            coarse.append((mean, n))
            charge += sum(m * tv(p, mean) for p, m in zip(points, col, strict=True))

    def change(a):
        return risk(coarse, a) - risk(fine, a)

    measured = max(map(change, menu))
    if not 0 <= charge <= coefficient * measured or (charge == 0) != (measured == 0):
        raise ArithmeticError("upper", points, charge, measured)
    if exhaustive:
        best = max(map(change, vertices([p for p, _ in coarse], len(points[0]))))
        if not measured <= best <= 1:
            raise ArithmeticError("vertex search", best, measured)
        return charge, measured, best
    return charge, measured, None


def pure(n):
    points = tuple(tuple(Q(i == j) for j in range(n)) for i in range(n))
    tests = [
        tuple(1 if i in subset else -1 for i in range(n))
        for subset in combinations(range(n), n // 2)
    ]
    return points, tests, Q(n * (n - 1), n * n // 4)


def square(r):
    points = tuple(
        tuple((1 + r * s) / 4 for s in (i, -i, j, -j))
        for i, j in product((-1, 1), repeat=2)
    )
    return points, [(1, -1, 0, 0), (0, 0, 1, -1)], 4


def adversary(masses, pairs, ratio):
    n = len(masses)
    columns = []
    for i, j in pairs:
        for x, y in ((i, j), (j, i)):
            col = [Q(0)] * n
            col[x], col[y] = Q(1), Q(ratio)
            columns.append(col)
    used = list(map(sum, transpose(columns)))
    scale = min(m / w for m, w in zip(masses, used, strict=True)) / 2
    out = [[w * scale for w in col] for col in columns]
    for i, m in enumerate(masses):
        private = [Q(0)] * n
        private[i] = m - used[i] * scale
        out.append(private)
    return out


def run():
    grid = extremes = vertex_checks = strict = 0
    sets = [(pure(n), False) for n in range(2, 9)]
    sets.extend((square(r), True) for r in (Q(1), Q(3, 5), Q(1, 10**9)))
    for (points, tests, k), is_square in sets:
        n = len(points)
        pairs = [(0, 3), (1, 2)] if is_square else list(combinations(range(n), 2))
        for masses in [
            (Q(1, n),) * n,
            tuple(Q(2 * i, n * (n + 1)) for i in range(1, n + 1)),
        ]:
            if n <= 4:
                for j, knobs in enumerate(product((Q(0), Q(1, 3), Q(1)), repeat=n)):
                    one = [m * x for m, x in zip(masses, knobs, strict=True)]
                    two = [m - x for m, x in zip(masses, one, strict=True)]
                    full = j % 6 == 0
                    _, measured, optimum = evaluate(
                        points, masses, [one, two], tests, k, full
                    )
                    vertex_checks += full
                    strict += full and optimum > measured
                    grid += 1
            for ratio in (1, 3, 1000):
                full = n <= 3 or (is_square and ratio == 3 and masses[0] == Q(1, 4))
                col = adversary(masses, pairs, ratio)
                value, measured, optimum = evaluate(points, masses, col, tests, k, full)
                if (
                    value != k * Q(ratio, 1 + ratio) * measured
                    or full
                    and measured != optimum
                ):
                    raise ArithmeticError(
                        "extremal construction", value, measured, optimum
                    )
                extremes += 1
                vertex_checks += full
    if (grid, extremes, vertex_checks, strict) != (720, 60, 141, 64):
        raise ArithmeticError(
            "unexpected coverage", grid, extremes, vertex_checks, strict
        )
    print(
        f"{grid} channels, {extremes} lower constructions, {vertex_checks} all-test optima"
    )
    print(f"{strict} checked grid cases have a strictly better off-menu test")
    print("Four pure states: K = 3. Noisy square at r = 1, 3/5 and 1/10^9: K = 4.")


if __name__ == "__main__":
    run()
