"""Exact checks for adaptive recovery on finite binary trees.

Enumerate the actual joint laws on (terminal state, simulated reports)
and (terminal state, fine reports). Total variation is the largest change
of any terminal loss between zero and one. The nominal filter used by the
decoder is derived independently from the fine joint law.
"""

from fractions import Fraction as Q
from itertools import product

BITS = (0, 1)
IDENTITY = ((1, 0), (0, 1))
ERASE = ((1, 0), (1, 0))
FLIP = ((0, 1), (1, 0))
RESET = ((Q(1, 2), Q(1, 2)),) * 2
BLUR = ((Q(3, 4), Q(1, 4)), (Q(1, 2), Q(1, 2)))


def evolve(mass, kernel):
    return [sum(mass[x] * kernel[x][y] for x in BITS) for y in BITS]


def check(tree, prior, dynamics, sensors, reports):
    fine = {(): prior}
    simulation = {(): prior}
    budget = Q(0)
    reached = 0
    # Tree actions are indexed in breadth-first order, starting at zero.
    for depth in range(len(tree).bit_length()):
        actual, simulated = {}, {}
        for i, h in enumerate(product(BITS, repeat=depth)):
            a = tree[2**depth - 1 + i]
            q = evolve(fine[h], dynamics[a])
            r = evolve(simulation[h], dynamics[a])
            k, g = sensors[a], reports[a]
            joint = [[q[x] * k[x][y] for x in BITS] for y in BITS]
            m = [sum(row) for row in joint]
            merged = [evolve(row, g) for row in k]
            n = evolve(m, g)
            reached += sum(q) > 0
            reverse = [
                [Q(m[y] * g[y][z], n[z]) if n[z] else Q(int(y == 0)) for y in BITS]
                for z in BITS
            ]
            for x, y, z in product(BITS, repeat=3):
                if n[z]:
                    t = Q(q[x] * merged[x][z], n[z])
                    budget += g[y][z] * abs(joint[y][x] - m[y] * t) / 2
            for y in BITS:
                actual[h + (y,)] = joint[y]
                simulated[h + (y,)] = [
                    r[x] * sum(merged[x][z] * reverse[z][y] for z in BITS) for x in BITS
                ]
        fine, simulation = actual, simulated
    for law in fine, simulation:
        if sum(map(sum, law.values())) != 1:
            raise ArithmeticError("normalization", law)
    tv = sum(abs(fine[h][x] - simulation[h][x]) for h in fine for x in BITS) / 2
    if not 0 <= tv <= budget:
        raise ArithmeticError(tree, prior, dynamics, sensors, reports, tv, budget)
    return tv, budget, reached


if __name__ == "__main__":
    examples = [
        check(tree, prior, dynamics, sensors, reports)
        for depth in range(4)
        for tree, prior, dynamics, sensors, reports in product(
            product(BITS, repeat=2**depth - 1),
            ((Q(1), Q(0)), (Q(1, 2), Q(1, 2))),
            ((IDENTITY, FLIP), (IDENTITY, RESET)),
            ((IDENTITY, BLUR),),
            ((IDENTITY, FLIP), (ERASE, BLUR), (BLUR, IDENTITY)),
        )
    ]
    zero = sum(cost == 0 for _, cost, _ in examples)
    tight = sum(0 < tv == cost for tv, cost, _ in examples)
    strict = sum(0 < tv < cost for tv, cost, _ in examples)
    if not min(zero, tight, strict):
        raise ArithmeticError("missing boundary example")
    print(
        f"{len(examples)} experiments, {zero} zero budgets, {tight} positive equalities, "
        f"{strict} strict bounds with positive variation."
    )
