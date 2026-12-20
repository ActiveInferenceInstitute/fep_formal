"""Exact checks for adaptive recovery on finite binary trees.

Enumerate the actual joint laws on (terminal state, simulated reports)
and (terminal state, fine reports). Total variation is the largest change
of any terminal loss between zero and one. The nominal filter used by the
decoder is derived independently from the fine joint law.
"""

from fractions import Fraction as Q
from itertools import product
from typing import NamedTuple

BITS = (0, 1)
FAIR = (Q(1, 2), Q(1, 2))
IDENTITY = ((1, 0), (0, 1))
ERASE = ((1, 0), (1, 0))
FLIP = ((0, 1), (1, 0))
RESET = (FAIR,) * 2
BLUR = ((Q(3, 4), Q(1, 4)), (Q(1, 2), Q(1, 2)))


class Result(NamedTuple):
    tv: Q
    budget: Q
    fine: dict[tuple[int, ...], tuple[Q, Q]]
    simulation: dict[tuple[int, ...], tuple[Q, Q]]
    expected_null_visits: Q


def evolve(mass, kernel):
    return [sum(mass[x] * kernel[x][y] for x in BITS) for y in BITS]


def check(tree, prior, dynamics, sensors, reports):
    fine = {(): prior}
    simulation = {(): prior}
    budget = Q(0)
    null_visits = Q(0)
    # Tree actions are indexed in breadth-first order, starting at zero.
    for depth in range(len(tree).bit_length()):
        actual, simulated = {}, {}
        for i, h in enumerate(product(BITS, repeat=depth)):
            a = tree[2**depth - 1 + i]
            q = evolve(fine[h], dynamics[a])
            r = evolve(simulation[h], dynamics[a])
            k, g = sensors[a], reports[a]
            joint = [tuple(q[x] * k[x][y] for x in BITS) for y in BITS]
            m = [sum(row) for row in joint]
            merged = [evolve(row, g) for row in k]
            n = evolve(m, g)
            # m includes the probability of the fine history. Normalize it
            # for the fallback, even if only the simulator sees this output.
            mass = sum(m)
            if not mass:
                if sum(r):
                    raise ArithmeticError("impossible fine history", h)
                for y in BITS:
                    actual[h + (y,)] = simulated[h + (y,)] = (Q(0), Q(0))
                continue
            reverse = [
                [Q(m[y] * g[y][z], n[z]) if n[z] else Q(m[y], mass) for y in BITS]
                for z in BITS
            ]
            null_visits += sum(
                r[x] * merged[x][z] for x, z in product(BITS, repeat=2) if not n[z]
            )
            for x, y, z in product(BITS, repeat=3):
                if n[z]:
                    t = Q(q[x] * merged[x][z], n[z])
                    budget += g[y][z] * abs(joint[y][x] - m[y] * t) / 2
            for y in BITS:
                child = h + (y,)
                actual[child] = joint[y]
                simulated[child] = tuple(
                    r[x] * sum(merged[x][z] * reverse[z][y] for z in BITS) for x in BITS
                )
                if not m[y] and sum(simulated[child]):
                    raise ArithmeticError("simulation left fine support", child)
        fine, simulation = actual, simulated
    for law in fine, simulation:
        if sum(map(sum, law.values())) != 1:
            raise ArithmeticError("normalization", law)
    tv = sum(abs(fine[h][x] - simulation[h][x]) for h in fine for x in BITS) / 2
    if not 0 <= tv <= budget:
        raise ArithmeticError(tree, prior, dynamics, sensors, reports, tv, budget)
    return Result(tv, budget, fine, simulation, null_visits)


def check_examples():
    sharp = check(
        (0, 1, 2),
        FAIR,
        (IDENTITY, IDENTITY, FLIP),
        (IDENTITY, ERASE, ERASE),
        (ERASE, IDENTITY, IDENTITY),
    )
    if not (
        sharp.tv == sharp.budget == Q(1, 2)
        and sum(row[1] for row in sharp.fine.values()) == 0
        and sum(row[1] for row in sharp.simulation.values()) == Q(1, 2)
    ):
        raise ArithmeticError("feedback equality", sharp)

    reset = check(
        (0, 1, 1), FAIR, (IDENTITY, RESET), (IDENTITY, BLUR), (ERASE, IDENTITY)
    )
    if reset.tv != 0 or reset.budget != Q(1, 2):
        raise ArithmeticError("reset", reset)

    # The second coarse report is impossible under the nominal model
    # whenever the real bit differs from the reconstructed first bit.
    null = check(
        (0, 1, 1), FAIR, (IDENTITY, IDENTITY), (IDENTITY, IDENTITY), (ERASE, IDENTITY)
    )
    if not (
        null.expected_null_visits == null.tv == null.budget == Q(1, 2)
        and all(null.simulation[y, y] == (Q(1, 4), Q(1, 4)) for y in BITS)
    ):
        raise ArithmeticError("nominally impossible output", null)


if __name__ == "__main__":
    check_examples()
    examples = [
        check(tree, prior, dynamics, sensors, reports)
        for depth in range(4)
        for tree, prior, dynamics, sensors, reports in product(
            product(BITS, repeat=2**depth - 1),
            ((Q(1), Q(0)), FAIR),
            ((IDENTITY, FLIP), (IDENTITY, RESET)),
            ((IDENTITY, BLUR),),
            ((IDENTITY, FLIP), (ERASE, BLUR), (BLUR, IDENTITY)),
        )
    ]
    zero = sum(e.budget == 0 for e in examples)
    tight = sum(0 < e.tv == e.budget for e in examples)
    strict = sum(0 < e.tv < e.budget for e in examples)
    erased = sum(0 == e.tv < e.budget for e in examples)
    if (len(examples), zero, tight, strict, erased) != (1668, 913, 315, 424, 16):
        raise ArithmeticError(
            "unexpected grid", len(examples), zero, tight, strict, erased
        )
    print(
        f"{len(examples)} experiments, {zero} zero budgets, {tight} positive equalities, "
        f"{strict} strict bounds with positive variation, "
        f"{erased} positive budgets with zero variation. "
        "Three additional checks passed for feedback equality, reset and a null output."
    )
