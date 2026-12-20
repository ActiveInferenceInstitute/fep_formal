"""Exact contamination and randomized-transfer checks for two states and two reports."""

from itertools import product

Vector = tuple[int, ...]
Policy = tuple[Vector, ...]
Cells = tuple[tuple[int, int], ...]
CELLS: Cells = tuple(product(range(2), repeat=2))


def dot(x: Vector, y: Vector) -> int:
    return sum(a * b for a, b in zip(x, y, strict=True))


def halves(size: int) -> list[Vector]:
    """Return all distributions on a grid with denominator two, as numerators."""
    return [p for p in product(range(3), repeat=size) if sum(p) == 2]


def transfer(
    source: Vector, loss: Policy, policies: list[Policy], costs: list[Vector]
) -> int:
    # Exchange the two states at the second report, leaving the first unchanged.
    target = (source[0], source[3], source[2], source[1])
    delta = tuple(t - s for s, t in zip(source, target, strict=True))
    scales = [max(row) - min(row) for row in loss]
    tight = 0
    values = [dot(delta, c) for c in costs]
    for (p, u), (q, v) in product(zip(policies, values, strict=True), repeat=2):
        # TV has denominator two because both action laws use half units.
        distance = [
            sum(abs(a - b) for a, b in zip(r, s, strict=True)) // 2
            for r, s in zip(p, q, strict=True)
        ]
        budget = sum(
            abs(d) * scales[x] * distance[y]
            for d, (x, y) in zip(delta, CELLS, strict=True)
        )
        assert abs(u - v) <= budget
        tight += 0 < budget == abs(u - v)
    return tight


def contamination(source: Vector, loss: Policy, costs: list[Vector]) -> tuple[int, int]:
    """Compare all local scores against direct target evaluation at every rival and contaminant."""
    n = sum(source)
    actions = range(len(loss[0]))
    rows = [
        [sum(source[2 * x + y] * loss[x][a] for x in range(2)) for a in actions]
        for y in range(2)
    ]
    best = list(map(min, rows))
    rivals = [
        tuple(loss[x][rule[y]] for x, y in CELLS) for rule in product(actions, repeat=2)
    ]
    tests = penalized = 0
    for j in range(5):
        # Mixed joint masses have denominator 8n, and policy costs denominator two.
        laws = [
            tuple(2 * (4 - j) * s + j * n * c for s, c in zip(source, xi, strict=True))
            for xi in halves(4)
        ]
        assert all(sum(law) == 8 * n for law in laws)
        table = [[2 * dot(law, b) for b in rivals] for law in laws]
        for cost in costs:
            direct = max(
                dot(law, cost) - min(payments)
                for law, payments in zip(laws, table, strict=True)
            )
            excess = dot(source, cost) - 2 * sum(best)
            # Score numerators use denominator 8n. The direct calculation uses 16n.
            base = (4 - j) * excess
            alternatives = [
                (
                    base + j * n * (cost[i] - 2 * loss[x][a]),
                    2 * (4 - j) * (rows[y][a] - best[y]),
                )
                for i, (x, y) in enumerate(CELLS)
                for a in actions
            ]
            predicted = max(raw - penalty for raw, penalty in alternatives)
            assert 0 <= direct == 2 * predicted, (
                source,
                loss,
                cost,
                j,
                direct,
                predicted,
            )
            penalized += max(raw for raw, _ in alternatives) > predicted
            tests += len(laws) * len(rivals)
    return tests, penalized


def main() -> None:
    if not __debug__:
        raise RuntimeError("Assertions required")
    for loss in (((0, 1), (1, 0)), ((3, 6, 4), (-4, -9, -7))):
        policies = list(product(halves(len(loss[0])), repeat=2))
        costs = [
            tuple(dot(policy[y], loss[x]) for x, y in CELLS) for policy in policies
        ]
        tests = penalized = pairs = sharp = 0
        for source in product(range(3), repeat=4):
            if not sum(source):
                continue
            count, strict = contamination(source, loss, costs)
            tests += count
            penalized += strict
            sharp += transfer(source, loss, policies, costs)
            pairs += len(policies) ** 2
        expected = (
            (144000, 432, 6480, 2916)
            if len(loss[0]) == 2
            else (1296000, 3186, 103680, 15552)
        )
        assert (tests, penalized, pairs, sharp) == expected
        print(
            f"{len(loss[0])} actions: {tests} rivals, {penalized} strict penalties, {pairs} transfers, {sharp} sharp nonzero."
        )


if __name__ == "__main__":
    main()
