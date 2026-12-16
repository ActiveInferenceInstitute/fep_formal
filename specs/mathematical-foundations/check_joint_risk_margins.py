"""Check signed two-action risk and garbling by exact rule enumeration.

Every probability has denominator four. Costs below are integer numerators
with denominator 16 before the garbling and 64 after it.
"""

from itertools import product

STATES = REPORTS = range(3)
ACTIONS = OUTPUTS = range(2)
PRIORS = ((1, 1, 2), (0, 3, 1), (4, 0, 0))
CHANNELS = (
    ((4, 0, 0), (0, 4, 0), (0, 0, 4)),
    ((3, 1, 0), (0, 2, 2), (1, 0, 3)),
    ((1, 3, 0), (2, 2, 0), (4, 0, 0)),
)
GARBLINGS = (
    ((4, 0), (0, 4), (0, 4)),
    ((4, 0), (4, 0), (4, 0)),
    ((3, 1), (1, 3), (2, 2)),
    ((4, 0), (2, 2), (0, 4)),
)


def opposed(values: list[int]) -> int:
    return min(sum(max(v, 0) for v in values), sum(max(-v, 0) for v in values))


def check(
    loss: tuple[int, ...], p: tuple[int, ...], k: tuple[tuple[int, ...], ...]
) -> None:
    blind = min(sum(p[x] * 4 * loss[2 * x + u] for x in STATES) for u in ACTIONS)
    best = min(
        sum(p[x] * k[x][y] * loss[2 * x + rule[y]] for x in STATES for y in REPORTS)
        for rule in product(ACTIONS, repeat=3)
    )
    gap = [
        sum(p[x] * k[x][y] * (loss[2 * x + 1] - loss[2 * x]) for x in STATES)
        for y in REPORTS
    ]
    if blind - best != opposed(gap) or (blind == best) != (min(gap) * max(gap) >= 0):
        raise ArithmeticError(loss, p, k, gap)
    if 2 * (blind - best) != sum(map(abs, gap)) - abs(sum(gap)):
        raise ArithmeticError("triangle", loss, p, k, gap)

    for g in GARBLINGS:
        merged = min(
            sum(
                p[x] * k[x][y] * g[y][z] * loss[2 * x + rule[z]]
                for x in STATES
                for y in REPORTS
                for z in OUTPUTS
            )
            for rule in product(ACTIONS, repeat=2)
        )
        routed = [[g[y][z] * gap[y] for y in REPORTS] for z in OUTPUTS]
        if merged - 4 * best != sum(map(opposed, routed)):
            raise ArithmeticError("loss", loss, p, k, g)
        if (merged == 4 * best) != all(min(col) * max(col) >= 0 for col in routed):
            raise ArithmeticError("preservation", loss, p, k, g)


if __name__ == "__main__":
    for rows in (PRIORS, *CHANNELS, *GARBLINGS):
        if any(sum(row) != 4 or min(row) < 0 for row in rows):
            raise ValueError(rows)
    count = 0
    for table, prior, channel in product(
        product((-1, 0, 2), repeat=6), PRIORS, CHANNELS
    ):
        check(table, prior, channel)
        count += 1
    print(f"Checked {count} experiments and {count * len(GARBLINGS)} garblings.")
