"""Compare direct enumeration of two-stage policies to joint margins.

Each experiment has four equally weighted atoms. Action costs and fees
are in quarter units. Integer scores omit the common denominator 16.
"""

from itertools import combinations_with_replacement, product

BITS = range(2)
ATOMS = tuple(product(BITS, repeat=3))
LOSSES = (((0, 4), (4, 0)), ((-1, 3), (1, -4)), ((0, 0), (2, 3)), ((1, 0), (4, 2)))
# A branch either acts immediately, or acts separately after each paid output.
BRANCHES = [(0, (u, u)) for u in BITS] + [(1, rule) for rule in product(BITS, repeat=2)]


def opposed(g: list[int]) -> int:
    return min(sum(max(0, x) for x in g), sum(max(0, -x) for x in g))


def check(
    data: tuple[tuple[int, int, int], ...],
    loss: tuple[tuple[int, int], ...],
    fee: int,
) -> None:
    # Separate best terminal policies for each of the four purchase schedules.
    best: dict[tuple[int, int], int] = {}
    for policy in product(BRANCHES, repeat=2):
        schedule = (policy[0][0], policy[1][0])
        score = sum(loss[x][policy[y][1][z]] + fee * schedule[y] for x, y, z in data)
        best[schedule] = min(best.get(schedule, score), score)
    net = []
    for y in BITS:
        rows = [(x, z) for x, prefix, z in data if prefix == y]
        gaps = [
            sum(loss[x][1] - loss[x][0] for x, output in rows if output == z)
            for z in BITS
        ]
        net.append(opposed(gaps) - fee * len(rows))
    optimum = min(best.values())
    fixed = min(best[0, 0], best[1, 1])
    if fixed - optimum != opposed(net):
        raise ArithmeticError("fixed gap", data, loss, fee)
    # Independent gate coins may choose never, half the time, or always.
    for a, b in product(range(3), repeat=2):
        weights = ((2 - a, a), (2 - b, b))
        risk = sum(
            weights[0][u] * weights[1][v] * cost for (u, v), cost in best.items()
        )
        regret = sum(
            w[0] * max(0, s) + w[1] * max(0, -s)
            for w, s in zip(weights, net, strict=True)
        )
        if risk - 4 * optimum != 2 * regret:
            raise ArithmeticError("randomized regret", data, loss, fee, a, b)


if __name__ == "__main__":
    count = 0
    for experiment, table, price in product(
        combinations_with_replacement(ATOMS, 4), LOSSES, (0, 1, 2, 4)
    ):
        check(experiment, table, price)
        count += 1
    print(
        f"Checked {count} experiments, {count * 36} policies and {count * 9} randomized gates."
    )
