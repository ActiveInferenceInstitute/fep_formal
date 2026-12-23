"""Exact integer replay of asymmetric report-marginal contamination.

Two reports, binary states and actions, all 35 nominal count tables of total
four, four deterministic baselines, two equal and two unequal cost pairs,
five quarter-step budgets, 25 quarter-step challengers and 25 quarter-step
within-report contaminant laws. Direct contaminated risks are computed from
the table and compared with the exact weighted-sum formula, the sharp
baseline-label attack, protection thresholds, the clipped maximin, and the
deterministic switching rule. Equal-cost scaling and boundary cases are
counted separately. No floating point arithmetic is used.
"""

from itertools import product

D = 4
REPORTS = 2
CELLS = tuple((x, y) for x in (0, 1) for y in range(REPORTS))
COSTS = ((1, 1), (2, 2), (1, 2), (2, 1))


def index(x: int, y: int) -> int:
    return x * REPORTS + y


def loss(c01: int, c10: int, x: int, a: int) -> int:
    if x == a:
        return 0
    return c01 if x == 0 else c10


def acost(c01: int, c10: int, baseline: tuple[int, ...], y: int) -> int:
    return c10 if baseline[y] == 1 else c01


def delta(c01: int, c10: int, x: int, b: int) -> int:
    return loss(c01, c10, x, b) - loss(c01, c10, x, 1 - b)


def margins(m: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(m[index(0, y)] + m[index(1, y)] for y in range(REPORTS))


def rho_mass(v: int, x: int) -> int:
    return v if x == 1 else D - v


def nu_scaled(
    m: tuple[int, ...], marg: tuple[int, ...], rho: tuple[int, ...], k: int
) -> tuple[int, ...]:
    """Marginal contaminant table times D**3."""
    return tuple(
        (D - k) * m[index(x, y)] * D + k * marg[y] * rho_mass(rho[y], x)
        for x, y in CELLS
    )


def direct_saving_num(
    table: tuple[int, ...],
    baseline: tuple[int, ...],
    rates: tuple[int, ...],
    c01: int,
    c10: int,
) -> int:
    """Saving times D**4 from a table scaled by D**3 and rates scaled by D."""
    base_risk = 0
    challenger_risk = 0
    for p, (x, y) in enumerate(CELLS):
        weight = table[p]
        b = baseline[y]
        flip = 1 - b
        base_loss = loss(c01, c10, x, b)
        base_risk += weight * base_loss
        challenger_risk += weight * (
            (D - rates[y]) * base_loss + rates[y] * loss(c01, c10, x, flip)
        )
    return D * base_risk - challenger_risk


def nominal_saving_num(
    m: tuple[int, ...],
    baseline: tuple[int, ...],
    rates: tuple[int, ...],
    c01: int,
    c10: int,
) -> int:
    """Nominal asymmetric saving times D**4."""
    total = 0
    for p, (x, y) in enumerate(CELLS):
        total += m[p] * rates[y] * delta(c01, c10, x, baseline[y])
    return D * D * total


def conditional_contrast_num(
    rho: tuple[int, ...],
    baseline: tuple[int, ...],
    y: int,
    c01: int,
    c10: int,
) -> int:
    """Within-report contrast at report y times D."""
    return sum(rho_mass(rho[y], x) * delta(c01, c10, x, baseline[y]) for x in range(2))


def edge_num(
    m: tuple[int, ...], baseline: tuple[int, ...], c01: int, c10: int, y: int
) -> int:
    """Asymmetric nominal edge times D."""
    return sum(m[index(x, y)] * delta(c01, c10, x, baseline[y]) for x in range(2))


def symmetric_edge_num(m: tuple[int, ...], baseline: tuple[int, ...], y: int) -> int:
    """Symmetric nominal edge times D."""
    return m[index(1 - baseline[y], y)] - m[index(baseline[y], y)]


def main() -> None:
    if not __debug__:
        raise RuntimeError("Assertions required")
    m_tables = tuple(t for t in product(range(D + 1), repeat=4) if sum(t) == D)
    baselines = tuple(product((0, 1), repeat=REPORTS))
    rates_list = tuple(product(range(D + 1), repeat=REPORTS))
    rhos = tuple(product(range(D + 1), repeat=REPORTS))
    assert len(m_tables) == 35
    assert len(baselines) == 4
    assert len(rates_list) == 25
    assert len(rhos) == 25
    counts = {
        key: 0
        for key in (
            "formula",
            "attack",
            "lower",
            "thresholds",
            "maximin",
            "switch",
            "baseline_zero",
            "t_zero",
            "t_one",
            "equal_cost",
            "zero_margin",
            "zero_edge",
            "negative_edge",
            "tie_balance",
            "positive_balance",
        )
    }
    for m in m_tables:
        marg = margins(m)
        for baseline in baselines:
            point = tuple(D * baseline[y] for y in range(REPORTS))
            point_index = rhos.index(point)
            for c01, c10 in COSTS:
                for k in range(D + 1):
                    nu_tables = [nu_scaled(m, marg, rho, k) for rho in rhos]
                    worst_by_rates: dict[tuple[int, ...], int] = {}
                    for rates in rates_list:
                        nominal = nominal_saving_num(m, baseline, rates, c01, c10)
                        savings = [
                            direct_saving_num(table, baseline, rates, c01, c10)
                            for table in nu_tables
                        ]
                        worst = min(savings)
                        worst_by_rates[rates] = worst
                        charge = sum(
                            marg[y] * rates[y] * acost(c01, c10, baseline, y)
                            for y in range(REPORTS)
                        )
                        for rho, observed in zip(rhos, savings, strict=True):
                            weighted = sum(
                                marg[y]
                                * rates[y]
                                * conditional_contrast_num(rho, baseline, y, c01, c10)
                                for y in range(REPORTS)
                            )
                            assert D * observed == (D - k) * nominal + k * D * weighted
                            counts["formula"] += 1
                        point_saving = savings[point_index]
                        assert worst == point_saving
                        assert (
                            D * point_saving == (D - k) * nominal - k * D * D * charge
                        )
                        counts["attack"] += 1
                        assert all(value >= point_saving for value in savings)
                        counts["lower"] += len(savings)
                        for offset, expected in ((0, True), (1, False)):
                            threshold = worst + offset
                            direct = all(value >= threshold for value in savings)
                            formula = threshold <= point_saving
                            assert direct is formula is expected
                            counts["thresholds"] += 1

                    balances: list[int] = []
                    edges: list[int] = []
                    for y in range(REPORTS):
                        edge = edge_num(m, baseline, c01, c10, y)
                        edges.append(edge)
                        charges = acost(c01, c10, baseline, y)
                        balances.append((D - k) * edge - k * marg[y] * charges)
                    predicted = D * D * sum(max(balance, 0) for balance in balances)
                    assert max(worst_by_rates.values()) == predicted
                    counts["maximin"] += 1
                    switch_rates = tuple(
                        D if balance > 0 else 0 for balance in balances
                    )
                    assert worst_by_rates[switch_rates] == predicted
                    counts["switch"] += 1
                    assert worst_by_rates[(0, 0)] == 0
                    counts["baseline_zero"] += 1
                    if k == 0:
                        nominal_upside = D * D * D * sum(max(edge, 0) for edge in edges)
                        assert predicted == nominal_upside
                        counts["t_zero"] += 1
                    if k == D:
                        assert predicted == 0
                        assert switch_rates == (0, 0)
                        assert all(value <= 0 for value in worst_by_rates.values())
                        counts["t_one"] += 1
                    if c01 == c10:
                        symmetric_balances = [
                            (D - k) * symmetric_edge_num(m, baseline, y) - k * marg[y]
                            for y in range(REPORTS)
                        ]
                        symmetric = (
                            D
                            * D
                            * sum(max(balance, 0) for balance in symmetric_balances)
                        )
                        assert predicted == c01 * symmetric
                        counts["equal_cost"] += 1
                    for y in range(REPORTS):
                        if marg[y] == 0:
                            assert balances[y] == (D - k) * edges[y]
                            counts["zero_margin"] += 1
                        if edges[y] == 0:
                            counts["zero_edge"] += 1
                            assert balances[y] <= 0
                            assert switch_rates[y] == 0
                        if edges[y] < 0:
                            counts["negative_edge"] += 1
                            assert balances[y] <= 0
                            assert switch_rates[y] == 0
                        if balances[y] == 0:
                            counts["tie_balance"] += 1
                            assert switch_rates[y] == 0
                        if balances[y] > 0:
                            counts["positive_balance"] += 1
                            assert switch_rates[y] == D
    expected_formula = 35 * 4 * len(COSTS) * 5 * 25 * 25
    expected_games = 35 * 4 * len(COSTS) * 5
    assert counts["formula"] == expected_formula
    assert counts["lower"] == expected_formula
    assert counts["attack"] == expected_games * 25
    assert counts["thresholds"] == expected_games * 25 * 2
    assert counts["maximin"] == expected_games
    assert counts["switch"] == expected_games
    assert counts["baseline_zero"] == expected_games
    assert counts["t_zero"] == expected_games // 5
    assert counts["t_one"] == expected_games // 5
    assert counts["equal_cost"] == 35 * 4 * 2 * 5
    assert counts["zero_margin"] == 800
    assert counts["zero_edge"] == 1280
    assert counts["negative_edge"] == 2160
    assert counts["tie_balance"] == 1104
    assert counts["positive_balance"] == 912
    print(
        "Games:",
        counts["maximin"],
        "formula cases:",
        counts["formula"],
        "direct comparisons:",
        counts["lower"],
    )
    print(
        "Attack, thresholds, switch, baseline zero:",
        counts["attack"],
        counts["thresholds"],
        counts["switch"],
        counts["baseline_zero"],
    )
    print(
        "Boundaries t=0/1, equal costs, zero margin/edge, negative edge, ties, positives:",
        counts["t_zero"],
        counts["t_one"],
        counts["equal_cost"],
        counts["zero_margin"],
        counts["zero_edge"],
        counts["negative_edge"],
        counts["tie_balance"],
        counts["positive_balance"],
    )


if __name__ == "__main__":
    main()
