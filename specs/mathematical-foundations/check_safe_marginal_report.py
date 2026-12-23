"""Exhaustive integer replay of fixed-report-marginal contamination.

Two reports, binary states, nominal tables of four observations, quarter-step
contaminants and budgets. All risks use a common integer denominator and are
computed directly from the contaminated table before checking the formulas.
"""

from itertools import product

D = 4
REPORTS = 2
CELLS = tuple(product((0, 1), repeat=REPORTS))


def err(x: int, a: int) -> int:
    return 0 if x == a else 1


def contrast_num(b: tuple[int, ...], q: tuple[int, ...], x: int) -> tuple[int, ...]:
    """Baseline-minus-challenger contrast times D."""
    out = []
    for y in range(REPORTS):
        total = 0
        for a in range(2):
            det = D if a == b[y] else 0
            qa = q[y] if a == 1 else D - q[y]
            total += (det - qa) * err(x, a)
        out.append(total)
    return tuple(out)


def margins(m: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(m[y] + m[REPORTS + y] for y in range(REPORTS))


def rho_mass(v: int, x: int) -> int:
    return v if x == 1 else D - v


def rho_diff(b: tuple[int, ...], rho: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(
        rho_mass(rho[y], 1 - b[y]) - rho_mass(rho[y], b[y]) for y in range(REPORTS)
    )


def nu_scaled(
    m: tuple[int, ...], marg: tuple[int, ...], rho: tuple[int, ...], k: int
) -> tuple[int, ...]:
    """Marginal contaminant table times D**3."""
    return tuple(
        (D - k) * m[x * REPORTS + y] * D + k * marg[y] * rho_mass(rho[y], x)
        for x, y in CELLS
    )


def saving_scaled(
    table_d3: tuple[int, ...], contrasts: tuple[tuple[int, ...], ...]
) -> int:
    """Saving times D**4 from a table scaled by D**3 and contrasts by D."""
    return sum(table_d3[idx] * contrasts[x][y] for idx, (x, y) in enumerate(CELLS))


def nominal_saving_scaled(
    m: tuple[int, ...], contrasts: tuple[tuple[int, ...], ...]
) -> int:
    return D * D * sum(m[idx] * contrasts[x][y] for idx, (x, y) in enumerate(CELLS))


def main() -> None:
    if not __debug__:
        raise RuntimeError("Assertions required")
    m_tables = tuple(t for t in product(range(D + 1), repeat=4) if sum(t) == D)
    baselines = tuple(product((0, 1), repeat=REPORTS))
    kernels = tuple(product(range(D + 1), repeat=REPORTS))
    rhos = tuple(product(range(D + 1), repeat=REPORTS))
    assert len(m_tables) == 35 and len(kernels) == 25 and len(rhos) == 25
    counts = {
        key: 0
        for key in (
            "maximin",
            "formula",
            "point",
            "direct",
            "thresholds",
            "switch",
            "t_zero",
            "t_one",
            "zero_margin",
            "zero_edge",
            "negative_edge",
            "tie_balance",
            "positive_balance",
        )
    }
    for m in m_tables:
        marg = margins(m)
        for b in baselines:
            contrasts = {
                q: tuple(contrast_num(b, q, x) for x in range(2)) for q in kernels
            }
            rates = {
                q: tuple(q[y] if b[y] == 0 else D - q[y] for y in range(REPORTS))
                for q in kernels
            }
            diffs = {rho: rho_diff(b, rho) for rho in rhos}
            point = tuple(D * b[y] for y in range(REPORTS))
            for k in range(D + 1):
                nu_tables = [nu_scaled(m, marg, rho, k) for rho in rhos]
                point_index = rhos.index(point)
                worst_by_q: dict[tuple[int, ...], int] = {}
                for q in kernels:
                    nom = nominal_saving_scaled(m, contrasts[q])
                    savings = [
                        saving_scaled(table, contrasts[q]) for table in nu_tables
                    ]
                    worst_by_q[q] = min(savings)
                    counts["direct"] += len(savings)
                    for rho, observed in zip(rhos, savings, strict=True):
                        raw = sum(
                            marg[y] * rates[q][y] * diffs[rho][y]
                            for y in range(REPORTS)
                        )
                        assert D * observed == (D - k) * nom + D * k * raw
                        counts["formula"] += 1
                    penalty = sum(marg[y] * rates[q][y] for y in range(REPORTS))
                    lower = (D - k) * nom - D * D * k * penalty
                    point_saving = saving_scaled(nu_tables[point_index], contrasts[q])
                    assert D * point_saving == lower
                    counts["point"] += 1
                    for offset, expected in ((0, True), (1, False)):
                        threshold = min(savings) + offset
                        direct = all(threshold <= value for value in savings)
                        formula = threshold * D <= lower
                        assert direct is formula is expected
                        counts["thresholds"] += 1

                edges = tuple(
                    m[(1 - b[y]) * REPORTS + y] - m[b[y] * REPORTS + y]
                    for y in range(REPORTS)
                )
                balance = tuple(
                    (D - k) * edges[y] - k * marg[y] for y in range(REPORTS)
                )
                predicted = D * D * sum(max(v, 0) for v in balance)
                assert max(worst_by_q.values()) == predicted
                switch_rate = tuple(D if balance[y] > 0 else 0 for y in range(REPORTS))
                switch_q = tuple(
                    D - switch_rate[y] if b[y] == 1 else switch_rate[y]
                    for y in range(REPORTS)
                )
                assert worst_by_q[switch_q] == predicted
                counts["maximin"] += 1
                counts["switch"] += 1
                counts["t_zero"] += k == 0
                counts["t_one"] += k == D
                counts["zero_margin"] += 0 in marg
                counts["zero_edge"] += 0 in edges
                counts["negative_edge"] += any(v < 0 for v in edges)
                counts["tie_balance"] += 0 in balance
                counts["positive_balance"] += any(v > 0 for v in balance)
    assert counts["formula"] == 35 * 4 * 25 * 5 * 25
    assert counts["maximin"] == 35 * 4 * 5
    print(
        "Maximin games:",
        counts["maximin"],
        "formula cases:",
        counts["formula"],
        "direct comparisons:",
        counts["direct"],
    )
    print(
        "Boundaries t=0/1, zero margin/edge, negative edge, ties, positives:",
        counts["t_zero"],
        counts["t_one"],
        counts["zero_margin"],
        counts["zero_edge"],
        counts["negative_edge"],
        counts["tie_balance"],
        counts["positive_balance"],
    )


if __name__ == "__main__":
    main()
