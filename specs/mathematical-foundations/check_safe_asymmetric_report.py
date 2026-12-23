"""Compare direct asymmetric binary risks with exact maximin certificates."""

from fractions import Fraction
from itertools import product

Vector = tuple[int, ...]
CELLS = tuple(product(range(2), range(2)))  # state, report
COSTS = ((1, 1), (1, 2), (2, 1), (1, 4), (4, 1))
RULES = tuple(product(range(5), repeat=2))  # report departure numerators / 4
DETERMINISTIC = tuple(product((0, 4), repeat=2))


def tables(n: int) -> tuple[Vector, ...]:
    return tuple(p for p in product(range(n + 1), repeat=4) if sum(p) == n)


def loss(c01: int, c10: int, state: int, action: int) -> int:
    if state == action:
        return 0
    return c01 if state == 0 else c10


def risk(mass: Vector, rule: Vector, c01: int, c10: int) -> int:
    # rule entries are four times the probability of action one.
    total = 0
    for (state, report), weight in zip(CELLS, mass, strict=True):
        for action, probability in enumerate((4 - rule[report], rule[report])):
            total += weight * probability * loss(c01, c10, state, action)
    return total


def edge(source: Vector, baseline: Vector, report: int, c01: int, c10: int) -> int:
    # Four times the signed nominal edge.
    base = baseline[report]
    m0 = source[report]  # state 0 is first in CELLS
    m1 = source[2 + report]
    if base:
        return c01 * m0 - c10 * m1
    return c10 * m1 - c01 * m0


def closed_value(
    source: Vector, baseline: Vector, c01: int, c10: int, k: int
) -> tuple[Fraction, Fraction, Fraction]:
    edges = [edge(source, baseline, y, c01, c10) for y in range(2)]
    p0 = sum(max(0, edges[y]) for y in range(2) if baseline[y] == 0)
    p1 = sum(max(0, edges[y]) for y in range(2) if baseline[y] == 1)
    remain = Fraction(4 - k, 4)
    target = Fraction(k, 4)
    cand0 = (
        remain
        * (Fraction(p0, 4) + min(Fraction(1), Fraction(c01, c10)) * Fraction(p1, 4))
        - target * c01
    )
    cand1 = (
        remain
        * (Fraction(p1, 4) + min(Fraction(1), Fraction(c10, c01)) * Fraction(p0, 4))
        - target * c10
    )
    return cand0, cand1, max(Fraction(0), cand0, cand1)


def departure(baseline: Vector, rule: Vector, y: int) -> int:
    return rule[y] if baseline[y] == 0 else 4 - rule[y]


def worst_formula(
    source: Vector, baseline: Vector, rule: Vector, c01: int, c10: int, k: int
) -> int:
    # Risk numerator denominators are 16 * 4 = 64.
    nominal = sum(
        departure(baseline, rule, y) * edge(source, baseline, y, c01, c10)
        for y in range(2)
    )
    charge = max(
        (c01 if baseline[y] == 0 else c10) * departure(baseline, rule, y)
        for y in range(2)
    )
    return (4 - k) * nominal - 4 * k * charge


def structured(
    baseline: Vector, target: int, c01: int, c10: int, source: Vector
) -> Vector:
    actions = []
    for y in range(2):
        if edge(source, baseline, y, c01, c10) <= 0:
            ramp = 0
        else:
            cost = c01 if baseline[y] == 0 else c10
            ramp = min(4, (4 * target) // cost)
        actions.append(ramp if baseline[y] == 0 else 4 - ramp)
    return tuple(actions)


def check(source: Vector, k: int) -> tuple[int, int, int, int, int, int]:
    noise_tables = tables(2)
    targets = [
        tuple((4 - k) * u + 2 * k * v for u, v in zip(source, noise, strict=True))
        for noise in noise_tables
    ]
    assert len(targets) == 10 and all(sum(row) == 16 for row in targets)
    direct = zeros = pooled = mixed = shifted = guards = 0
    for baseline in product((0, 1), repeat=2):
        for c01, c10 in COSTS:
            base_rule = tuple(4 if action else 0 for action in baseline)
            base_risks = [risk(mass, base_rule, c01, c10) for mass in targets]
            cand0, cand1, value = closed_value(source, baseline, c01, c10, k)
            q0 = structured(baseline, c01, c01, c10, source)
            q1 = structured(baseline, c10, c01, c10, source)
            assert q0 in RULES and q1 in RULES
            best_direct = best_deterministic = best_structured = -(1 << 60)
            for rule in RULES:
                rule_risks = [risk(mass, rule, c01, c10) for mass in targets]
                observed = min(
                    b - r for b, r in zip(base_risks, rule_risks, strict=True)
                )
                formula = worst_formula(source, baseline, rule, c01, c10, k)
                assert observed == formula
                nominal = sum(
                    departure(baseline, rule, y) * edge(source, baseline, y, c01, c10)
                    for y in range(2)
                )
                charge = max(
                    (c01 if baseline[y] == 0 else c10) * departure(baseline, rule, y)
                    for y in range(2)
                )
                assert Fraction(formula, 64) == Fraction(4 - k, 4) * Fraction(
                    nominal, 16
                ) - Fraction(k, 4) * Fraction(charge, 4)
                if c01 == c10 == 1:
                    peak = max(departure(baseline, rule, y) for y in range(2))
                    assert formula == (4 - k) * nominal - 4 * k * peak
                best_direct = max(best_direct, observed)
                if rule in DETERMINISTIC:
                    best_deterministic = max(best_deterministic, observed)
                if rule in (base_rule, q0, q1):
                    best_structured = max(best_structured, observed)
                guards += 1
                direct += len(targets)
            assert Fraction(best_direct, 64) == value
            assert Fraction(best_structured, 64) == value
            assert Fraction(best_deterministic, 64) <= value
            mixed += Fraction(best_deterministic, 64) < value
            if cand0 == cand1 == 0:
                zeros += 1
            if value > 0:
                pooled += 1
            if c01 != c10:
                symmetric = closed_value(source, baseline, 1, 1, k)[2]
                shifted += (symmetric > 0) != (value > 0)
    return mixed, zeros, pooled, shifted, guards, direct


def main() -> None:
    if not __debug__:
        raise RuntimeError("Assertions required")
    sources = tables(4)
    assert len(sources) == 35
    runs = [check(source, k) for source in sources for k in range(5)]
    assert len(runs) == 175
    total = tuple(map(sum, zip(*runs, strict=True)))
    print(
        "Mixed wins, zero candidates, positive, shifted, rule scans, comparisons:",
        total,
    )
    assert total == (68, 264, 930, 398, 87500, 875000)
    assert total[4] == 35 * 5 * 4 * 5 * 25
    assert total[5] == 35 * 5 * 4 * 5 * 25 * 10
    print(f"Grid-only mixed strict gains: {total[0]}; sign changes: {total[3]}")


if __name__ == "__main__":
    main()
