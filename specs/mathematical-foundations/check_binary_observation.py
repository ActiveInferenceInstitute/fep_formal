"""Compare the value formula with exact enumeration of the four decision rules."""

from fractions import Fraction
from itertools import product


def check(table: tuple[int, ...], a: Fraction) -> None:
    # Table order is (false, false), (false, true), (true, false), (true, true).
    # Each rule is a pair of actions indexed by the reported bit.
    risks = {
        rule: sum(
            (a if s == y else 1 - a) * table[2 * s + rule[y]] / 2
            for s, y in product(range(2), repeat=2)
        )
        for rule in product(range(2), repeat=2)
    }
    blind = min(risks[0, 0], risks[1, 1])
    observed = min(risks.values())
    delta0, delta1 = table[1] - table[0], table[3] - table[2]
    b, d = Fraction(delta1 + delta0, 2), Fraction(delta1 - delta0, 2)
    spread = (2 * a - 1) * abs(d)
    if blind - observed != max(Fraction(0), spread - abs(b)) / 2:
        raise ArithmeticError(table, a, risks)

    # Include the exact break-even fee even when it is zero.
    for fee in (0, Fraction(1, 8), blind - observed):
        if (observed + fee < blind) != (abs(b) + 2 * fee < spread):
            raise ArithmeticError(table, a, fee, risks)


if __name__ == "__main__":
    count = 0
    for entries in product(range(-2, 3), repeat=4):
        for numerator in range(4, 9):
            check(entries, Fraction(numerator, 8))
            count += 1
    print(
        f"Checked {count} combinations of loss table and accuracy, four rules per case."
    )
