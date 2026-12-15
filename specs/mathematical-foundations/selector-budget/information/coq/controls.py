"""Audit the ordered channel to posterior conversion independently of a solver."""

import json
from decimal import Decimal, localcontext
from fractions import Fraction


def check(value, label):
    if not value:
        raise ArithmeticError(label)


def dec(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def atom(joint, reference):
    return dec(joint) * dec(joint / reference).ln() if joint else Decimal(0)


def uniform_kl(p):
    return atom(p, Fraction(1, 2)) + atom(1 - p, Fraction(1, 2))


def four_cells(p, q):
    """Compute information using report mass and the fair prior."""
    z = (p + q) / 2
    return sum(
        atom(joint, product)
        for joint, product in (
            ((1 - p) / 2, (1 - z) / 2),
            ((1 - q) / 2, (1 - z) / 2),
            (p / 2, z / 2),
            (q / 2, z / 2),
        )
    )


def audit(mesh=32):
    rows = 0
    worst = Decimal(0)
    absent = (Fraction(0), Fraction(1, 3), Fraction(1))
    for i in range(mesh + 1):
        for j in range(mesh + 1):
            p, q = Fraction(i, mesh), Fraction(j, mesh)
            z = (p + q) / 2
            errors0 = ((1 - q) / (2 * (1 - z)),) if z != 1 else absent
            errors1 = (p / (2 * z),) if z else absent
            for r in errors0:
                for x in errors1:
                    check(0 <= r <= 1 and 0 <= x <= 1, "posterior range")
                    check((1 - z) * r + z * (1 - x) == Fraction(1, 2), "state prior")
                    check((2 * z * x, 2 * z * (1 - x)) == (p, q), "channel labels")
                    check((1 - z) * r + z * x == (1 + p - q) / 2, "error")
                    y0 = (1 - p) / 2 + (p + (1 - q)) / 4
                    check(y0 == Fraction(3, 4) - z / 2, "forecast")
                    mi = dec(1 - z) * uniform_kl(r) + dec(z) * uniform_kl(x)
                    worst = max(worst, abs(mi - four_cells(p, q)))
                    rows += 1
    check(worst < Decimal("1e-74"), "posterior information residual")
    p, q = Fraction(1, 3), Fraction(2, 3)
    h = Decimal(2).ln()
    i = four_cells(p, q)
    j = four_cells(q, p)
    check(abs(i - j) < Decimal("1e-74"), "information invariant under row swap")
    good, bad = h / 6 - i, -h / 6 - j
    check(good > 0 > bad, "reversing labels must reverse the unit neutral gain")
    check(abs(good - (Decimal(3) / Decimal(8).sqrt()).ln()) < Decimal("1e-74"), "value")
    return {
        "ordered_channels": (mesh + 1) ** 2,
        "posterior_reconstructions": rows,
        "largest_absolute_mi_residual": str(worst),
        "unit_neutral_gain": str(good),
        "swapped_gain": str(bad),
        "precision": 80,
    }


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 80
        print(json.dumps(audit(), indent=2))
