"""Enumerate joint laws and check the sensor's transient and charged costs."""

from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from functools import cache
from itertools import product

HALF = F(1, 2)
BITS = (0, 1)


def require(ok: bool, *data: object) -> None:
    if not ok:
        raise ArithmeticError(*data)


def decimal(x: F) -> D:
    return D(x.numerator) / D(x.denominator)


def band(x: F) -> F:
    return max(F(0), abs(x - HALF) - F(1, 4))


def squared(x: F) -> F:
    return max(F(0), min(F(1), F(3, 2) - 2 * x))


def joint(x: F, a: F) -> tuple[F, F, F, F, F]:
    """Direct enumeration, with a equal to the squared command."""
    law = [[F(0), F(0)], [F(0), F(0)]]
    for old, new, report in product(BITS, repeat=3):
        transition = (1 + 2 * old + a) / 5
        law[new][report] += (
            (x if old else 1 - x)
            * (transition if new else 1 - transition)
            * (F(3, 4) if report == new else F(1, 4))
        )
    p = law[1][0] + law[1][1]
    q = law[0][1] + law[1][1]
    require(law[0][0] + law[1][0] + q == 1, "normalization")
    low, high = law[1][0] / (1 - q), law[1][1] / q
    variance = (1 - q) * low * (1 - low) + q * high * (1 - high)
    return p, q, low, high, variance


@cache
def divergence(q: F) -> D:
    r = decimal(q)
    return r * (2 * r).ln() + (1 - r) * (2 * (1 - r)).ln()


def grid() -> int:
    n = 0
    for i, j in product(range(61), repeat=2):
        x, a = F(i, 60), F(j, 60)
        p, q, low, high, variance = joint(x, a)
        z = abs(p - HALF)
        ratio = z**2 / (1 - z**2)
        require(q == F(1, 4) + p / 2, "report", x, a)
        require((1 - q) * low + q * high == p, "tower", x, a)
        require((1 - q) * band(low) + q * band(high) == F(3, 8) * z, "drift", x, a)
        require(variance == F(3, 16) - F(9, 16) * ratio, "variance", x, a)
        require(decimal(z**2 / 2) <= divergence(q) <= decimal(ratio / 2), "KL", x, a)
        adjustment = variance - F(3, 16)
        require(F(1, 13) <= low <= high <= F(12, 13), "posterior range", x, a)
        require(divergence(q) + decimal(F(41, 50) * adjustment) >= 0, "light", x, a)
        if F(1, 13) <= x <= F(12, 13):
            require(z <= F(7, 26), "reachable displacement", x, a)
            require(
                divergence(q) + decimal(F(417, 500) * adjustment) >= 0,
                "reachable",
                x,
                a,
            )
        if a == int(x > HALF):
            drift = (band(x) - ((1 - q) * band(low) + q * band(high))) / 175
            for w in (F(106, 125), F(8, 9), F(1), F(2)):
                margin = F(1, 400000) + (w - F(106, 125)) / 176
                require(
                    divergence(q) + decimal(w * adjustment + drift + margin) <= 0,
                    "corrected",
                    x,
                    w,
                )
            require(divergence(q) + decimal(adjustment) <= -D(1) / 1600, "push", x)
        n += 1
    return n


def coefficients(x: F) -> tuple[D, D]:
    """Compute discounted excess from the probabilities of successive reports.

    After the first inward report every later divergence is zero. Propagate
    the remaining branch exactly, without subtracting two divergent costs.
    """
    terms = []
    mass = F(1)
    for _ in range(90):
        p, q, low, high, _ = joint(x, squared(x))
        require(abs(p - HALF) == F(2, 5) * band(x), "displacement", x)
        terms.append(decimal(mass) * divergence(q))
        if p >= HALF:
            require(band(low) == 0, "inward low", x)
            x, mass = high, mass * q
        else:
            require(band(high) == 0, "inward high", x)
            x, mass = low, mass * (1 - q)
    require(mass * F(4, 85) * band(x) < F(1, 10**70), "truncation")
    h = sum(terms, D(0))
    slope = sum((i * value for i, value in enumerate(terms)), D(0))
    for eps in (D(1), D("0.5"), D("0.01"), D("1e-8"), D("1e-20")):
        v = D(0)
        for value in reversed(terms):
            v = value + (1 - eps) * v
        err = v - h + eps * slope
        require(-D("1e-68") <= err <= eps**2 * 9 / 24565 + D("1e-68"), "remainder", eps)
    return h, slope


def table_check(n: int, initial: F, horizon: int) -> None:
    """Run the unpriced controller from its table and verify every true report branch."""

    def nearest(x: F) -> int:
        return (x * n + HALF).__floor__()

    table: list[tuple[F, int, int]] = []
    for i in range(n + 1):
        x = F(i, n)
        a = squared(x)
        _, _, low, high, _ = joint(x, a)
        table.append((a, nearest(low), nearest(high)))
    radius = F(49, 38 * n)
    layer = [(initial, nearest(initial), F(1))]
    excess = D(0)
    k = decimal(F(13, 7)).ln() / 3
    for t in range(1, horizon + 1):
        children = []
        for belief, i, mass in layer:
            a, left, right = table[i]
            _, q, low, high, _ = joint(belief, a)
            excess += decimal(mass) * divergence(q)
            for post, j, prob in ((low, left, 1 - q), (high, right, q)):
                require(abs(post - F(j, n)) <= radius, "table radius", n, t, i, post, j)
                children.append((post, j, prob * mass))
        require(sum((row[2] for row in children), F(0)) == 1, "tree mass")
        require(excess <= 2 * k * t * decimal(radius) + k, "table bound", n, t)
        layer = children


def main() -> None:
    with localcontext() as ctx:
        ctx.prec = 84
        print("Exact joint laws", grid())
        for n, x in product((1, 2, 7, 32, 101), (F(0), F(1, 6), HALF, F(9, 10), F(1))):
            table_check(n, x, 8)
        print("Checked 25 finite controllers and priors through 6,400 report words")
        require(
            joint(F(0), F(1))[:4] == (F(2, 5), F(9, 20), F(2, 11), F(2, 3)),
            "first step",
        )
        for x in (F(0), F(1, 10), F(1, 4), HALF, F(9, 10), F(1)):
            h, slope = coefficients(x)
            potential = decimal(F(4, 85) * band(x))
            require(0 <= h <= potential and 0 <= slope <= 3 * potential / 17, "bias", x)
            print(f"x={x}   bias={h:.18f}   coefficient={slope:.18f}")


if __name__ == "__main__":
    main()
