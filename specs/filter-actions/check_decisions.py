"""Cross-check sequential acquisition by exhausting contingent policies."""

from fractions import Fraction as F
from functools import cache
from itertools import product

Pair = tuple[F, F]
ZERO, HALF, ONE = F(0), F(1, 2), F(1)


@cache
def solve(b: F, p: F, c: F, n: int) -> tuple[F, str]:
    """Normalized Bayesian recursion for 0 < p < 1. Prefer stopping at ties."""
    s = min(b, 1 - b)
    if n == 0:
        return s, "stop"
    z = b * p + (1 - b) * (1 - p)
    w = 1 - z
    buy = (
        c
        + z * solve(b * p / z, p, c, n - 1)[0]
        + w * solve(b * (1 - p) / w, p, c, n - 1)[0]
    )
    return (buy, "sense") if buy < s else (s, "stop")


def plans(p: F, fee: F, n: int) -> list[Pair]:
    """List every plan's two state-conditional losses, without computing beliefs."""
    guesses = [(ZERO, ONE), (ONE, ZERO)]
    if not n:
        return guesses
    return guesses + [
        (fee + p * a + (1 - p) * c, fee + (1 - p) * b + p * d)
        for (a, b), (c, d) in product(plans(p, fee, n - 1), repeat=2)
    ]


def enumerate_policies() -> None:
    grid = tuple(F(i, 16) for i in range(17))
    prices = (ZERO, F(1, 50), F(1, 20), F(3, 44), F(1, 4))
    tested = 0
    for p, n in product((F(3, 5), F(3, 4), F(9, 10)), range(4)):
        previous = set(grid)
        for fee in prices:
            policies = plans(p, fee, n)
            if len(policies) != (2, 6, 38, 1446)[n]:
                raise ArithmeticError("incomplete policy set", n)
            reads: set[F] = set()
            for b in grid:
                risks = [(1 - b) * x + b * y for x, y in policies]
                best = min(risks)
                act = "sense" if best < min(risks[:2]) else "stop"
                if solve(b, p, fee, n) != (best, act) or solve(1 - b, p, fee, n) != (
                    best,
                    act,
                ):
                    raise ArithmeticError("exhaustive optimum", b, p, fee, n)
                if act == "sense":
                    reads.add(b)
                if n == 1 and ((act == "sense") != (1 - p + fee < b < p - fee)):
                    raise ArithmeticError("one-step threshold", b, p, fee)
                if n and best > solve(b, p, fee, n - 1)[0]:
                    raise ArithmeticError("horizon monotonicity", b, p, fee, n)
                tested += 1
            if not reads.issubset(previous) or (
                reads and reads != {b for b in grid if min(reads) <= b <= max(reads)}
            ):
                raise ArithmeticError("nested interval", p, fee, n)
            previous = reads
    print(
        f"Sensing: {tested} cases vs every plan, up to {len(policies)} plans per case"
    )


def limits() -> None:
    b, p, c = F(1, 4), F(3, 4), F(1, 20)
    for fee in (ZERO, c, F(3, 44), F(1, 10), F(1, 4)):
        if solve(b, p, fee, 1) != (b, "stop") or solve(b, p, fee, 2) != (
            min(b, F(5, 32) + F(11, 8) * fee),
            "sense" if fee < F(3, 44) else "stop",
        ):
            raise ArithmeticError("option price", fee)
    if (solve(b, p, c, 2), solve(F(1, 10), p, c, 1), solve(HALF, p, c, 1)) != (
        (F(9, 40), "sense"),
        (F(1, 10), "stop"),
        (F(3, 10), "sense"),
    ):
        raise ArithmeticError("contingent purchase")
    # Conditional on a return to either quarter prior, restart the same rule.
    residual = ONE
    readings = error = ZERO
    for n in range(51):
        truncated = readings * c + error + residual * b
        if truncated != F(21, 100) + F(1, 25) * F(3, 8) ** n:
            raise ArithmeticError("pair expansion", n)
        for depth in (2 * n, 2 * n + 1):
            if solve(b, p, c, depth)[0] != truncated:
                raise ArithmeticError("paired horizons", depth)
        readings += residual * F(11, 8)
        error += residual * F(5, 8) * F(1, 10)
        residual *= F(3, 8)
        if readings + residual * F(11, 5) != F(11, 5) or error + residual * F(
            1, 10
        ) != F(1, 10):
            raise ArithmeticError("renewal balance", n)
    print("Sensing: first 102 horizons, threshold 3/44, limiting cost 21/100")

    tests = 0
    for prior, accuracy, fee in product(
        (F(1, 7), b, HALF), (F(3, 5), p, F(9, 10)), (F(1, 500), c, F(1, 8))
    ):
        for n in (1, 2, 3, 6, 10, 25):
            short = solve(prior, accuracy, fee, n)[0]
            for m in (n, n + 1, n + 16, 50):
                long = solve(prior, accuracy, fee, m)[0]
                if not (0 <= 2 * fee * n * (short - long) <= long):
                    raise ArithmeticError("truncation", prior, accuracy, fee, n, m)
                # Compare squared errors so even irrational overlap factors
                # are checked using only rational arithmetic.
                overlap = prior * (1 - prior) * (4 * accuracy * (1 - accuracy)) ** n
                if (short - long) ** 2 > overlap:
                    raise ArithmeticError("report overlap", prior, accuracy, fee, n, m)
                tests += 1
    print(f"Sensing: {tests} fee and overlap comparisons")


def all_priors() -> None:
    tested = 0
    for p in (F(1, 10), F(1, 4), HALF, F(3, 4), F(9, 10)):
        threshold = abs(p - HALF)
        for fee in (max(ZERO, threshold - F(1, 100)), threshold, threshold + F(1, 100)):
            for n in range(1, 13):
                passive = True
                for i in range(17):
                    prior = F(i, 16)
                    risk, action = solve(prior, p, fee, n)
                    if (risk, action) != solve(prior, 1 - p, fee, n):
                        raise ArithmeticError("inverted labels", prior, p, fee, n)
                    passive &= action == "stop"
                    tested += 1
                if passive != (threshold <= fee):
                    raise ArithmeticError("uniform passive threshold", p, fee, n)
    print(f"Sensing: {tested} universal-price and label-symmetry checks")


if __name__ == "__main__":
    enumerate_policies()
    limits()
    all_priors()
