"""Rational planning checks. Run from the root with .venv/bin/python -IB."""

from fractions import Fraction as F
from itertools import product

BITS = (0, 1)
ZERO = F(0)
ONE = F(1)
HALF = F(1, 2)


def repeated_guess() -> None:
    """Optimize separately over all first purchase times, including no purchase."""
    count = 0
    for horizon, tick in product(range(21), range(81)):
        fee = F(tick, 12)
        alternatives = [F(horizon, 3)]
        alternatives.extend(F(t, 3) + fee for t in range(horizon))
        if min(alternatives) != min(F(horizon, 3), fee):
            raise ArithmeticError("purchase timing", horizon, fee)
        if horizon:
            first = [fee, min(F(horizon - 1, 3), fee) + F(1, 3)]
            winners = [i for i, risk in enumerate(first) if risk == min(first)]
            direct = [i for i in BITS if min(alternatives) == alternatives[1 - i]]
            if winners != direct:
                raise ArithmeticError("optimal first actions", horizon, fee)
        count += 1
    print(f"Perfect information: checked {count} horizon and price pairs")


def branch(p: F, accuracy: F, y: int) -> tuple[F, tuple[F, F]]:
    """Evidence and expected losses of guesses zero and one given report y."""
    weights = tuple(
        prior * (accuracy if x == y else 1 - accuracy)
        for x, prior in enumerate((1 - p, p))
    )
    z = sum(weights, ZERO)
    return z, (weights[1] / z, weights[0] / z)


def adaptive(p: F, accuracy: F, fee: F) -> F:
    """Minimize over all four maps from a noisy report to a guess."""
    return fee + min(
        sum(
            prior * (accuracy if x == y else 1 - accuracy)
            for x, prior in enumerate((1 - p, p))
            for y in BITS
            if guesses[y] != x
        )
        for guesses in product(BITS, repeat=2)
    )


def noisy() -> None:
    """Here purchases precede a single guess. The passive controller sees no bit."""
    for fee, target in ((F(3, 16), F(7, 16)), (F(1, 4), HALF), (F(5, 16), F(9, 16))):
        if adaptive(HALF, F(3, 4), fee) != target:
            raise ArithmeticError("noisy sensor price", fee)
        fixed = min(
            sum(
                HALF * (F(3, 4) if x == y else F(1, 4))
                for x, y in product(BITS, repeat=2)
                if guess != x
            )
            for guess in BITS
        )
        if fixed != HALF or fee + fixed <= target:
            raise ArithmeticError("nonadaptive baseline", fee)
    print("Noisy signal: buy at 3/16, tie at 1/4, pass at 5/16")


def perturbation() -> None:
    """An inverted sensor reverses both later decisions, preserving purchase."""
    p = F(1, 3)
    reference = [branch(p, F(4, 5), y) for y in BITS]
    candidate = [branch(p, F(1, 5), y) for y in BITS]
    base = [min(row) for _, row in reference]
    tv = sum((abs(reference[y][0] - candidate[y][0]) for y in BITS), ZERO) / 2
    charge = (max(base) - min(base)) * tv
    if (tv, charge) != (F(1, 5), F(2, 45)):
        raise ArithmeticError("continuation span", tv, charge)

    # The immediate fee is known only within 1/128 of 1/64. Terminal
    # deviations are known exactly. Each endpoint reoptimizes after reading y.
    shift = ZERO
    for y in BITS:
        ref = reference[y][1]
        mass, alt = candidate[y]
        if ref.index(min(ref)) != y or alt.index(min(alt)) != 1 - y:
            raise ArithmeticError("changed child decisions", y)
        child = min(ref[a] + (alt[a] - ref[a]) for a in BITS)
        shift += mass * (child - base[y])
    center = F(1, 64) + sum(reference[y][0] * base[y] for y in BITS) + shift
    lower, upper = center - charge - F(1, 128), center + charge + F(1, 128)
    if not upper < p:
        raise ArithmeticError("purchase not certified", upper, p)
    for i in range(17):
        fee = F(1, 128) + F(i, 1024)
        target = adaptive(p, F(1, 5), fee)
        if not lower <= target <= upper:
            raise ArithmeticError("action envelope", fee, target)
        if not p - target <= p - lower:
            raise ArithmeticError("forced passive regret", target)
    print(f"Inverted sensor: purchase interval [{lower}, {upper}] below {p}")


if __name__ == "__main__":
    repeated_guess()
    noisy()
    perturbation()
