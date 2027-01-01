"""Exact checks for model uncertainty, including sharp and failed bounds."""

from fractions import Fraction as F
from itertools import product

ZERO, HALF, ONE = F(0), F(1, 2), F(1)
Row = tuple[F, ...]


def bit(x: F) -> Row:
    return (1 - x, x)


def tv(p: Row, q: Row) -> F:
    return sum((abs(a - b) for a, b in zip(p, q, strict=True)), ZERO) / 2


def observe(p: Row, column: Row) -> tuple[F, Row]:
    mass = tuple(x * l for x, l in zip(p, column, strict=True))
    z = sum(mass, ZERO)
    return z, tuple(v / z for v in mass) if z else ()


def posterior_grid() -> None:
    grid = [F(i, 4) for i in range(5)]
    laws = list(map(bit, grid))
    sensors = list(product(grid, repeat=2))
    valid = support = 0
    for p, q, f, g in product(laws, laws, sensors, sensors):
        zp, left = observe(p, f)
        zq, right = observe(q, g)
        if not zp or not zq:
            continue
        rho = tv(p, q)
        eta = max(abs(f[i] - g[i]) for i in range(2))
        if max(zp, zq) * tv(left, right) > rho * max(*f, *g) + (1 - rho) * eta:
            raise ArithmeticError("posterior", p, q, f, g)
        valid += 1
    for p, f, eta, r in product(laws, sensors, grid, grid):
        safe = sum(p[i] for i in range(2) if f[i] > eta)
        worst = tuple(max(ZERO, l - eta) for l in f)
        possible = all(observe(q, worst)[0] > 0 for q in laws if tv(p, q) <= r)
        if possible != (min(f) > eta or safe > r):
            raise ArithmeticError("support", p, f, eta, r)
        support += 1
    if (valid, support) != (12544, 3125):
        raise ArithmeticError("incomplete grid", valid, support)
    print(f"Grid: {valid} positive posterior pairs and {support} support tests")


def sharpness() -> None:
    for rho, eta in product((F(1, 10), HALF, F(3, 4)), (F(1, 100), F(1, 4))):
        zp, left = observe((rho, 1 - rho, ZERO), (ONE, eta, ONE))
        zq, right = observe((ZERO, 1 - rho, rho), (ONE, ZERO, ONE))
        if max(zp, zq) * tv(left, right) != rho + (1 - rho) * eta:
            raise ArithmeticError("overlap charge", rho, eta)
    # An error term weighted only by differences of prior masses vanishes here.
    p = bit(HALF)
    f, g = bit(F(49, 100)), bit(F(51, 100))
    zp, left = observe(p, f)
    zq, right = observe(p, g)
    if max(zp, zq) * tv(left, right) != F(1, 100):
        raise ArithmeticError("equal priors", left, right)
    print("Six sharp pairs and positive sensor error at identical predictions")


def reversal() -> None:
    """Test every subset of the three changes, with both transition rows equal."""
    expected = ((F(49, 100), F(1029, 2083)), (F(247, 500), F(15561, 31247)))
    for move, sense, cost in product((0, 1), repeat=3):
        predicted = bit(F(49, 100) + move * F(1, 250))
        _, post = observe(predicted, bit(HALF + sense * F(1, 250)))
        if post[1] != expected[move][sense]:
            raise ArithmeticError("posterior probability", move, sense, post)
        excess = post[1] + cost * F(3, 500) - post[0]
        if (excess > 0) != bool(move and sense and cost) or not excess:
            raise ArithmeticError("three changes", move, sense, cost, excess)
    if excess != F(31241, 15623500):
        raise ArithmeticError("joint regret", excess)
    print(f"Eight subsets, only the joint change reverses the choice, regret {excess}")


def feedback() -> None:
    """The alternative changes both transition rows, both sensors and one cost."""
    delta = F(1, 256)
    for word in product(range(2), repeat=5):
        p, q, radius = F(3, 4), F(5, 8), F(1, 8)
        for k in range(len(word) + 1):
            a = int(p > HALF)
            if abs(2 * p - 1) <= 2 * radius + delta or a != int(2 * q + delta > 1):
                raise ArithmeticError("action", word, k)
            if k == len(word):
                break
            # Row probabilities for next state 1 are (3+a)/8 and (4+a)/8.
            f = bit((1 + 2 * word[k]) * F(1, 4))
            g = tuple(l + (2 * word[k] - 1) * delta for l in f)
            zp, left = observe(bit((3 + a + p) / 8), f)
            zq, right = observe(bit((3 + a + q) / 8 + delta), g)
            rho = min(ONE, radius / 8 + delta)
            radius = min(ONE, ((max(*f, *g) - delta) * rho + delta) / zp)
            if not zq or tv(left, right) > radius:
                raise ArithmeticError("propagation", word, k)
            p, q = left[1], right[1]
    print("Synchronized actions on all 32 five-reading words")


if __name__ == "__main__":
    posterior_grid()
    sharpness()
    reversal()
    feedback()
