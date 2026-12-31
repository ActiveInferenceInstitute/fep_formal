"""Rational checks for vector filtering and quadratic decisions."""

from fractions import Fraction as F
from itertools import product

Vector = tuple[F, ...]
Table = tuple[Vector, ...]
ZERO = F(0)
ONE = F(1)
HALF = F(1, 2)
X: Table = tuple(product((-ONE, ONE), repeat=2))
PRIOR = (F(1, 4),) * 4
AXES = range(2)
STATES = range(4)
A = ((HALF, F(1, 4)), (F(1, 4), HALF))
T = tuple(
    tuple(
        HALF * (x == y) + F(1, 4) * (x == y[::-1]) + F(1, 8) * (y[0] == y[1]) for y in X
    )
    for x in X
)
HIT = tuple((4 + 2 * x + y) / 8 for x, y in X)
EMISSION = (tuple(1 - t for t in HIT), HIT)


def dot(x: Vector, y: Vector) -> F:
    return sum((a * b for a, b in zip(x, y, strict=True)), ZERO)


def diff(a: Vector, b: Vector) -> Vector:
    return tuple(x - y for x, y in zip(a, b, strict=True))


def mean(p: Vector) -> Vector:
    return tuple(dot(p, col) for col in zip(*X, strict=True))


def cov(p: Vector, i: int, j: int) -> F:
    m = mean(p)
    return sum(
        (mass * (x[i] - m[i]) * (x[j] - m[j]) for mass, x in zip(p, X, strict=True)),
        ZERO,
    )


def quad(a: Vector) -> F:
    # W = I + uu^T with u = (1,1).
    return dot(a, a) + (a[0] + a[1]) ** 2


def loss(p: Vector, a: Vector) -> F:
    return dot(p, tuple(quad(diff(a, x)) for x in X))


def branches(p: Vector, columns: Table) -> tuple[tuple[F, Vector], ...]:
    result: list[tuple[F, Vector]] = []
    for col in columns:
        mass = tuple(x * y for x, y in zip(p, col, strict=True))
        evidence = sum(mass, ZERO)
        result.append((evidence, tuple(x / evidence for x in mass) if evidence else p))
    if sum((z for z, _ in result), ZERO) != 1:
        raise ArithmeticError("unnormalized output", columns)
    return tuple(result)


def path_mass(word: tuple[int, ...]) -> Vector:
    """Enumerate hidden paths, without normalizing at intermediate readings."""
    final = [ZERO] * len(X)
    for path in product(STATES, repeat=len(word) + 1):
        mass = PRIOR[path[0]]
        for k, y in enumerate(word):
            u, v = path[k], path[k + 1]
            mass *= T[u][v] * EMISSION[y][v]
        final[path[-1]] += mass
    return tuple(final)


def forecast(p: Vector) -> Vector:
    pred = tuple(dot(p, col) for col in zip(*T, strict=True))
    if mean(pred) != tuple(dot(row, mean(p)) for row in A):
        raise ArithmeticError("affine forecast", p)
    readings = branches(pred, EMISSION)
    for i, j in product(AXES, repeat=2):
        transported = sum(
            A[i][k] * A[j][l] * cov(p, k, l) for k, l in product(AXES, repeat=2)
        )
        process = dot(p, tuple(cov(row, i, j) for row in T))
        if cov(pred, i, j) != transported + process:
            raise ArithmeticError("process covariance", p, i, j)
        remaining = sum(z * cov(q, i, j) for z, q in readings)
        learned = sum(
            z * (mean(q)[i] - mean(pred)[i]) * (mean(q)[j] - mean(pred)[j])
            for z, q in readings
        )
        if remaining + learned != cov(pred, i, j):
            raise ArithmeticError("innovation covariance", p, i, j)
    return pred


def series() -> None:
    for x, row in zip(X, T, strict=True):
        if sum(row) != 1 or min(row) < 0 or mean(row) != tuple(dot(a, x) for a in A):
            raise ArithmeticError("transition", x)
    first = forecast(PRIOR)
    if cov(first, 0, 1) != F(1, 4):
        raise ArithmeticError("missing cross-covariance")
    z, hit = branches(first, EMISSION)[1]
    if (z, mean(hit), quad(mean(hit))) != (HALF, (F(9, 16), F(3, 8)), F(171, 128)):
        raise ArithmeticError("initial posterior", z, hit)
    count = 0

    def visit(word: tuple[int, ...], p: Vector, mass: F) -> None:
        nonlocal count
        if tuple(mass * x for x in p) != path_mass(word):
            raise ArithmeticError("joint paths", word)
        count += 1
        if len(word) == 4:
            return
        pred = forecast(p)
        old = mean(pred)
        for y, (z, q) in enumerate(branches(pred, EMISSION)):
            a = mean(q)
            for i in AXES:
                scaled = sum(
                    pred[s] * EMISSION[y][s] * (X[s][i] - old[i]) for s in STATES
                )
                if z * (a[i] - old[i]) != scaled:
                    raise ArithmeticError("innovation", word, y, i)
            if loss(q, old) - loss(q, a) != quad(diff(old, a)):
                raise ArithmeticError("forecast regret", word, y)
            visit((*word, y), q, mass * z)

    visit((), PRIOR, ONE)
    if count != 31:
        raise ArithmeticError("prefix coverage", count)
    print("Vector series: 31 prefixes, 60 covariance entries, 30 action regrets")


def channels() -> None:
    for sign, target in ((1, F(3, 2)), (-1, HALF)):
        hit = tuple((2 + x + sign * y) / 4 for x, y in X)
        columns = (tuple(1 - t for t in hit), hit, (ZERO,) * 4)
        reports = branches(PRIOR, columns)
        gain = loss(PRIOR, mean(PRIOR)) - sum(z * loss(q, mean(q)) for z, q in reports)
        matrix = tuple(
            sum(z * mean(q)[i] * mean(q)[j] for z, q in reports)
            for i, j in product(AXES, repeat=2)
        )
        if matrix != (F(1, 4), F(sign, 4), F(sign, 4), F(1, 4)) or gain != target:
            raise ArithmeticError("cross term", sign, gain)
        # Compute action risk by summing over the forward joint, including
        # an arbitrarily bad decision at an impossible output.
        low, high = mean(reports[0][1]), mean(reports[1][1])
        for swap in (False, True):
            pair = (high, low) if swap else (low, high)
            rule = (*pair, (F(999), ZERO))
            direct = sum(
                PRIOR[s] * columns[y][s] * quad(diff(rule[y], X[s]))
                for s, y in product(STATES, range(3))
            )
            regret = sum(
                z * quad(diff(rule[y], mean(q))) for y, (z, q) in enumerate(reports)
            )
            if direct + gain != 4 + regret or (regret > 0) != swap:
                raise ArithmeticError("joint regret", sign, swap)
    # Reporting whether the signs agree changes the posterior but leaves its mean fixed.
    parity = tuple(F(int(x == y)) for x, y in X)
    for z, q in branches(PRIOR, (parity, tuple(1 - t for t in parity))):
        if z != HALF or q == PRIOR or mean(q) != mean(PRIOR):
            raise ArithmeticError("zero action value", q)
    print(
        "Same marginal gains, coupled values 3/2 and 1/2. Parity leaves the action unchanged."
    )


def box() -> None:
    def diagonal(v: Vector) -> F:
        return v[0] ** 2 + 2 * v[1] ** 2

    target = (F(2), ZERO)
    clipped = (ONE, ZERO)
    for i, j in product(range(-8, 9), repeat=2):
        a = (F(i, 8), F(j, 8))
        excess = diagonal(diff(a, target)) - diagonal(diff(clipped, target))
        if excess < diagonal(diff(a, clipped)) or (excess == 0) != (a == clipped):
            raise ArithmeticError("box projection", a)
    if quad(diff(clipped, target)) != 2 or quad(diff((ONE, HALF), target)) != F(3, 2):
        raise ArithmeticError("coupled counterexample")
    print("Box: 289 feasible actions. Coupling defeats coordinate clipping by 1/2.")


if __name__ == "__main__":
    series()
    channels()
    box()
