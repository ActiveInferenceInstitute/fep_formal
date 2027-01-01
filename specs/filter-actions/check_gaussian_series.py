"""Compare Gaussian moment formulas with exact finite innovation trees."""

from fractions import Fraction as F
from itertools import product
from typing import NamedTuple

Vec = tuple[F, F]
Mat = tuple[Vec, Vec]
ZERO, ONE = F(0), F(1)
ORIGIN = (ZERO, ZERO)
IDENTITY = ((ONE, ZERO), (ZERO, ONE))
ROTATION = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))


class Frame(NamedTuple):
    ticks: int  # duration in units of log(2)
    basis: Mat
    center: Vec


class Path(NamedTuple):
    weight: F
    start: Vec
    end: Vec


def add(a: Vec, b: Vec) -> Vec:
    return a[0] + b[0], a[1] + b[1]


def sub(a: Vec, b: Vec) -> Vec:
    return a[0] - b[0], a[1] - b[1]


def dot(a: Vec, b: Vec) -> F:
    return a[0] * b[0] + a[1] * b[1]


def apply(a: Mat, b: Vec) -> Vec:
    return dot(a[0], b), dot(a[1], b)


def transpose(a: Mat) -> Mat:
    return (a[0][0], a[1][0]), (a[0][1], a[1][1])


def multiply(a: Mat, b: Mat) -> Mat:
    t = transpose(b)
    return apply(t, a[0]), apply(t, a[1])


def transport(a: Mat, cov: Mat) -> Mat:
    return multiply(multiply(a, cov), transpose(a))


def trace(a: Mat) -> F:
    return a[0][0] + a[1][1]


def spectral(basis: Mat, eigenvalues: Vec) -> Mat:
    return transport(basis, ((eigenvalues[0], ZERO), (ZERO, eigenvalues[1])))


def advance(mean: Vec, cov: Mat, response: Mat, frame: Frame) -> tuple[Vec, Mat, Mat]:
    """Dense matrix prediction for precision eigenvalues 1 and 2."""
    k, basis, center = frame
    a = spectral(basis, (F(1, 2**k), F(1, 4**k)))
    stationary = spectral(basis, (ONE, F(1, 2)))
    old, moved = transport(a, cov), transport(a, stationary)
    noise = (sub(stationary[0], moved[0]), sub(stationary[1], moved[1]))
    return (
        add(center, apply(a, sub(mean, center))),
        (add(old[0], noise[0]), add(old[1], noise[1])),
        multiply(a, response),
    )


def atoms(v: F) -> tuple[tuple[F, F], ...]:
    """A centered two-point law with variance v, or a point mass at zero."""
    if not v:
        return ((ONE, ZERO),)
    return ((v / (1 + v), ONE), (1 / (1 + v), -v))


def innovations(variances: Vec) -> list[tuple[F, Vec]]:
    return [(p * q, (x, y)) for (p, x), (q, y) in product(*map(atoms, variances))]


def branch(paths: list[Path], frame: Frame) -> list[Path]:
    """Enumerate independent scalar innovations in each frame's own basis."""
    k, basis, center = frame
    draws = innovations((1 - F(1, 4**k), (1 - F(1, 16**k)) / 2))
    result = []
    for weight, start, end in paths:
        x, y = apply(transpose(basis), sub(end, center))
        for mass, (u, v) in draws:
            offset = apply(basis, (x / 2**k + u, y / 4**k + v))
            result.append(Path(weight * mass, start, add(center, offset)))
    return result


def check_paths(
    paths: list[Path], prior: Vec, initial_cov: Mat, mean: Vec, cov: Mat, response: Mat
) -> None:
    """Cross-check raw moments and the value of knowing the start exactly."""
    conditional: dict[Vec, tuple[F, Vec]] = {}
    if sum(w for w, _, _ in paths) != ONE:
        raise ArithmeticError("lost path mass")
    for w, start, end in paths:
        mass, total = conditional.get(start, (ZERO, ORIGIN))
        conditional[start] = mass + w, add(total, (w * end[0], w * end[1]))
    if any(sum(w * end[i] for w, _, end in paths) != mean[i] for i in range(2)):
        raise ArithmeticError("terminal mean")
    lag = multiply(initial_cov, transpose(response))
    for i, j in product(range(2), repeat=2):
        second = sum(w * z[i] * z[j] for w, _, z in paths)
        cross = sum(w * x[i] * z[j] for w, x, z in paths)
        if second - mean[i] * mean[j] != cov[i][j]:
            raise ArithmeticError("terminal covariance", i, j)
        if cross - prior[i] * mean[j] != lag[i][j]:
            raise ArithmeticError("lag covariance", i, j)
    for a in (mean, ORIGIN, (F(-2), F(3)), add(mean, (F(1, 8), F(-1, 4)))):
        risk = sum(w * dot(sub(z, a), sub(z, a)) for w, _, z in paths)
        if risk - trace(cov) != dot(sub(mean, a), sub(mean, a)):
            raise ArithmeticError("regret", a)
    informed = ZERO
    for w, x, z in paths:
        mass, total = conditional[x]
        diff = sub(z, (total[0] / mass, total[1] / mass))
        informed += w * dot(diff, diff)
    if trace(cov) - informed != trace(transport(response, initial_cov)):
        raise ArithmeticError("observation gain")


def check_mixture() -> None:
    """Two moment-matched clouds give an independent direct loss calculation."""
    # Finite innovation signs have the same first and second moments needed
    # for a quadratic loss. The first covariance is singular.
    clouds = (
        [(1 + z, z - 1) for z in (-ONE, ONE)],
        [(3 - z + a + b + c, 2 + z) for z, a, b, c in product((-ONE, ONE), repeat=4)],
    )
    for cloud, m, off in zip(
        clouds, ((ONE, -ONE), (3 * ONE, 2 * ONE)), (ONE, -ONE), strict=True
    ):
        if sum((dot(sub(x, m), (ONE, ZERO)) for x in cloud), ZERO) != ZERO:
            raise ArithmeticError("first coordinate")
        if sum((dot(sub(x, m), (ZERO, ONE)) for x in cloud), ZERO) != ZERO:
            raise ArithmeticError("second coordinate")
        if sum(((x[0] - m[0]) * (x[1] - m[1]) for x in cloud), ZERO) != off * len(
            cloud
        ):
            raise ArithmeticError("cross-covariance")
    for k in range(17):
        p = F(k, 16)
        mean = (1 + 2 * p, -1 + 3 * p)
        noise = 2 + 3 * p
        between = 13 * p * (1 - p)
        for action in (mean, (ONE, ZERO), ORIGIN, (F(-2, 3), F(11, 7))):
            direct = sum(
                (
                    w * dot(sub(x, action), sub(x, action)) / len(cloud)
                    for w, cloud in zip((1 - p, p), clouds, strict=True)
                    for x in cloud
                ),
                ZERO,
            )
            regret = dot(sub(action, mean), sub(action, mean))
            if direct != noise + between + regret:
                raise ArithmeticError("regime decomposition", p, action)
            if action == (ONE, ZERO) and k in (4, 12):
                expected = (F(83, 16), F(11, 2)) if k == 4 else (F(107, 16), F(21, 2))
                if (noise + between, direct) != expected:
                    raise ArithmeticError("mixture label swap", p)
    print("Regime forecasts: 17 beliefs, 68 direct risks, both mixture orientations")


def check() -> None:
    check_mixture()
    frames = (
        Frame(1, IDENTITY, (ONE, ZERO)),
        Frame(2, ROTATION, (F(-1), F(2))),
        Frame(0, ROTATION, (ONE, ONE)),
        Frame(3, IDENTITY, (ZERO, F(-1))),
    )
    # The two-interval example in gaussian-series.md has identity initial covariance.
    sample = advance(ORIGIN, IDENTITY, IDENTITY, frames[0])
    mean, cov, response = advance(*sample, frames[1])
    if (
        mean != (F(-197, 200), F(177, 100))
        or response != ((F(13, 200), F(9, 400)), (F(9, 200), F(73, 1600)))
        or trace(transport(response, IDENTITY)) != F(181, 20480)
    ):
        raise ArithmeticError("two-interval example")
    sample_paths = [Path(w, x, x) for w, x in innovations((ONE, ONE))]
    check_paths(
        branch(branch(sample_paths, frames[0]), frames[1]),
        ORIGIN,
        IDENTITY,
        mean,
        cov,
        response,
    )
    prior = (F(1, 3), F(-3, 4))
    checked = 1
    for variances in (ORIGIN, (F(3, 4), ZERO), (F(2), F(1, 3))):
        initial_cov = spectral(ROTATION, variances)
        mean, cov, response = prior, initial_cov, IDENTITY
        paths = []
        for mass, offset in innovations(variances):
            start = add(prior, apply(ROTATION, offset))
            paths.append(Path(mass, start, start))
        for n in range(len(frames) + 1):
            if n:
                frame = frames[n - 1]
                mean, cov, response = advance(mean, cov, response, frame)
                paths = branch(paths, frame)
            check_paths(paths, prior, initial_cov, mean, cov, response)
            if n == 2 and response == transpose(response):
                raise ArithmeticError("lost noncommuting test case")
            checked += 1
        state = prior, initial_cov, IDENTITY
        for frame in frames:
            state = advance(*state, Frame(frame.ticks, IDENTITY, ORIGIN))
        if state != advance(prior, initial_cov, IDENTITY, Frame(6, IDENTITY, ORIGIN)):
            raise ArithmeticError("homogeneous time collapse")
    print(f"Gaussian series: {checked} prefixes, {4 * checked} risks, 3 grid collapses")


if __name__ == "__main__":
    check()
