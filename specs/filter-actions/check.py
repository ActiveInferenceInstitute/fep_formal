"""Exact finite witnesses for filtering, feedback and action certificates."""

from fractions import Fraction as F
from itertools import product

Row = tuple[F, ...]
Kernel = tuple[Row, ...]
Step = tuple[Kernel, Row]
ZERO, HALF, ONE = F(0), F(1, 2), F(1)


def tv(p: Row, q: Row) -> F:
    return sum((abs(x - y) for x, y in zip(p, q, strict=True)), ZERO) / 2


def condition(p: Row, likelihood: Row) -> tuple[F, Row | None]:
    weights = tuple(x * y for x, y in zip(p, likelihood, strict=True))
    z = sum(weights, ZERO)
    return z, tuple(x / z for x in weights) if z else None


def bayes_grid() -> None:
    """All ordered quarter-grid priors on three states and half-grid readings."""
    laws = [p for p in product((F(i, 4) for i in range(5)), repeat=3) if sum(p) == 1]
    valid = null = sharp = 0
    for p, q, likelihood in product(laws, laws, product((ZERO, HALF, ONE), repeat=3)):
        zp, left = condition(p, likelihood)
        zq, right = condition(q, likelihood)
        radius, peak = tv(p, q), max(likelihood)
        if abs(zp - zq) > (peak - min(likelihood)) * radius:
            raise ArithmeticError("evidence displacement", p, q, likelihood)
        if (left is None) != (zp == 0) or (right is None) != (zq == 0):
            raise ArithmeticError("null observation", p, q, likelihood)
        if left is None or right is None:
            null += 1
            continue
        valid += 1
        scaled = max(zp, zq) * tv(left, right)
        if scaled > peak * radius:
            raise ArithmeticError("posterior displacement", p, q, likelihood)
        if scaled == peak * radius and zp != zq and radius > 0:
            sharp += 1
    if (valid, null, sharp) != (4752, 1323, 1152):
        raise ArithmeticError("grid counts", valid, null, sharp)
    print(
        f"Bayes grid: {valid} valid, {null} null, {sharp} tight with unequal evidence"
    )


def path_weights(prior: Row, steps: list[Step]) -> Row:
    """Sum joint masses over hidden paths without intermediate normalization."""
    result = [ZERO] * len(prior)
    for path in product(range(len(prior)), repeat=len(steps) + 1):
        mass = prior[path[0]]
        for t, (kernel, likelihood) in enumerate(steps):
            mass *= kernel[path[t]][path[t + 1]] * likelihood[path[t + 1]]
        result[path[-1]] += mass
    return tuple(result)


def update(p: Row, kernel: Kernel, likelihood: Row) -> tuple[F, Row]:
    predicted = tuple(
        sum((x * y for x, y in zip(p, col, strict=True)), ZERO)
        for col in zip(*kernel, strict=True)
    )
    z, posterior = condition(predicted, likelihood)
    if posterior is None:
        raise ArithmeticError("impossible reading", p, kernel, likelihood)
    return z, posterior


def contraction(kernel: Kernel) -> F:
    return max(tv(u, v) for u, v in product(kernel, repeat=2))


def reset_kernel(d: F) -> Kernel:
    return ((d, ZERO, 1 - d), (ZERO, d, 1 - d), (ZERO, ZERO, ONE))


def rare_readings() -> None:
    """Every rare reading eliminates the common reset and restores distance one."""
    first, second = (ONE, ZERO, ZERO), (ZERO, ONE, ZERO)
    likelihood = (ONE, ONE, ZERO)
    for d in (HALF, F(1, 10), F(1, 100)):
        kernel = reset_kernel(d)
        if contraction(kernel) != d:
            raise ArithmeticError("reset contraction", d)
        p: Row = first
        q: Row = second
        for n in range(1, 7):
            zp, p = update(p, kernel, likelihood)
            zq, q = update(q, kernel, likelihood)
            if (zp, zq, tv(p, q)) != (d, d, ONE):
                raise ArithmeticError("sharp reset", d, n)
            for prior, law in ((first, p), (second, q)):
                if path_weights(prior, [(kernel, likelihood)] * n) != tuple(
                    d**n * x for x in law
                ):
                    raise ArithmeticError("rare path", d, n)
    print("Rare readings: 18 sharp prefixes, minimum path probability 1/10^12")


def bit(x: F) -> Row:
    return (1 - x, x)


def action(p: Row) -> int:
    """Guess the live state. A reset costs zero either way. Break ties toward zero."""
    return int(p[1] > p[0])


def regret(p: Row, q: Row) -> F:
    """Excess loss at p of following the action chosen at q."""
    return p[1 - action(q)] - p[1 - action(p)]


def amplification() -> None:
    """A positive sensor can reverse one decision even after a mixing transition."""
    kernel = (bit(F(1, 16)), bit(F(15, 16)))
    hit = bit(F(7, 8))
    p, q = bit(F(3, 56)), bit(F(5, 56))
    _, left = update(p, kernel, hit)
    _, right = update(q, kernel, hit)
    _, middle = update(bit(F(1, 14)), kernel, hit)
    if (left[1], middle[1], right[1]) != (F(49, 106), HALF, F(63, 118)):
        raise ArithmeticError("posterior crossing", left, middle, right)
    if (action(p), action(q), action(left), action(right)) != (0, 0, 0, 1):
        raise ArithmeticError("reversal")
    if not tv(left, right) == F(224, 3127) > 2 * tv(p, q):
        raise ArithmeticError("amplification", p, q)
    if (regret(left, right), regret(right, left)) != (F(4, 53), F(4, 59)):
        raise ArithmeticError("crossed decisions", left, right)
    print("Positive sensor: TV 1/28 to 224/3127, regrets 4/53 and 4/59")


def evidence_boundary() -> None:
    """Equality in the evidence test permits an impossible observation."""
    identity = (bit(ZERO), bit(ONE))
    p, q, hit = bit(F(1, 8)), bit(ZERO), bit(ONE)
    zp, left = update(p, identity, hit)
    slack = (max(hit) - min(hit)) * contraction(identity) * tv(p, q)
    if zp != slack or left != bit(ONE) or condition(q, hit) != (ZERO, None):
        raise ArithmeticError("evidence boundary", zp, slack)
    print("Evidence boundary: reference 1/8 equals slack, other evidence 0")


def noisy_reset() -> None:
    """Compare the reciprocal formula with filtering and whole-path enumeration."""
    d = HALF
    kernel = reset_kernel(d)
    for e in (F(3, 4), HALF, F(1, 4)):
        hit = (HALF, HALF, e / 2)
        ratio = e / d
        fixed = max(ZERO, (d - e) / (d * (1 - e)))
        starts = [F(1, 3), HALF, ONE]
        if d > e:
            starts.append(fixed)
        for x0 in starts:
            left, right = (x0, ZERO, 1 - x0), (ZERO, x0, 1 - x0)
            p: Row = left
            q: Row = right
            mass = ONE
            for n in range(1, 6):
                previous = tv(p, q)
                zp, p = update(p, kernel, hit)
                zq, q = update(q, kernel, hit)
                mass *= zp
                series = sum((ratio**i for i in range(n)), ZERO)
                x = 1 / (ratio**n / x0 + (1 - e) * series)
                if (tv(p, q), regret(p, q), regret(q, p)) != (x, x, x):
                    raise ArithmeticError("live mass", e, x0, n)
                if mass * regret(p, q) != x0 * (d / 2) ** n:
                    raise ArithmeticError("weighted hit path", e, x0, n)
                if x0 == fixed:
                    if x != fixed or zp != d / 2:
                        raise ArithmeticError("persistent signal", e, n)
                elif abs(x - fixed) >= abs(previous - fixed):
                    raise ArithmeticError("approach to fixed point", e, x0, n)
                for start, law in ((left, p), (right, q)):
                    weights = path_weights(start, [(kernel, hit)] * n)
                    if zp != zq or weights != tuple(mass * z for z in law):
                        raise ArithmeticError("noisy paths", e, x0, n)
    print("Noisy reset: 50 prefixes across three regimes, positive fixed point 2/3")


def all_words() -> None:
    """Sum unnormalized terminal risks over every word, including misses."""
    d = HALF
    kernel = reset_kernel(d)
    start = (F(1, 2), F(1, 6), F(1, 3))
    for e in (F(3, 4), HALF, F(1, 4)):
        columns = ((HALF, HALF, 1 - e / 2), (HALF, HALF, e / 2))
        for n in range(5):
            probability = cost = ZERO
            for word in product(columns, repeat=n):
                weights = path_weights(start, [(kernel, col) for col in word])
                probability += sum(weights)
                cost += abs(weights[0] - weights[1])
            if probability != ONE or cost != d**n * abs(start[0] - start[1]):
                raise ArithmeticError("mean excess", e, n, probability, cost)
    print("Mean excess: 93 complete observation words, horizons 0 through 4")


def feedback() -> None:
    """Certify each action before seeing the next reading using only the left filter."""
    kernels = ((bit(F(3, 8)), bit(HALF)), (bit(HALF), bit(F(5, 8))))
    sensors = (bit(F(1, 4)), bit(F(3, 4)))
    left, right = bit(F(3, 4)), bit(F(5, 8))
    largest = ZERO
    for observations in product(range(2), repeat=5):
        p, q = left, right
        # The certificate uses only the reference path and its initial radius.
        radius = F(1, 8)
        bound = tv(p, q)
        mass_p = mass_q = ONE
        steps: list[Step] = []
        choices = []
        for y in observations:
            a = action(p)
            choices.append(a)
            if abs(p[1] - p[0]) <= 2 * radius or a != action(q):
                raise ArithmeticError("action margin", observations, p, q, radius)
            kernel, likelihood = kernels[a], sensors[y]
            steps.append((kernel, likelihood))
            d, peak = contraction(kernel), max(likelihood)
            zp, p = update(p, kernel, likelihood)
            if zp <= (peak - min(likelihood)) * d * radius:
                raise ArithmeticError("evidence margin", observations, zp, radius)
            radius = min(ONE, d * peak * radius / zp)
            zq, q = update(q, kernel, likelihood)
            bound *= d * peak / max(zp, zq)
            if not tv(p, q) <= bound <= radius:
                raise ArithmeticError("suffix product", observations, p, q, bound)
            mass_p *= zp
            mass_q *= zq
        if choices != [1, *observations[:-1]] or action(p) != observations[-1]:
            raise ArithmeticError("feedback trace", observations, choices)
        if abs(p[1] - p[0]) <= 2 * radius or action(p) != action(q):
            raise ArithmeticError("terminal action", observations, p, q, radius)
        for start, law, mass in ((left, p, mass_p), (right, q, mass_q)):
            if path_weights(start, steps) != tuple(mass * x for x in law):
                raise ArithmeticError("joint path weights", observations, start)
        largest = max(largest, radius)
    if largest != F(243, 5333012):
        raise ArithmeticError("terminal radius", largest)
    print(
        f"Feedback: 32 five-reading paths certified, largest terminal radius {largest}"
    )


def tie() -> None:
    """Equality at the margin permits different actions, each with a constant kernel."""
    p, q = bit(F(5, 8)), bit(HALF)
    if abs(p[1] - p[0]) != 2 * tv(p, q) or action(p) == action(q):
        raise ArithmeticError("tie boundary")
    kernels = ((bit(ZERO),) * 2, (bit(ONE),) * 2)
    if any(contraction(k) for k in kernels):
        raise ArithmeticError("reset kernels")
    _, left = update(p, kernels[action(p)], bit(HALF))
    _, right = update(q, kernels[action(q)], bit(HALF))
    if tv(left, right) != 1:
        raise ArithmeticError("divergent feedback")
    print("Tie: separate actions give TV 1 despite both fixed-action coefficients 0")


if __name__ == "__main__":
    bayes_grid()
    rare_readings()
    noisy_reset()
    all_words()
    amplification()
    evidence_boundary()
    feedback()
    tie()
