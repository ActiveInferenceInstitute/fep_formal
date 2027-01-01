"""Independent binary EFE planning checks. Probabilities are rational, logs float."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import fsum, log
from typing import NamedTuple

BITS = (0, 1)
# State-one probabilities after each action, followed by report-one probabilities.
TRANSITION = ((F(1, 10), F(4, 5)), (F(4, 5), F(1, 4)))
SENSOR = (F(1, 5), F(7, 8))
PREF = (F(9, 16), F(7, 16))
EPS = 1e-11


def bit(p: F) -> tuple[F, F]:
    return 1 - p, p


def check(x: float, lo: float, hi: float | None = None) -> None:
    if not lo - EPS <= x <= (lo if hi is None else hi) + EPS:
        raise ArithmeticError("outside interval", x, lo, hi)


class Step(NamedTuple):
    weights: tuple[F, F]
    beliefs: tuple[F, F]
    score: float


@cache
def step(p: F, a: int) -> Step:
    """Form the state-report joint, then use pragmatic cost minus information."""
    t = TRANSITION[a]
    x = bit((1 - p) * t[0] + p * t[1])
    joint = [[x[s] * bit(SENSOR[s])[y] for y in BITS] for s in BITS]
    z = (joint[0][0] + joint[1][0], joint[0][1] + joint[1][1])
    post = (joint[1][0] / z[0], joint[1][1] / z[1])
    pragmatic = -fsum(z[y] * log(PREF[y]) for y in BITS)
    info = fsum(
        joint[s][y] * log(joint[s][y] / (x[s] * z[y]))
        for s, y in product(BITS, repeat=2)
    )
    return Step(z, post, pragmatic - info)


@cache
def trees(p: F, n: int) -> tuple[float, ...]:
    """Enumerate every complete policy tree. Minimize only after enumeration."""
    if n == 0:
        return (0.0,)
    costs = []
    for a in BITS:
        z, post, g = step(p, a)
        for left, right in product(*(trees(b, n - 1) for b in post)):
            costs.append(g + z[0] * left + z[1] * right)
    return tuple(costs)


@cache
def brute(p: F, n: int, a: int) -> float:
    costs = trees(p, n)
    half = len(costs) // 2
    return min(costs[a * half : (a + 1) * half])


@cache
def combined(p: F, n: int, a: int) -> tuple[float, float, float]:
    """Combined tangent and the KL charge coefficient at the reference node."""
    z, post, _ = step(p, a)
    v = [min(trees(b, n - 1)) for b in post]
    channel = [step(F(s), a).weights for s in BITS]
    f = []
    for s in BITS:
        entropy = -fsum(
            bit(TRANSITION[a][s])[t] * u * log(u) for t in BITS for u in bit(SENSOR[t])
        )
        f.append(
            entropy + fsum(channel[s][y] * (log(z[y] / PREF[y]) + v[y]) for y in BITS)
        )
    k = fsum((channel[1][y] - channel[0][y]) ** 2 / z[y] for y in BITS)
    return f[0], f[1], k


class Interval(NamedTuple):
    lo: float
    hi: float


@cache
def envelope(p: F, q: F, n: int, r: F) -> tuple[Interval, ...]:
    """Reoptimize the lower and upper backups separately under changed weights."""
    if abs(p - q) > r:
        raise ArithmeticError("filter radius", p, q, r)
    if not n:
        return (Interval(0, 0),)
    bounds = []
    for a in BITS:
        z, x, g = step(p, a)
        w, u, h = step(q, a)
        v = [min(trees(b, n - 1)) for b in x]
        f0, f1, k = combined(p, n, a)
        drift = h - g + fsum((w[y] - z[y]) * v[y] for y in BITS)
        kl = fsum(w[y] * log(w[y] / z[y]) for y in BITS)
        check(drift, (q - p) * (f1 - f0) + kl)
        charge = abs(f1 - f0) * r
        check(drift, -charge, charge + k * r**2)
        d = abs(TRANSITION[a][0] - TRANSITION[a][1])
        lo = hi = brute(p, n, a)
        for y in BITS:
            peak = max(bit(l)[y] for l in SENSOR)
            radius = min(F(1), d * peak * r / z[y])
            child = envelope(x[y], u[y], n - 1, radius)
            lo += w[y] * (min(b.lo for b in child) - v[y])
            hi += w[y] * (min(b.hi for b in child) - v[y])
        bounds.append(Interval(lo - charge, hi + charge + k * r**2))
        check(brute(q, n, a), *bounds[-1])
    return tuple(bounds)


def planning() -> None:
    certified = [0, 0, 0]
    trials = changed = adaptive = 0
    for i, j, n in product(range(1, 16, 2), range(65), range(1, 4)):
        p, q = F(i, 16), F(j, 64)
        if p == q:
            continue
        trials += 1
        bounds = envelope(p, q, n, abs(p - q))
        a = min(BITS, key=lambda b: brute(p, n, b))
        optimum = min(trees(q, n))
        for b in BITS:
            check(brute(q, n, b) - optimum, 0, bounds[b].hi - min(x.lo for x in bounds))
        if bounds[a].hi + EPS < bounds[1 - a].lo:
            certified[n - 1] += 1
            check(brute(q, n, a), optimum)
        if brute(q, n, a) > optimum + EPS:
            changed += 1
        if n > 1:
            children = step(q, min(BITS, key=lambda b: brute(q, n, b))).beliefs
            gaps = [brute(x, n - 1, 0) - brute(x, n - 1, 1) for x in children]
            adaptive += int(min(gaps) < -EPS and max(gaps) > EPS)
    if (trials, certified, changed, adaptive) != (1536, [66, 12, 6], 748, 599):
        raise ArithmeticError("unexpected grid", trials, certified, changed, adaptive)
    print(
        f"{trials} comparisons, {certified} certified by horizon, {changed} reversals"
    )
    print(f"{adaptive} cases with different optimal actions after the two reports")


def horizon_switch() -> None:
    """The three-step certificate selects the one-step loser's action."""
    p, q = F(1, 16), F(65, 1024)
    one = envelope(p, q, 1, abs(q - p))
    three = envelope(p, q, 3, abs(q - p))
    if not (one[0].hi < one[1].lo and three[1].hi < three[0].lo):
        raise ArithmeticError("missing horizon reversal")
    for x in (p, q):
        if not (brute(x, 1, 0) < brute(x, 1, 1) and brute(x, 3, 1) < brute(x, 3, 0)):
            raise ArithmeticError("policy tree minimization", x)
    regret = brute(q, 3, 0) - brute(q, 3, 1)
    ceiling = three[0].hi - three[1].lo
    check(regret, 0, ceiling)
    print(f"Horizon reversal, regret {regret:.9f} within {ceiling:.9f}")


def cancellation() -> None:
    """Two exact flips, including altered laws with a null observation."""
    pref = (F(3, 4), F(1, 4))
    for i in range(101):
        q = bit(F(i, 100))
        direct = fsum(
            q[y] * (log(q[y] / pref[y]) - log(pref[1 - y])) for y in BITS if q[y]
        )
        kl = fsum(x * log(2 * x) for x in q if x)
        check(direct, log(F(8, 3)) + kl)
    print("101 local cancellation cases, including both point masses")


if __name__ == "__main__":
    cancellation()
    planning()
    horizon_switch()
