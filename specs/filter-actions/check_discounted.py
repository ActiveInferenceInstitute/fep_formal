"""Independent decimal checks for discounted EFE and a priced continuous gate."""

from decimal import Decimal as D
from decimal import localcontext
from functools import cache
from itertools import product

Pair = tuple[D, D]
BITS = (0, 1)
ZERO, ONE = D(0), D(1)
HALF = D("0.5")
BETA, PRICE, REFERENCE = D("0.9"), HALF, HALF
EPS = D("1e-58")
# P(next state = 1 | current state, executed mode).
TRANSITION = ((D("0.10"), D("0.95")), (D("0.40"), D("0.60")))


def pair(p: D) -> Pair:
    return ONE - p, p


def distance(v: Pair, w: Pair) -> D:
    return max(abs(v[0] - w[0]), abs(v[1] - w[1]))


def close(x: D, y: D) -> None:
    if abs(x - y) > EPS:
        raise ArithmeticError("decimal mismatch", x, y)


@cache
def stage(t: D) -> D:
    """The report identifies the next state. Check both forms of EFE in nats."""
    if not ZERO < t < ONE:
        raise ValueError("transition without full support")
    law = pair(t)
    for y, s in product(BITS, repeat=2):
        joint = law[s] * int(s == y)
        if joint / law[y] != int(s == y):
            raise ArithmeticError("posterior closure")
    pragmatic = -HALF.ln()
    information = -sum(p * p.ln() for p in law)
    kl = sum((p * (p / HALF).ln() for p in law), ZERO)
    close(pragmatic - information, kl)
    return kl


def tagged(v: Pair, s: int, u: D, c: D) -> D:
    """Sum four surviving (mode, report) branches and one absorbing branch."""
    mass = ONE - BETA
    loss = c * (u - REFERENCE) ** 2
    for mode, weight in enumerate(pair(u)):
        t = TRANSITION[s][mode]
        loss += weight * stage(t)
        for y, probability in enumerate(pair(t)):
            branch = BETA * weight * probability
            mass += branch
            loss += branch * v[y]
    close(mass, ONE)
    return loss


def evaluate(policy: Pair, c: D) -> Pair:
    """Solve the two linear equations for an arbitrary stationary gate."""
    g = []
    p = []
    for s, u in enumerate(policy):
        l, r = TRANSITION[s]
        g.append((1 - u) * stage(l) + u * stage(r) + c * (u - REFERENCE) ** 2)
        p.append((1 - u) * l + u * r)
    a, b = 1 - BETA * (1 - p[0]), -BETA * p[0]
    d, e = -BETA * (1 - p[1]), 1 - BETA * p[1]
    det = a * e - b * d
    v = ((g[0] * e - b * g[1]) / det, (a * g[1] - d * g[0]) / det)
    for s in BITS:
        close(v[s], tagged(v, s, policy[s], c))
    return v


def policy_iteration() -> tuple[Pair, Pair]:
    """Fit the quadratic from three survival-tree prices after each exact solve."""
    policy = (HALF, HALF)
    for _ in range(30):
        v = evaluate(policy, PRICE)
        choices = []
        for s in BITS:
            l, m, r = (tagged(v, s, u, PRICE) for u in (ZERO, HALF, ONE))
            curvature = 2 * (l + r - 2 * m)
            close(curvature, PRICE)
            vertex = (l - r + curvature) / (2 * curvature)
            choices.append(min(ONE, max(ZERO, vertex)))
        new = (choices[0], choices[1])
        if distance(policy, new) < EPS:
            return v, policy
        policy = new
    raise ArithmeticError("policy iteration did not converge")


def modes(v: Pair, s: int) -> Pair:
    def q(t: D) -> D:
        return stage(t) + BETA * (v[0] + t * (v[1] - v[0]))

    l, r = TRANSITION[s]
    return q(l), q(r)


def backup(v: Pair, continuous: bool) -> tuple[Pair, Pair]:
    """Value iteration via the analytic clip, or minimum over unpriced modes."""
    actions, values = [], []
    for s in BITS:
        l, r = modes(v, s)
        if continuous:
            u = min(ONE, max(ZERO, REFERENCE - (r - l) / (2 * PRICE)))
            cost = (1 - u) * l + u * r + PRICE * (u - REFERENCE) ** 2
        else:
            u, cost = D(int(r < l)), min(l, r)
        actions.append(u)
        values.append(cost)
    return (values[0], values[1]), (actions[0], actions[1])


def enumerate_policies(grid: tuple[D, ...], c: D) -> tuple[Pair, Pair]:
    """Require a single grid policy minimizing both starting-state risks."""
    rows = [(evaluate((u, w), c), (u, w)) for u, w in product(grid, repeat=2)]
    best = min(rows)
    if any(best[0][1] > v[1] + EPS for v, _ in rows):
        raise ArithmeticError("grid winner depends on the starting state")
    return best


def iterate(opt: Pair, policy: Pair, continuous: bool) -> None:
    v = (ZERO, ZERO)
    first, myopic = backup(v, continuous)
    two = backup(first, continuous)[1]
    if not myopic[0] < HALF < min(two[0], policy[0]):
        raise ArithmeticError("missing horizon reversal")
    certificate = None
    fmt = "gate" if continuous else "modes"
    for n in range(1300):
        nxt, act = backup(v, continuous)
        error = distance(v, opt)
        residual = distance(v, nxt) / (1 - BETA)
        tail = max(first) * BETA**n / (1 - BETA)
        if error > min(tail, residual) + EPS:
            raise ArithmeticError("fixed point bound", n)
        if continuous:
            if distance(act, policy) > BETA * error / PRICE + EPS:
                raise ArithmeticError("gate sensitivity", n)
            certified = act[0] - BETA * residual / PRICE > HALF
        else:
            certified = all(
                modes(v, s)[0] - modes(v, s)[1] > 2 * BETA * residual for s in BITS
            )
        if certified and certificate is None:
            certificate = n
            print(
                f"{fmt} first certificate after {n} backups, residual {distance(v, nxt):.12f}"
            )
            if continuous:
                print(
                    f"State 0 intensity lower bound {act[0] - BETA * residual / PRICE:.12f}"
                )
        if n < 50:
            for s in BITS:
                if continuous:
                    close(nxt[s], tagged(v, s, act[s], PRICE))
                else:
                    close(nxt[s], min(tagged(v, s, u, ZERO) for u in (ZERO, ONE)))
        v = nxt
    if certificate != (30 if continuous else 37) or distance(v, opt) > D("1e-55"):
        raise ArithmeticError("iteration failed", v, opt)
    print(
        f"{fmt} state 0 at horizons 1, 2, infinity: {myopic[0]:.12f}, {two[0]:.12f}, {policy[0]:.12f}"
    )
    print(f"{fmt} values: {opt[0]:.12f}, {opt[1]:.12f}")


def check() -> None:
    discrete, pure = enumerate_policies((ZERO, ONE), ZERO)
    if pure != (ONE, ONE):
        raise ArithmeticError("binary optimum", pure)
    iterate(discrete, pure, False)
    opt, policy = policy_iteration()
    iterate(opt, policy, True)
    grid = tuple(D(i) / 20 for i in range(21))
    coarse, controls = enumerate_policies(grid, PRICE)
    for s in BITS:
        if not -EPS <= coarse[s] - opt[s] <= PRICE / (4 * 20**2 * (1 - BETA)) + EPS:
            raise ArithmeticError("grid approximation", s)
    print(f"Gate optimum: {policy[0]:.12f}, {policy[1]:.12f}")
    print(
        f"Grid optimum: {controls[0]}, {controls[1]}, values {coarse[0]:.12f}, {coarse[1]:.12f}"
    )
    myopic = backup((ZERO, ZERO), True)[1]
    for name, fixed in (("myopic", myopic), ("reference", (HALF, HALF))):
        value = evaluate(fixed, PRICE)
        if any(value[s] <= opt[s] for s in BITS):
            raise ArithmeticError("unchanged control", name)
        print(f"Stationary {name} values: {value[0]:.12f}, {value[1]:.12f}")
    for u, w in product((ZERO, ONE), repeat=2):
        base, charged = evaluate((u, w), ZERO), evaluate((u, w), PRICE)
        for s in BITS:
            close(charged[s], base[s] + PRICE / (4 * (1 - BETA)))
    # Stress both saturation boundaries as well as the interior minimum.
    if backup((D(10), ZERO), True)[1] != (ONE, ONE) or backup((ZERO, D(10)), True)[
        1
    ] != (ZERO, ZERO):
        raise ArithmeticError("boundary controls")
    for v in (opt, (D(10), ZERO), (ZERO, D(10))):
        best, picked = backup(v, True)
        for s, u in product(BITS, grid):
            if tagged(v, s, u, PRICE) + EPS < best[s] + PRICE * (u - picked[s]) ** 2:
                raise ArithmeticError("quadratic gap", v, s, u)


if __name__ == "__main__":
    with localcontext() as context:
        context.prec = 70
        check()
