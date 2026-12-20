"""Check resolution design using fractions, high precision and physical rollouts.

The rational grid sets z = exp(x) directly. Decimal arithmetic is used for
transcendental quantities, including EFE and policy selection. The physical
example has an independently summed infinite return. Standard library only.
"""

import math
from collections import Counter, defaultdict
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from itertools import product

DISCOUNTS = (Q(0), Q(1, 100), Q(1, 3), Q(3, 4), Q(9, 10), 1 - Q(1, 10**12))
TINY = Q(1, 10**12)
TOL = D("1e-53")


def dec(q):
    return D(q.numerator) / D(q.denominator)


def close(x, y, label):
    if abs(x - y) > TOL:
        raise ArithmeticError(label, x, y)


def from_overlap(beta, charge, z):
    rho = 2 / (1 + z)
    return min(beta, beta * (1 - rho + rho * charge) / (1 - beta * rho))


def exact_grid(counts):
    """Check feasibility, clipping and the inverse without computing a log."""
    scales = (Q(0), TINY, Q(1, 3), 1 - TINY, Q(1), 1 + TINY, Q(7))
    targets = (Q(0), TINY, Q(1, 3), Q(1, 2), 1 - TINY)
    for b, eta in product(DISCOUNTS, scales):
        c = eta * (1 - b)
        last, previous = Q(1), from_overlap(b, c, Q(1))
        rate = max(Q(0), b * (1 - b - c) / (2 * (1 - b) ** 2))
        for k in (Q(0), TINY, Q(1, 9), Q(1), Q(11), 1 / TINY):
            z = 1 + 2 * k * (1 - b)
            value = from_overlap(b, c, z)
            if value != b * min(1, (k + eta) / (1 + k)):
                raise ArithmeticError("critical scaling", b, c, z)
            if not 0 <= value <= b or (value == b) != (b == 0 or c >= 1 - b):
                raise ArithmeticError("saturation", b, c, z)
            # This rational lower bound for log(z/last) tightens the secant test.
            if not 0 <= value - previous <= rate * 2 * (z - last) / (z + last):
                raise ArithmeticError("rate", b, c, z)
            if (value > previous) != (z > last and b > 0 and c < 1 - b):
                raise ArithmeticError("ordering", b, c, z)
            last, previous = z, value
            counts["rational points"] += 1
            if b == 0:
                continue
            for tau in [b * t for t in targets] + ([value] if value < b else []):
                slack = tau * (1 - b) - b * c
                feasible = c <= tau * (1 - b) / b
                z_max = 1 + 2 * slack / (b - tau)
                if (value <= tau) != (feasible and z <= z_max):
                    raise ArithmeticError("inverse", b, c, tau, z)
                if feasible and from_overlap(b, c, z_max) != tau:
                    raise ArithmeticError("boundary", b, c, tau, z_max)
                if (z_max == 1) != (c == tau * (1 - b) / b):
                    raise ArithmeticError("threshold")
                counts["inverse comparisons"] += 1


def certificate(b, c, x):
    # Multiply numerator and denominator by exp(-x) to avoid overflow.
    z = (-x).exp()
    return min(b, b * (1 - z + 2 * c * z) / (1 - z + 2 * (1 - b) * z))


def numerical_grid(counts):
    """Compare log1p and tanh against 80-digit arithmetic near the boundary."""
    for b, t, fraction, slope in product(
        DISCOUNTS[1:],
        (TINY, Q(1, 7), Q(1, 2), 1 - TINY),
        (Q(0), Q(1, 2), 1 - TINY, Q(1), 1 + TINY),
        (Q(0), TINY, Q(1), 1 / TINY),
    ):
        tau, c = b * t, (1 - b) * t * fraction
        slack = tau * (1 - b) - b * c
        counts["mesh designs"] += 1
        if slack < 0 or not slope:
            for diameter in (D(0), D(1), D("1e6")):
                value = certificate(dec(b), dec(c), dec(slope) * diameter)
                if (value <= dec(tau) + TOL) != (slack >= 0):
                    raise ArithmeticError("infeasible or zero slope", b, t, c)
            continue
        ratio = 2 * slack / (b - tau)
        x = (1 + dec(ratio)).ln()
        limit = x / dec(slope)
        stable = math.log1p(float(ratio)) / float(slope)
        if not math.isclose(stable, float(limit), rel_tol=2e-15):
            raise ArithmeticError("diameter", b, c, tau, limit)
        close(certificate(dec(b), dec(c), x), dec(tau), "target")
        if x > 0:
            low = certificate(dec(b), dec(c), x * D("0.99"))
            high = certificate(dec(b), dec(c), x * D("1.01"))
            if not low < dec(tau) < high:
                raise ArithmeticError("boundary crossing", b, tau, c, x)
        elif certificate(dec(b), dec(c), D("1e-12")) <= dec(tau):
            raise ArithmeticError("zero diameter only")
        counts["feasible boundaries"] += 1

    for beta, eta in product(DISCOUNTS, (Q(0), TINY, Q(1, 2), 1 - TINY, Q(1), Q(3))):
        b, c = dec(beta), dec((1 - beta) * eta)
        slope = max(D(0), b * (1 - b - c) / (2 * (1 - b) ** 2))
        h = D("1e-35")
        secant = (certificate(b, c, h) - certificate(b, c, D(0))) / h
        if abs(secant - slope) > D("1e-20") * (1 + slope):
            raise ArithmeticError("right derivative", b, c, secant, slope)
        for x in map(D, ("0", "1e-30", "1e-15", "0.1", "1", "40", "1000")):
            value = certificate(b, c, x)
            a = (c + x / 2) / (1 - b)
            if not b * a / (1 + a) - TOL <= value <= b * a + TOL:
                raise ArithmeticError("two-sided estimate", b, c, x)
            tv = math.tanh(float(x) / 2)
            num = tv + (1 - tv) * float(c)
            den = float(1 - beta) + float(beta) * tv
            stable = min(float(b), float(b) * num / den)
            if not math.isclose(stable, float(value), rel_tol=2e-15):
                raise ArithmeticError("stable evaluation", b, c, x, value, stable)
            counts["numeric points"] += 1


# Continuous observations have piecewise constant densities on four intervals
# of unequal lengths. Every partition below consists of unions of intervals.
WIDTH = tuple(map(D, (1, 2, 3, 5)))
PARTITIONS = (
    ((0, 1), (2, 3)),
    ((0,), (1, 2), (3,)),
    ((0,), (1,), (2,), (3,)),
)
PRIOR = ((4, 6, 0), (7, 3, 0), (5, 5, 0))
FORECAST = ((8, 2), (2, 8), (5, 5))


def norm(weights):
    return tuple(D(x) / sum(weights) for x in weights)


def masses(heights):
    return norm(tuple(w * h for w, h in zip(WIDTH, heights, strict=True)))


def lump(row, cells):
    return tuple(sum(row[i] for i in cell) for cell in cells)


def scores(k, pref, volume):
    """Full integral with the given volumes, or finite EFE with unit volumes."""
    out = []
    for row in FORECAST:
        w = norm(row)
        m = tuple(sum(w[j] * k[j][i] for j in range(2)) for i in range(len(pref)))
        pragmatic = -sum(m[i] * (q / volume[i]).ln() for i, q in enumerate(pref))
        info = sum(
            w[j] * a * (a / m[i]).ln() for j in range(2) for i, a in enumerate(k[j])
        )
        out.append((pragmatic - info, m))
    return out


def planning(gamma):
    k = (masses((8, 6, 7, 3)), masses((3, 4, 5, 8)))
    pref = masses((8, 7, 5, 6))
    fine = [v for v, _ in scores(k, pref, WIDTH)]
    policies = []
    worst_pref = worst_sensor = D(0)
    for cells, prior in zip(PARTITIONS, PRIOR, strict=True):

        def osc(row, cells=cells):
            logs = [(a / w).ln() for a, w in zip(row, WIDTH, strict=True)]
            return max(
                abs(logs[i] - logs[j])
                for cell in cells
                for i, j in product(cell, repeat=2)
            )

        def choose(values, prior=prior):
            return norm(
                tuple(
                    p * (-gamma * a).exp() for p, a in zip(prior, values, strict=True)
                )
            )

        u, v = osc(pref), max(map(osc, k))
        worst_pref = max(worst_pref, u)
        worst_sensor = max(worst_sensor, v)
        limit = u + 2 * v
        vol = lump(WIDTH, cells)
        kernel = [lump(row, cells) for row in k]
        raw = scores(kernel, lump(pref, cells), (D(1),) * len(vol))
        adjusted = [
            cost + sum(a * v.ln() for a, v in zip(m, vol, strict=True))
            for cost, m in raw
        ]
        if any(abs(x - y) > limit + TOL for x, y in zip(fine, adjusted, strict=True)):
            raise ArithmeticError("cell error")
        p, q = choose(fine), choose(adjusted)
        if len(cells) == 4 and gamma:
            raw_prob = choose([v for v, _ in raw])[0]
            if abs(raw_prob - p[0]) < D("1e-6"):
                raise ArithmeticError("missing raw volume bias")
        log_odds = (p[0] / p[1]).ln() - (q[0] / q[1]).ln()
        if abs(log_odds) > 2 * abs(gamma) * limit + TOL:
            raise ArithmeticError("log odds", gamma, cells)
        overlap = sum(min(a, b) for a, b in zip(p, q, strict=True))
        if p[2] or q[2] or overlap + TOL < 2 / (1 + (abs(gamma) * limit).exp()):
            raise ArithmeticError("policy support or overlap", p, q)
        policies.append((p[0], q[0], overlap))
    return policies, abs(gamma) * (worst_pref + 2 * worst_sensor)


def rollout(actions, erase):
    """Enumerate physical histories and check the geometric continuation law."""
    paths = {(): D(1)}
    mean = (actions[1] + actions[2]) / 2
    for n in range(1, 5):
        nxt = defaultdict(D)
        loss = D(0)
        for h, mass in paths.items():
            p = actions[0 if not h else 1 + h[-1][1]]
            for a, x in product(range(2), repeat=2):
                weight = mass * (1 - p if a else p) / 2
                erased = erase if a == 0 else D(0)
                for y in range(2):
                    # Retained observations copy x. An erasure decodes to a fair bit.
                    flow = weight * ((1 - erased) * (y == x) + erased / 2)
                    hist = h + ((a, y),)
                    nxt[hist] += flow
                    if y == x and all(i == 0 for i, _ in hist):
                        loss += flow
        close(sum(nxt.values()), D(1), "physical law")
        close(loss, actions[0] * mean ** (n - 1) * (1 - erase / 2), "geometric rollout")
        paths = nxt

    def value(b):
        return (1 - b) * b * actions[0] * (1 - erase / 2) / (1 - b * mean)

    return value


def integrated_grid(counts):
    for gamma in map(D, ("-2", "0", "0.05", "1", "3")):
        policies, x = planning(gamma)
        p, q, _ = zip(*policies, strict=True)
        fine = rollout(p, D(0))
        for erase in map(D, ("0", "0.01", "0.4", "1")):
            simulated = rollout(q, erase)
            c = max(min(a, b) * erase / (2 * o) for a, b, o in policies)
            for beta in DISCOUNTS:
                b = dec(beta)
                actual = abs(fine(b) - simulated(b))
                regional = certificate(b, c, x)
                uniform = certificate(b, erase / 2, x)
                if not actual <= regional + TOL or not regional <= uniform + TOL:
                    raise ArithmeticError("infinite bound", gamma, b, erase, actual)
                if not gamma and bool(erase and b) != (actual > TOL):
                    raise ArithmeticError("sensing-only discrepancy")
                if gamma and not erase and b and actual <= TOL:
                    raise ArithmeticError("planning-only discrepancy")
                if not gamma and erase == D("0.01") and b == D("0.9"):
                    close(actual, D(9) / 23000, "guide return")
                    close(regional, D("0.0315"), "guide regional bound")
                    close(uniform, D("0.045"), "guide uniform bound")
                counts["integrated returns"] += 1
                counts["regional improvement"] += regional + TOL < uniform


def guide_examples():
    b, c = D("0.9"), D("0.002")
    low = certificate(b, c, D("1.5") * D("0.005"))
    high = certificate(b, c, D("1.5") * D("0.0051"))
    limit = (D(2141) / 2125).ln() / D("1.5")
    close(certificate(b, c, D("1.5") * limit), D("0.05"), "guide design")
    if not low < D("0.05") < high:
        raise ArithmeticError("guide crossing")

    # Clipping each prefix can certify a target that the closed form misses.
    beta, charge = Q(9, 10), Q(1, 20)
    seq = [Q(0)]
    for _ in range(20):
        seq.append(min(1, charge + seq[-1]))
    clipped = (1 - beta) * sum(beta**n * x for n, x in enumerate(seq[:-1])) + beta**20
    if not clipped < Q(2, 5) < from_overlap(beta, charge, Q(1)):
        raise ArithmeticError("clipping example")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 80
        totals = Counter()
        exact_grid(totals)
        numerical_grid(totals)
        integrated_grid(totals)
        guide_examples()
        if totals != {
            "rational points": 252,
            "inverse comparisons": 1170,
            "mesh designs": 400,
            "feasible boundaries": 240,
            "numeric points": 252,
            "integrated returns": 120,
            "regional improvement": 45,
        }:
            raise ArithmeticError("unexpected coverage", totals)
        print(dict(totals))
