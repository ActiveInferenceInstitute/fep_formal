"""Exact discounted online-control checks. Python 3.9+, standard library only.

All variables are bits. A scalar is the probability of one. A kernel is
a pair of such probabilities indexed by input. Histories are chronological.
The forward calculation propagates physical state and full history. A
separate backward calculation visits only common nominal branches.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product

BITS = (0, 1)
ZERO, ONE, HALF = F(0), F(1), F(1, 2)
ID, FLIP = (ZERO, ONE), (ONE, ZERO)
ERASE, RESET = (ZERO, ZERO), (HALF, HALF)
NOISE = (F(1, 4), F(2, 3))
DISCOUNTS = (ZERO, HALF, F(7, 8), F(99, 100))
# For each action give transition, sensor and garbling.
SILENT = ((ERASE, ERASE, ID),) * 2
PARTIAL = ((ID, ID, ERASE), (ID, ID, ID))
MODELS = (
    SILENT,
    PARTIAL,
    ((ID, ID, ERASE), (RESET, ID, ID)),
    ((FLIP, NOISE, NOISE), (RESET, ID, NOISE)),
)


def law(t):
    return 1 - t, t


def predict(t, kernel):
    return (1 - t) * kernel[0] + t * kernel[1]


def stay(_):
    return ZERO


def switch(h):
    return ONE if h else ZERO


def fair(_):
    return HALF


def react(h):
    return F(3, 4) if sum(a + y for a, y in h) % 2 else F(1, 4)


def oppose(h):
    return 1 - react(h)


@cache
def decoder(model, prior, history, action, z):
    """Replay fine Bayes updates, then invert the last garbling at z."""
    p = prior
    for a, y in history:
        transition, sensor, _ = model[a]
        q = predict(p, transition)
        p = q * law(sensor[1])[y] / law(predict(q, sensor))[y]
    transition, sensor, garble = model[action]
    m = predict(predict(p, transition), sensor)
    r = law(predict(m, garble))[z]
    return (m * law(garble[1])[z] / r if r else m), not r


def forward(model, prior, policy, simulate, depth):
    """Track physical paths through the real sensor, including null outputs."""
    paths = {((), x): v for x, v in enumerate(law(prior)) if v}
    levels = [dict(paths)]
    null = ZERO
    for _ in range(depth):
        nxt = defaultdict(F)
        for (h, x), mass in paths.items():
            for a, s, y in product(BITS, repeat=3):
                t, k, g = model[a]
                flow = mass * law(policy(h))[a] * law(t[x])[s] * law(k[s])[y]
                if not flow:
                    continue
                if not simulate:
                    nxt[h + ((a, y),), s] += flow
                    continue
                for z, prob in enumerate(law(g[y])):
                    if prob:
                        reading, fallback = decoder(model, prior, h, a, z)
                        if fallback:
                            null += flow * prob
                        for u, r in enumerate(law(reading)):
                            if r:
                                nxt[h + ((a, u),), s] += flow * prob * r
        if sum(nxt.values()) != 1 or min(nxt.values()) < 0:
            raise ArithmeticError("incorrect path weights")
        paths = nxt
        levels.append(dict(paths))
    return levels, null


@cache
def local(p, action):
    """Compute the conditional TV charge directly from the nominal joint table."""
    t, k, g = action
    joint = {
        (s, y, z): sum(law(p)[x] * law(t[x])[s] for x in BITS)
        * law(k[s])[y]
        * law(g[y])[z]
        for s, y, z in product(BITS, repeat=3)
    }
    m = [sum(joint[s, y, z] for s, z in product(BITS, repeat=2)) for y in BITS]
    child = [sum(joint[1, y, z] for z in BITS) / m[y] if m[y] else None for y in BITS]
    c = ZERO
    for z in BITS:
        r = sum(joint[s, y, z] for s, y in product(BITS, repeat=2))
        if r:
            coarse = sum(joint[1, y, z] for y in BITS) / r
            c += sum(abs(joint[1, y, z] - coarse * m[y] * law(g[y])[z]) for y in BITS)
    return m, child, c


def backward(model, prior, original, revised, depth, h=()):
    """All prefix budgets and conservative local constants for this finite tree."""
    if depth == 0:
        return [ZERO], ONE, ZERO
    common = [min(law(original(h))[a], law(revised(h))[a]) for a in BITS]
    overlap = rho = sum(common)
    costs = [ZERO] + [1 - overlap] * depth
    total = worst = ZERO
    for a, weight in enumerate(common):
        if not weight:
            continue
        m, child, c = local(prior, model[a])
        total += weight * c
        future = [c] * depth
        for y in BITS:
            if m[y]:
                below, r, d = backward(
                    model, child[y], original, revised, depth - 1, h + ((a, y),)
                )
                rho, worst = min(rho, r), max(worst, d)
                for n, b in enumerate(below):
                    future[n] += m[y] * b
        for n, v in enumerate(future):
            costs[n + 1] += weight * min(ONE, v)
    return costs, rho, max(worst, total / overlap if overlap else ZERO)


def discounted(beta, values):
    return (1 - beta) * sum(beta**n * x for n, x in enumerate(values))


def discrepancy(p, q):
    """TV and a signed loss depending on current state, time and all actions/reports."""
    distance = gap = ZERO
    for h, x in p.keys() | q.keys():
        diff = p.get((h, x), 0) - q.get((h, x), 0)
        distance += abs(diff) / 2
        gap += diff * ((x + len(h) + sum(a + y for a, y in h)) % 2)
    return distance, gap


def grid(depth=4):
    counts = Counter()
    policies = (stay, switch, fair, react, oppose)
    for model, prior in product(MODELS, (ZERO, HALF, F(1, 3))):
        fine = {p: forward(model, prior, p, False, depth)[0] for p in policies}
        decoded = {q: forward(model, prior, q, True, depth) for q in policies}
        for p, q in product(policies, repeat=2):
            actual, visits = decoded[q]
            budgets, rho, c = backward(model, prior, p, q, depth)
            envelope = [ZERO]
            for _ in range(depth):
                envelope.append(min(ONE, 1 - rho + rho * (c + envelope[-1])))
            gaps, tvs = [], []
            for n, b in enumerate(budgets):
                tv, gap = discrepancy(fine[p][n], actual[n])
                if not abs(gap) <= tv <= b <= envelope[n] <= 1:
                    raise ArithmeticError("stage comparison", model, prior, n, tv, b)
                gaps.append(gap)
                tvs.append(tv)
            counts["trees"] += 1
            counts["null output visited"] += visits > 0
            for beta in DISCOUNTS:
                ceiling = min(beta, beta * (1 - rho + rho * c) / (1 - beta * rho))
                signed, variation, bound, scalar = (
                    discounted(beta, xs) for xs in (gaps, tvs, budgets, envelope)
                )
                if not abs(signed) <= variation <= bound <= scalar <= ceiling:
                    raise ArithmeticError("discounted comparison", beta, signed, bound)
                counts["discounted cases"] += 1
                counts["positive TV attained"] += 0 < variation == bound
                counts["strict budget slack"] += variation < bound
                for n in range(depth + 2):
                    if abs(signed - discounted(beta, gaps[:n])) > beta**n:
                        raise ArithmeticError("signed tail", beta, n)
                    if abs(signed) > discounted(beta, budgets[:n]) + beta**n:
                        raise ArithmeticError("truncation", beta, n)
                    counts["prefix comparisons"] += 1
    return dict(counts)


def clipped_values():
    """Exact scalar sums using the first time the cap binds."""
    strict = 0
    for rho, c, beta in product(
        (ZERO, F(1, 5), HALF, F(4, 5), ONE),
        (ZERO, F(1, 10), F(1, 3), HALF, ONE),
        DISCOUNTS,
    ):
        d = 1 - rho + rho * c
        upper = min(beta, beta * d / (1 - beta * rho))
        if not c:
            exact = beta * (1 - rho) / (1 - beta * rho)
        else:
            # Before clipping, E_n ≥ 1 − (1 − n c) rho**n.
            seq = [ZERO]
            while seq[-1] < 1:
                seq.append(min(ONE, d + rho * seq[-1]))
                if (len(seq) - 1) * c >= 1 and seq[-1] < 1:
                    raise ArithmeticError("cap unreachably late")
            k = len(seq) - 1
            exact = discounted(beta, seq[:-1]) + beta**k
            first = sum(rho**j for j in range(k - 1))
            weighted = sum((beta * rho) ** j for j in range(k - 1))
            if exact != beta * d * weighted + beta**k * (1 - d * first):
                raise ArithmeticError("scalar increments", beta, rho, c, k)
        if not ZERO <= exact <= upper:
            raise ArithmeticError("scalar upper bound", beta, rho, c)
        strict += exact < upper
    return strict


def witnesses():
    # All transitions erase the physical state. The event "no action one yet"
    # nevertheless remembers the entire action path.
    depth = 6
    for rho in (ZERO, F(1, 5), HALF, F(4, 5), ONE):

        def resample(_, r=rho):
            return 1 - r

        actual, _ = forward(SILENT, HALF, resample, True, depth)
        budgets, lower, c = backward(SILENT, HALF, stay, resample, depth)
        if (lower, c) != (rho, ZERO):
            raise ArithmeticError("unexpected reset constants")
        for n, joint in enumerate(actual):
            alive = sum(w for (h, _), w in joint.items() if all(a == 0 for a, _ in h))
            active = sum(w for (_, x), w in joint.items() if x)
            if (alive, active, budgets[n]) != (rho**n, ZERO if n else HALF, 1 - rho**n):
                raise ArithmeticError("physical reset with memory", rho, n)

        # Two-state Markov recursion on the event. The normalized remaining loss
        # from the failed state equals one. From the alive state it equals v.
        for beta in DISCOUNTS:
            v = beta * (1 - rho) / (1 - beta * rho)
            if v != beta * (rho * v + 1 - rho):
                raise ArithmeticError("memory recursion", beta, rho)
            partial = ZERO
            for n in range(81):
                # Tail after n terms has a surviving fraction rho**n.
                tail = beta**n * ((1 - rho**n) + rho**n * v)
                if n:
                    partial += (1 - beta) * beta ** (n - 1) * (1 - rho ** (n - 1))
                if v != partial + tail or not ZERO <= tail <= beta**n:
                    raise ArithmeticError("infinite series", beta, rho, n)
                if rho == 0 and n > 0 and tail != beta**n:
                    raise ArithmeticError("tail sharpness", beta, n)

    # One policy mismatch becomes permanent even for state-only loss if
    # each action writes its own constant state and controllers use memory.
    overwrite = ((ERASE, ERASE, ID), ((ONE, ONE), ERASE, ID))

    def repeat(initial):
        return lambda h: F(h[-1][0]) if h else initial

    base, _ = forward(overwrite, HALF, repeat(ZERO), False, depth)
    revised, _ = forward(overwrite, HALF, repeat(ONE), True, depth)
    forget, _ = forward(overwrite, HALF, lambda h: ZERO if h else ONE, True, depth)

    def state_cost(level):
        return sum(x * w for (_, x), w in level.items())

    for n in range(1, depth + 1):
        if (state_cost(base[n]), state_cost(revised[n]), state_cost(forget[n])) != (
            ZERO,
            ONE,
            F(n == 1),
        ):
            raise ArithmeticError("memory versus forgetting", n)

    # A nominally impossible second reading occurs with positive probability.
    _, visits = forward(PARTIAL, HALF, switch, True, 2)
    if visits != HALF:
        raise ArithmeticError("missing null-output fallback", visits)


if __name__ == "__main__":
    witnesses()
    if clipped_values() != 36:
        raise ArithmeticError("unexpected scalar coverage")
    print("100 scalar cases with 36 strict improvements from clipping.")
    totals = grid()
    if totals != {
        "trees": 300,
        "null output visited": 40,
        "discounted cases": 1200,
        "positive TV attained": 306,
        "strict budget slack": 516,
        "prefix comparisons": 7200,
    }:
        raise ArithmeticError("coverage changed", totals)
    print(totals)
    print(
        "Memory witness passed at 1620 exact truncations, plus overwrite and null cases."
    )
