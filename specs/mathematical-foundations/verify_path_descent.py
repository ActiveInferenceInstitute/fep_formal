"""Numerical controls for PathDescent.lean and ReportGrouping.lean using only Python's standard library."""

from math import exp, fsum, isclose, log, sqrt
from random import Random


def dot(x, y):
    return fsum(a * b for a, b in zip(x, y, strict=True))


def close(x, y):
    if not isclose(x, y, rel_tol=1e-11, abs_tol=1e-12):
        raise AssertionError((x, y))


def law(weights):
    weights = tuple(weights)
    return tuple(t / fsum(weights) for t in weights)


def kl(p, q):
    return fsum(x * log(x / y) for x, y in zip(p, q, strict=True) if x)


def entropy(p):
    return -fsum(x * log(x) for x in p if x)


def predict(b, kernel):
    return tuple(dot(b, column) for column in zip(*kernel, strict=True))


def cost(b, r, blocks):
    return kl(b, r) + fsum(
        weight * (kl(predict(b, kernel), c) + dot(b, map(entropy, kernel)))
        for weight, kernel, c in blocks
    )


def score(z, r, blocks):
    d = [log(x / y) for x, y in zip(z, r, strict=True)]
    for weight, kernel, c in blocks:
        ratio = [log(x / y) for x, y in zip(predict(z, kernel), c, strict=True)]
        for k, row in enumerate(kernel):
            d[k] += weight * (dot(row, ratio) + entropy(row))
    return d


def tilt(z, d, step):
    return law(x * exp(-step * g) for x, g in zip(z, d, strict=True))


def check_control(b, z, r, blocks):
    total = fsum(p for p, _, _ in blocks)
    d = score(z, r, blocks)
    w = tilt(z, d, 1 / (1 + total))
    reports = fsum(p * kl(predict(b, a), predict(z, a)) for p, a, _ in blocks)
    close(cost(b, r, blocks), dot(b, d) + kl(b, z) + reports)
    for v in b, z:
        lhs = cost(w, r, blocks) - cost(v, r, blocks) + (1 + total) * kl(v, w)
        if lhs > total * kl(v, z) + 1e-12:
            raise AssertionError((v, z, lhs))
    if reports > total * kl(b, z) + 1e-12:
        raise AssertionError(reports)


def examples():
    fair, start = (0.5, 0.5), (0.8, 0.2)
    read = ((1, 0), (0, 1))
    early, late = (1, read, (0.9, 0.1)), (1, read, (0.1, 0.9))
    for blocks, expected in [([early], 0.75), ([late], 0.25), ([early, late], 0.5)]:
        s = score(start, fair, blocks)
        close(tilt(start, s, 1 / (1 + len(blocks)))[0], expected)
    triple = [(1, read, fair)] * 3
    for z, expected in [(start, 0.2), (start[::-1], 0.8)]:
        s = score(z, fair, triple)
        close(tilt(z, s, 0.5)[0], expected)
        close(tilt(z, s, 0.25)[0], 0.5)
    close(tilt(start, score(start, fair, []), 1)[0], 0.5)
    # Restrict identical reports to the only reachable transcripts, 00 and 11.
    # The original uniform product assigns half its mass to these transcripts.
    separate = cost(fair, fair, [(1, read, fair)] * 2)
    joint = cost(fair, fair, [(1, read, fair)]) + log(2)
    close(separate - joint, -log(2))
    # Joint parity identifies the path while neither marginal is informative.
    parity = ((0.5, 0, 0, 0.5), (0, 0.5, 0.5, 0))
    separate = cost(fair, fair, [(1, (fair, fair), fair)] * 2)
    joint = cost(fair, fair, [(1, parity, (0.25,) * 4)])
    close(separate - joint, log(2))


def grouping_controls():
    """Compare block costs, sparse information, and the preference correction."""
    rng = Random(143)

    def positive(k):
        return law(rng.uniform(0.01, 1) for _ in range(k))

    def marginals(p):
        return (fsum(p[:3]), fsum(p[3:])), tuple(p[i] + p[i + 3] for i in range(3))

    def product(c, d):
        return tuple(y * z for y in c for z in d)

    def information(p):
        return kl(p, product(*marginals(p)))

    for i in range(256):
        rows = tuple(law((1, *(rng.randrange(3) for _ in range(5)))) for _ in range(4))
        by_y, by_z = zip(*(marginals(row) for row in rows), strict=True)
        c, d, e = positive(2), positive(3), positive(6)
        b = positive(4) if i % 2 else (1, 0, 0, 0)
        r = positive(4)
        p = predict(b, rows)
        separate = cost(b, r, [(1, by_y, c), (1, by_z, d)])
        base_gap = separate - cost(b, r, [(1, rows, product(c, d))])
        gap = separate - cost(b, r, [(1, rows, e)])
        close(base_gap, dot(b, map(information, rows)) - information(p))
        ratios = [log(x / y) for x, y in zip(e, product(c, d), strict=True)]
        close(gap - base_gap, dot(p, ratios))
        used = [v for mass, v in zip(p, ratios, strict=True) if mass]
        if not min(used) - 1e-12 <= gap - base_gap <= max(used) + 1e-12:
            raise AssertionError("preference correction left the occupied range")


def parity_controls():
    """Solve the binary example and check its entire cost curve, including endpoints."""
    fair = (0.5, 0.5)
    parity = ((0.5, 0, 0, 0.5), (0, 0.5, 0.5, 0))
    separate = [(1, (fair, fair), fair)] * 2
    for delta in (0.01, 0.5 - sqrt(3) / 4, 0.1, 0.5, 0.99):
        agree = (1 - delta) / 2
        joint = [(1, parity, (agree, delta / 2, delta / 2, agree))]
        best = law((sqrt(1 - delta), sqrt(delta)))
        fair_gap = cost(fair, fair, separate) - cost(fair, fair, joint)
        best_gap = cost(best, fair, separate) - cost(best, fair, joint)
        gain = cost(fair, fair, separate) - cost(best, fair, joint)
        close(fair_gap, 0.5 * log(16 * delta * (1 - delta)))
        close(gain, log(1 + 2 * sqrt(delta * (1 - delta))))
        if not fair_gap - 1e-12 <= gain <= best_gap + 1e-12:
            raise AssertionError("gap does not bracket the optimized difference")
        if delta == 0.01 and not fair_gap < 0 < gain:
            raise AssertionError("expected a ranking reversal")
        for i in range(101):
            b = i / 100, 1 - i / 100
            close(cost(b, fair, joint) - cost(best, fair, joint), 2 * kl(b, best))
            close(cost(b, fair, separate) - cost(fair, fair, separate), kl(b, fair))


def main():
    examples()
    grouping_controls()
    parity_controls()
    rng = Random(895)
    for n in range(2, 10):

        def positive(m):
            return law(rng.uniform(0.01, 1.0) for _ in range(m))

        for _ in range(32):
            # Heterogeneous alphabets, a sparse readout and boundary comparator.
            sparse = tuple((k % 2, 1 - k % 2) for k in range(n))
            blocks = [
                (1, sparse, positive(2)),
                (rng.random(), [positive(3) for _ in range(n)], positive(3)),
                (2.5, [positive(4) for _ in range(n)], positive(4)),
            ]
            r, z = positive(n), positive(n)
            check_control(positive(n), z, r, blocks)
            check_control((1,) + (0,) * (n - 1), z, r, blocks)
    print("Passed 256 grouping checks and 505 parity comparisons")
    print("Passed path examples and 512 comparison checks")


if __name__ == "__main__":
    main()
