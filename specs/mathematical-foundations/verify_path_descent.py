"""Numerical controls for PathDescent.lean using only Python's standard library."""

from math import exp, fsum, isclose, log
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


def main():
    examples()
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
    print("Passed path examples and 512 comparison checks")


if __name__ == "__main__":
    main()
