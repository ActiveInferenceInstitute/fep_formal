"""Independent finite calculation for InformationMargins.lean (standard library)."""

from itertools import product
from math import fsum, isclose, log
from typing import TypeAlias

Law: TypeAlias = tuple[float, ...]
Kernel: TypeAlias = tuple[Law, ...]


def dot(p: Law, values: Law) -> float:
    return fsum(x * y for x, y in zip(p, values, strict=True))


def marginal(p: Law, k: Kernel) -> Law:
    return tuple(dot(p, col) for col in zip(*k, strict=True))


def tv(p: Law, q: Law) -> float:
    return fsum(abs(x - y) for x, y in zip(p, q, strict=True)) / 2


def cross_entropy(p: Law, ref: Law) -> float:
    if min(ref) <= 0:
        raise ValueError("The reference needs full support")
    return -dot(p, tuple(map(log, ref)))


def kl(p: Law, ref: Law) -> float:
    if min(ref) <= 0:
        raise ValueError("The reference needs full support")
    return fsum(x * log(x / y) for x, y in zip(p, ref, strict=True) if x)


def efe(q: Law, transition: Kernel, sensor: Kernel, pref: Law) -> float:
    """Compute information from the next-state/outcome joint, independently."""
    state = marginal(q, transition)
    y = marginal(state, sensor)
    information = fsum(
        state[i] * prob * log(prob / y[j])
        for i, row in enumerate(sensor)
        for j, prob in enumerate(row)
        if state[i] and prob
    )
    return cross_entropy(y, pref) - information


def tangent(
    p: Law, transition: Kernel, sensor: Kernel, pref: Law
) -> tuple[Law, Kernel, Law]:
    channel = tuple(marginal(row, sensor) for row in transition)
    base = marginal(p, channel)
    h = tuple(-fsum(x * log(x) for x in row if x) for row in sensor)
    t = tuple(
        cross_entropy(k, pref) - cross_entropy(k, base) + dot(row, h)
        for row, k in zip(transition, channel, strict=True)
    )
    return t, channel, base


def check() -> None:
    p: Law
    q: Law
    pref: Law
    ident = ((1.0, 0.0), (0.0, 1.0))
    reset = ((0.75, 0.25),) * 2
    uniform = (0.5, 0.5)
    d = kl(reset[0], uniform)
    for j in range(101):
        q = (j / 100, (100 - j) / 100)
        gap = efe(q, reset, ident, uniform) - efe(q, ident, ident, uniform)
        assert isclose(gap, d - kl(q, uniform), abs_tol=1e-12)
        if j in (25, 75):
            assert abs(gap) < 1e-12
        else:
            assert (gap > 0) == (25 < j < 75)
    assert d - 4 * 0.18**2 > 0 > d - 4 * 0.19**2
    # The theorem permits zero entries in a changed output law. It requires
    # positive baseline output masses even when the preferences are uniform.
    for p, pref in [((1.0, 0.0), uniform), (uniform, (1.0, 0.0))]:
        try:
            tangent(p, ident, ident, pref)
        except ValueError:
            continue
        raise AssertionError("missing support check")

    p = (0.1, 0.3, 0.6)
    kernels = (
        ((1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0)),
        ((0.4, 0.6, 0.0), (0.0, 0.1, 0.9), (0.5, 0.25, 0.25)),
        ((0.1, 0.7, 0.2),) * 3,
    )
    sensors = (((0.0, 1.0), (0.2, 0.8), (0.85, 0.15)), kernels[0])
    count = 0
    for a, b, sensor in product(kernels, kernels, sensors):
        pref = (0.25, 0.75) if len(sensor[0]) == 2 else (0.6, 0.1, 0.3)
        ta, ka, ma = tangent(p, a, sensor, pref)
        tb, kb, mb = tangent(p, b, sensor, pref)
        diff = tuple(y - x for x, y in zip(ta, tb, strict=True))
        widths = tuple(max(col) - min(col) for col in zip(*ka, strict=True))
        for i in range(21):
            for j in range(21 - i):
                q = (i / 20, j / 20, (20 - i - j) / 20)
                r = tv(p, q)
                gap = efe(q, b, sensor, pref) - efe(q, a, sensor, pref)
                qa = kl(marginal(q, ka), ma)
                qb = kl(marginal(q, kb), mb)
                assert isclose(gap, dot(q, diff) + qb - qa, abs_tol=1e-12)
                penalty = fsum(
                    (w * r) ** 2 / m for w, m in zip(widths, ma, strict=True)
                )
                assert qa <= penalty + 1e-12
                lower = max(
                    dot(p, tuple(min(z, c) for z in diff)) - (c - min(diff)) * r
                    for c in diff
                )
                assert lower - penalty <= gap + 1e-12
                count += 1
    print(f"Passed {count} comparisons, 101 binary beliefs and two support controls.")


if __name__ == "__main__":
    check()
