"""Exhaust hard decisions and compare the exact joint masses of paired domains."""

from itertools import product

Table = tuple[tuple[int, ...], ...]
Rule = tuple[int, ...]
Counts = tuple[int, ...]
# Each joint cell has one state and two bits. The final index is 2*y + z.
CELLS = tuple((x, 2 * y + z) for x, y, z in product(range(2), repeat=3))
BINARY = ((0, 1), (1, 0))
ASYMMETRIC = ((0, 7, 2), (4, 0, 1))


def risk(counts: Counts, loss: Table, rule: Rule) -> int:
    return sum(n * loss[x][rule[r]] for n, (x, r) in zip(counts, CELLS, strict=True))


def policies(loss: Table) -> tuple[list[Rule], list[Rule]]:
    actions = range(len(loss[0]))
    coarse = [(a, a, b, b) for a, b in product(actions, repeat=2)]
    return coarse, list(product(actions, repeat=4))


def switch(counts: Counts, loss: Table, a: Rule, b: Rule) -> tuple[int, int]:
    signed = mass = 0
    for n, (x, r) in zip(counts, CELLS, strict=True):
        if a[r] != b[r]:
            signed += n * (loss[x][a[r]] - loss[x][b[r]])
            mass += abs(n)
    return signed, mass


def check(
    source: Counts, loss: Table, coarse: list[Rule], fine: list[Rule]
) -> tuple[bool, bool, bool]:
    # Exchange the state with the second report. This preserves total mass.
    target = tuple(source[4 * z + 2 * y + x] for x, y, z in product(range(2), repeat=3))
    assert sum(source) == sum(target) > 0
    delta = tuple(t - s for s, t in zip(source, target, strict=True))
    scale = max(max(row) - min(row) for row in loss)
    src = {rule: risk(source, loss, rule) for rule in fine}
    dst = {rule: risk(target, loss, rule) for rule in fine}
    a = min(coarse, key=src.__getitem__)
    b = min(fine, key=src.__getitem__)
    c = min(coarse, key=dst.__getitem__)
    d = min(fine, key=dst.__getitem__)
    old, new = src[a] - src[b], dst[c] - dst[d]
    assert min(old, new) >= 0
    assert old == switch(source, loss, a, b)[0]
    assert new == switch(target, loss, c, d)[0]
    harmful = False
    for u, v in product(coarse, fine):
        shift, mass = switch(delta, loss, u, v)
        assert shift == dst[u] - dst[v] - (src[u] - src[v])
        assert abs(shift) <= scale * mass
        harmful |= dst[u] < dst[v]
    left, lower = switch(delta, loss, c, b)
    right, upper = switch(delta, loss, a, d)
    assert -scale * lower <= left <= new - old <= right <= scale * upper
    assert 0 <= dst[b] - dst[d] <= scale * switch(delta, loss, b, d)[1]
    tight = new != old and (new - old in (-scale * lower, scale * upper))
    return old > 0, tight, harmful


def main() -> None:
    if not __debug__:
        raise RuntimeError("Assertions required")
    for loss, stop in ((BINARY, 3), (ASYMMETRIC, 2)):
        coarse, fine = policies(loss)
        cases = valuable = sharp = harm = 0
        for counts in product(range(stop), repeat=8):
            if sum(counts):
                value, tight, harmful = check(counts, loss, coarse, fine)
                cases += 1
                valuable += value
                sharp += tight
                harm += harmful
        assert cases == stop**8 - 1
        expected = (2592, 656, 6480) if loss == BINARY else (156, 0, 255)
        assert (valuable, sharp, harm) == expected
        switches = cases * len(coarse) * len(fine)
        print(
            f"{len(loss[0])} actions: {cases} pairs, {switches} switches, {valuable} positive increments, {sharp} sharp nonzero transfers, {harm} admit harm."
        )


if __name__ == "__main__":
    main()
