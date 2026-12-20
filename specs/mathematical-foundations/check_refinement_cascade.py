"""Exact certificates for uniform finite splits. Uses only the standard library."""

from fractions import Fraction
from functools import cache
from itertools import product


def require(condition):
    if not condition:
        raise ArithmeticError("refinement identity failed")


@cache
def trees(width, depth):
    """Each node copies once or splits into width equiprobable children."""
    if depth == 0:
        return ((),)
    smaller = trees(width, depth - 1)
    return tuple((t,) for t in smaller) + tuple(product(smaller, repeat=width))


def suffix(tree):
    """Return entropy in log-width units and the recursive sibling criterion."""
    if not tree:
        return Fraction(0), True
    children = [suffix(child) for child in tree]
    entropies = [h for h, _ in children]
    return (
        int(len(tree) > 1) + sum(entropies) / len(tree),
        all(ok for _, ok in children) and len(set(entropies)) == 1,
    )


def evaluate(tree, width, depth):
    # Each label carries its subtree, forecast mass and staged preference.
    states = [(tree, Fraction(1), Fraction(1))]
    normalizer = Fraction(1)
    for _ in range(depth):
        # exp(entropy) of a uniform row is its number of children.
        z = sum(len(row) * s for row, _, s in states)
        normalizer *= z
        states = [(child, p / len(row), s / z) for row, p, s in states for child in row]
    count = len(states)
    require(normalizer == count)
    require(sum(p for _, p, _ in states) == 1)
    require(all(not row and s * count == 1 for row, _, s in states))
    # Compute the independent direct entropy from the terminal masses.
    h = Fraction()
    for _, p, _ in states:
        factor = p
        while factor < 1:
            h += p
            factor *= width
        require(factor == 1)
    expected, balanced = suffix(tree)
    require(expected == h)
    # Multiply the gap by its denominator and exponentiate exactly.
    left = count**h.denominator
    right = width**h.numerator
    require((left == right) == balanced)
    require(right <= left <= right * width ** ((depth - 1) * h.denominator))
    return count, h, balanced


def spine(width, depth, k):
    """At first only the last child keeps splitting. Then its descendants all split."""
    live = frozen = ()
    for i in reversed(range(depth)):
        live = (live,) * width if i >= k else (frozen,) * (width - 1) + (live,)
        frozen = (frozen,)
    return live


def formula(width, depth, k):
    weight = Fraction(1, width**k)
    leaves = k * (width - 1) + width ** (depth - k)
    entropy = Fraction(width, width - 1) * (1 - weight) + (depth - k) * weight
    return leaves, entropy


def main():
    examined = balanced = families = 0
    for width, limit in ((2, 4), (3, 3), (4, 2)):
        for depth in range(1, limit + 1):
            for tree in trees(width, depth):
                _, _, exact = evaluate(tree, width, depth)
                examined += 1
                balanced += exact
        for depth in range(1, 8):
            for k in range(depth + 1):
                require(
                    evaluate(spine(width, depth, k), width, depth)[:2]
                    == formula(width, depth, k)
                )
                families += 1

    # The gap can disappear with a further stage.
    first = (((),), ((), ()))
    last = ((((), ()),), (((),), ((),)))
    require(evaluate(first, 2, 2) == (3, Fraction(3, 2), False))
    require(evaluate(last, 2, 3) == (4, Fraction(2), True))

    # Closed formulas handle trees too large to expand.
    for width in range(2, 10):
        k = 0
        for depth in range(1, 257):
            while width**k < depth:
                k += 1
            leaves, entropy = formula(width, depth, k)
            require(leaves >= width ** (depth - k))
            require(entropy <= 3)
    print(f"{examined} ordered trees, {balanced} balanced")
    print(f"{families} explicit spine trees, 2048 large-case bounds")
    print("Three-stage recovery of direct preference after a positive prefix gap")


if __name__ == "__main__":
    main()
