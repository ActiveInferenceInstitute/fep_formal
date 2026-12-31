"""Exact finite-prefix tests of Anytime.lean using joint HMM path masses."""

from fractions import Fraction as F
from itertools import product
from typing import NamedTuple

ZERO, HALF, ONE = F(0), F(1, 2), F(1)
DEPTH = 8
Prior = tuple[F, F, F]


class Node(NamedTuple):
    mass: F
    cost: F


Tree = dict[str, Node]


def reset_tree(d: F, e: F, prior: Prior) -> Tree:
    """Split [0,1) by predictive probabilities and compare with joint masses."""
    tree: Tree = {}

    def visit(word: str, joint: Prior, lo: F, hi: F) -> None:
        a, b, z = joint
        mass = a + b + z
        if mass <= 0 or hi - lo != mass:
            raise ArithmeticError("cylinder width", word, joint, lo, hi)
        tree[word] = Node(mass, abs(a / mass - b / mass))
        if len(word) == DEPTH:
            return
        # Predict the hit probability from the normalized live fraction.
        hit = (e + (1 - e) * d * ((a + b) / mass)) / 2
        split = lo + (hi - lo) * (1 - hit)
        # In the joint HMM keep the old reset mass and add newly reset paths.
        live_a, live_b = d * a / 2, d * b / 2
        reset = z + (1 - d) * (a + b)
        visit(word + "0", (live_a, live_b, reset * (1 - e / 2)), lo, split)
        visit(word + "1", (live_a, live_b, reset * e / 2), split, hi)

    visit("", prior, ZERO, ONE)
    return tree


def boundaries(tree: Tree, d: F, k: F, start: int) -> tuple[F, F]:
    """Charge first passages only, then recompute both events at full depth."""
    powers = [d**n for n in range(DEPTH + 1)]
    epsilon = k * powers[start]
    normalized = {w: v.cost / powers[len(w)] for w, v in tree.items()}
    initial = tree[""].cost
    crossed, late = set[str](), set[str]()
    moving_mass = late_mass = stopped = ZERO
    for word, (mass, cost) in tree.items():
        # Parents precede children. Propagate flags but charge each path once.
        parent = word[:-1]
        if parent in crossed:
            crossed.add(word)
        elif cost >= k * powers[len(word)]:
            crossed.add(word)
            moving_mass += mass
            stopped += mass * normalized[word]
        elif len(word) == DEPTH:
            stopped += mass * normalized[word]
        if parent in late:
            late.add(word)
        elif len(word) >= start and cost >= epsilon:
            late.add(word)
            late_mass += mass
        if word in late and word not in crossed:
            raise ArithmeticError("late event inclusion", word, start, epsilon)

    moving_leaves = late_leaves = ZERO
    for word, (mass, _) in tree.items():
        if len(word) != DEPTH:
            continue
        path = [word[:n] for n in range(DEPTH + 1)]
        if max(normalized[w] for w in path) >= k:
            moving_leaves += mass
        if max(tree[w].cost for w in path[start:]) >= epsilon:
            late_leaves += mass
    if (moving_leaves, late_leaves) != (moving_mass, late_mass):
        raise ArithmeticError("prefix vs leaf volumes", k, start)
    if moving_mass > initial / k or late_mass > powers[start] * initial / epsilon:
        raise ArithmeticError("maximal or late bound", k, start)
    # Both examples attain equality in the one-step conditional drift.
    if stopped != initial:
        raise ArithmeticError("stopped normalized expectation", k, stopped)
    return moving_mass, late_mass


def reset_checks() -> None:
    priors = (
        (F(2, 3), ZERO, F(1, 3)),
        (F(1, 8), F(5, 8), F(1, 4)),
        (HALF, HALF, ZERO),
    )
    tested = prefixes = 0
    for e, prior in product((F(1, 4), HALF, F(3, 4)), priors):
        tree = reset_tree(HALF, e, prior)
        prefixes += len(tree)
        for w, (mass, cost) in tree.items():
            if mass * cost != (HALF / 2) ** len(w) * tree[""].cost:
                raise ArithmeticError("weighted excess", e, prior, w)
        for start, epsilon in product((0, 1, 4, DEPTH), (F(1, 8), HALF, F(2, 3))):
            moving, late = boundaries(tree, HALF, epsilon / HALF**start, start)
            # At 1 and 01 the normalized cost is exactly 4/3. Only the
            # first cylinder can reach the fixed tolerance 2/3 after time 0.
            if (e, prior, start, epsilon) == (F(1, 4), priors[0], 1, F(2, 3)) and (
                moving < F(3, 8) or late != F(1, 4)
            ):
                raise ArithmeticError("inclusive thresholds", moving, late)
            tested += 1
        if e == F(1, 4) and prior == priors[0]:
            # Every finite all-hit cylinder has positive probability, yet its
            # normalized cost grows as (2/3) 2^n. No uniform prefactor works.
            for n in range(DEPTH + 1):
                if tree["1" * n] != Node(F(1, 4) ** n, F(2, 3)):
                    raise ArithmeticError("fixed hit posterior", n)
            # The gap starts above 4/9, drops below it at 0 and 01, and
            # reaches it again at 011. A late event must include re-entry.
            _, late = boundaries(tree, HALF, F(8, 9), 1)
            if not F(1, 4) + F(3, 128) <= late < 1:
                raise ArithmeticError("late recovery", late)
            tested += 1
    if prefixes != 9 * (2 ** (DEPTH + 1) - 1):
        raise ArithmeticError("incomplete tree", prefixes)
    print(f"Anytime: {prefixes} reset prefixes, {tested} paired boundary checks")


def sharp_process() -> None:
    """A fair bit keeps the unit cost alive on heads, else zero forever."""
    tree: Tree = {}
    for n in range(DEPTH + 1):
        for bits in product("01", repeat=n):
            tree["".join(bits)] = Node(HALF**n, F(int("0" not in bits)))
    # Both events occur exactly when the first three tosses are heads.
    if boundaries(tree, HALF, F(8), 3) != (F(1, 8), F(1, 8)):
        raise ArithmeticError("sharp maximal and late bounds")
    print("Anytime: both bounds attained at probability 1/8")


if __name__ == "__main__":
    reset_checks()
    sharp_process()
