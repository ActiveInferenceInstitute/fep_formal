"""Check online replanning by exact enumeration of terminal state and history.

History is a chronological tuple of (action, fine or reconstructed report).
An action law is a function of that tuple only. The simulator's true state
law can differ from the nominal fine filter, including after an action with
zero probability under the original policy. Python 3.11+, standard library.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product

BITS = (0, 1)
HALF = F(1, 2)
FAIR = (HALF, HALF)
ZERO, ONE = (F(1), F(0)), (F(0), F(1))
ID, FLIP, ERASE, RESET = (ZERO, ONE), (ONE, ZERO), (ZERO, ZERO), (FAIR, FAIR)
LEFT = (F(3, 4), F(1, 4))
RIGHT = LEFT[::-1]
NOISY = (LEFT, FAIR)

# A model is indexed by action. Each entry is (transition, sensor, garbling).
PARTIAL = ((ID, ID, ERASE), (ID, ID, ID))
MODELS = (
    PARTIAL,
    ((ID, ID, ID), (FLIP, NOISY, FLIP)),
    ((ID, ID, ERASE), (RESET, NOISY, ID)),
    ((FLIP, NOISY, NOISY), (RESET, ID, NOISY)),
)


def tv(p, q):
    return sum(abs(x - y) for x, y in zip(p, q, strict=True)) / 2


def predict(p, kernel):
    return tuple(sum(p[x] * kernel[x][y] for x in BITS) for y in BITS)


def posterior(p, kernel, y):
    mass = [p[x] * kernel[x][y] for x in BITS]
    return tuple(v / sum(mass) for v in mass) if sum(mass) else p


@cache
def local(p, action):
    """One budget step under nominal beliefs, with posterior TV given y,z."""
    transition, sensor, garble = action
    q = predict(p, transition)
    m = predict(q, sensor)
    coarse = tuple(predict(row, garble) for row in sensor)
    children = tuple(posterior(q, sensor, y) for y in BITS)
    charge = sum(
        m[y] * garble[y][z] * tv(children[y], posterior(q, coarse, z))
        for y, z in product(BITS, repeat=2)
    )
    return m, children, charge


def budget(n, prior, model, original, revised, h=()):
    if not n:
        return F(0)
    p, q = original(h), revised(h)
    result = tv(p, q)
    for a in BITS:
        common = min(p[a], q[a])
        if common:
            m, children, charge = local(prior, model[a])
            future = sum(
                m[y]
                * budget(n - 1, children[y], model, original, revised, h + ((a, y),))
                for y in BITS
                if m[y]
            )
            result += common * min(1, charge + future)
    return result


@cache
def decoder(prior, model, h, a, z):
    """Replay the nominal filter without using the budget or policy weights."""
    p = prior
    for act, y in h:
        transition, sensor, _ = model[act]
        p = predict(p, transition)
        row = tuple(p[x] * sensor[x][y] for x in BITS)
        if not sum(row):
            raise ArithmeticError("reconstructed report outside nominal support", h)
        p = tuple(v / sum(row) for v in row)
    transition, sensor, garble = model[a]
    m = predict(predict(p, transition), sensor)
    joint = tuple(m[y] * garble[y][z] for y in BITS)
    n = sum(joint)
    return (tuple(v / n for v in joint) if n else m), not n


@cache
def propagate(n, prior, model, policy, simulate):
    """Forward mass propagation, summing out the physical sensor and visible z."""
    law = {((), x): prior[x] for x in BITS if prior[x]}
    null_visits = F(0)
    for _ in range(n):
        new = defaultdict(F)
        for (h, x), weight in law.items():
            actions = policy(h)
            for a, s, raw in product(BITS, repeat=3):
                transition, sensor, garble = model[a]
                mass = weight * actions[a] * transition[x][s] * sensor[s][raw]
                if not mass:
                    continue
                if not simulate:
                    new[h + ((a, raw),), s] += mass
                    continue
                for z in BITS:
                    visible = mass * garble[raw][z]
                    if not visible:
                        continue
                    reverse, null = decoder(prior, model, h, a, z)
                    if null:
                        null_visits += visible
                    for y in BITS:
                        if reverse[y]:
                            new[h + ((a, y),), s] += visible * reverse[y]
        law = dict(new)
        if sum(law.values()) != 1 or min(law.values()) < 0:
            raise ArithmeticError("path normalization", law)
    return law, null_visits


def check(n, prior, model, original, revised):
    fine, _ = propagate(n, prior, model, original, False)
    coarse, visits = propagate(n, prior, model, revised, True)
    distance = (
        sum(abs(fine.get(k, 0) - coarse.get(k, 0)) for k in fine.keys() | coarse.keys())
        / 2
    )
    bound = budget(n, prior, model, original, revised)
    if not 0 <= distance <= bound <= 1:
        raise ArithmeticError(
            "online bound", n, prior, model, original, revised, distance, bound
        )
    return distance, bound, visits


def stay(_):
    return ZERO


def switch(h):
    return ONE if h else ZERO


def fair(_):
    return FAIR


def respond(h):
    return LEFT if sum(a + y for a, y in h) % 2 == 0 else RIGHT


def oppose(h):
    return respond(h)[::-1]


def examples():
    # Both action mismatch and local information loss contribute at depth one.
    if check(1, FAIR, PARTIAL, respond, oppose) != (F(5, 8), F(5, 8), 0):
        raise ArithmeticError("joint equality")
    if check(1, FAIR, PARTIAL, oppose, respond) != (HALF, F(5, 8), 0):
        raise ArithmeticError("strict overlap bound")
    # Shared erased first reading, then disjoint actions. The cap reduces 3/2 to 1.
    if check(2, FAIR, PARTIAL, stay, switch) != (1, 1, HALF):
        raise ArithmeticError("clipping")

    # A cap outside the action sum would leave 3/4. Only action zero
    # incurs 1/2 at the root and 1 for disjoint second actions.
    def copy_report(h):
        return ID[h[-1][1]] if h else FAIR

    def change_after_erasure(h):
        if not h:
            return FAIR
        a, y = h[-1]
        return FLIP[y] if a == 0 else ID[y]

    if check(2, FAIR, PARTIAL, copy_report, change_after_erasure) != (
        HALF,
        HALF,
        F(1, 8),
    ):
        raise ArithmeticError("branchwise clipping")
    if check(2, FAIR, MODELS[2], switch, switch) != (0, HALF, 0):
        raise ArithmeticError("independent reset")
    if check(2, FAIR, PARTIAL, switch, switch) != (HALF, HALF, HALF):
        raise ArithmeticError("nominally null output")
    law, _ = propagate(2, FAIR, PARTIAL, switch, True)
    # Half the time the second real reading contradicts the nominal bit.
    # The fallback reproduces the first bit, leaving just four joint atoms.
    if law != {(((0, y), (1, y)), x): F(1, 4) for x, y in product(BITS, repeat=2)}:
        raise ArithmeticError("incorrect decoder fallback", law)


if __name__ == "__main__":
    examples()
    counts = Counter()
    policies = (stay, switch, fair, respond, oppose)
    for n, prior, model, original, revised in product(
        range(4), (ZERO, FAIR), MODELS, policies, policies
    ):
        distance, bound, visits = check(n, prior, model, original, revised)
        if model == MODELS[1] and original == revised and bound:
            raise ArithmeticError("decodable reports under identical policies")
        counts["cases"] += 1
        counts["zero budget"] += bound == 0
        counts["positive equality"] += 0 < distance == bound
        counts["positive slack"] += 0 < distance < bound
        counts["zero TV with positive budget"] += 0 == distance < bound
        counts["same policy"] += original == revised
        counts["nominally null output reached"] += visits > 0
    if counts != {
        "cases": 800,
        "zero budget": 268,
        "positive equality": 288,
        "positive slack": 242,
        "zero TV with positive budget": 2,
        "same policy": 160,
        "nominally null output reached": 40,
    }:
        raise ArithmeticError("unexpected grid", counts)
    print(dict(counts))
