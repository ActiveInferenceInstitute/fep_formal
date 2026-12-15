"""High precision audit of a one-step sensor with a priced, randomized decision rule.

No dependency outside Python's standard library. Check physical transition enumeration
against two KL decompositions, including deterministic policies and null action rows.
"""

import json
from decimal import Decimal as D
from decimal import getcontext
from functools import cache
from itertools import product

getcontext().prec = 70
ZERO, ONE, HALF = D(0), D(1), D("0.5")
h, ln3 = D(2).ln(), D(3).ln()
start = 4 * h
err = {}


def check(label, x):
    err[label] = max(err.get(label, ZERO), abs(x))
    if abs(x) > D("1e-58"):
        raise ArithmeticError((label, x))


@cache
def log(x):
    return x.ln()


def term(x, y):
    if x == 0:
        return ZERO
    assert 0 < y <= 1 and 0 < x <= 1
    return x * (log(x) - log(y))


def kl(x, y):
    return term(x, y) + term(1 - x, 1 - y)


def H(x):
    return -sum(a * log(a) if a else ZERO for a in (x, 1 - x))


@cache
def threshold(lam):
    # Compute without exponentiating a large positive number.
    r = (-h / lam).exp()
    s = (1 - r * r) / (1 + r * r)
    w = r / (1 + r)
    k = h + lam * log((1 + r * r) / 2)
    value = h / 2 + lam * log((1 + r) / 2)
    cutoff = ln3 + 2 * k
    assert ln3 < cutoff < start
    return s, w, k, value, cutoff


def physical(a, b):
    """a,b = probability of action 1 conditional on initial state 0,1."""
    state_action = ((HALF * (1 - a), HALF * a), (HALF * (1 - b), HALF * b))
    transition = ((0, 2), (2, 1))
    sensor = (ONE, ZERO, HALF)
    law = [ZERO] * 3
    mass = [ZERO] * 2
    for i, j in product(range(2), repeat=2):
        law[transition[i][j]] += state_action[i][j]
        mass[j] += state_action[i][j]
    p = sum(x * y for x, y in zip(law, sensor))
    amb = sum(x * H(y) for x, y in zip(law, sensor))
    info = sum(
        term(state_action[i][j], mass[j] / 2) for i, j in product(range(2), repeat=2)
    )
    z = mass[1]
    check("outcome", p - (D(".75") - z / 2))
    check("information", info - H(z) + (H(a) + H(b)) / 2)
    check("ambiguity", amb - h * (1 + a - b) / 2)
    return p, amb, info, z, state_action


@cache
def target(v):
    ideal = ONE / (1 + (-v).exp())
    q = min(D(".75"), max(D(".25"), ideal))
    return ideal, kl(q, ideal)


def inspect(a, b, v, lam):
    p, amb, info, z, sa = physical(a, b)
    s, w, _k, value, cutoff = threshold(lam)
    ideal, d0 = target(v)
    blind = d0 + h / 2
    raw = kl(p, ideal) + amb + lam * info
    diff = blind - raw
    conditional = sum(
        term(sa[i][j], (z if j else 1 - z) * (w if i != j else 1 - w))
        for i, j in product(range(2), repeat=2)
    )
    residual = kl(p, ideal) - d0
    check("neutral_bound_identity", diff - value + lam * conditional + residual)
    assert min(conditional, residual) > -D("1e-58")
    if v >= ln3:
        # A=1 changes ambiguity according to the posterior over the initial state.
        q = (1 + s) / 2
        price_loss = term(sa[1][1], z * q) + term(sa[0][1], z * (1 - q))
        other_loss = term(sa[0][0], (1 - z) / 2) + term(sa[1][0], (1 - z) / 2)
        first = z * (cutoff - v) / 2
        penalty = kl(p, D(".75")) + lam * (price_loss + other_loss)
        check("cutoff_identity", diff - first + penalty)
        assert penalty >= -D("1e-58")
        if v >= cutoff:
            assert diff <= D("1e-58") and (z == 0 or diff < 0)
    return diff


def proof_witness(lam, epsilon):
    s, _w, _k, _value, cutoff = threshold(lam)
    v = cutoff - epsilon
    assert v >= ln3
    C = D(4) / 3 + 2 * lam
    z = min(D(".25"), epsilon / (4 * C))
    score = inspect(z * (1 - s), z * (1 + s), v, lam)
    assert score >= z * epsilon / 4 > 0
    return score


def main():
    rows = []
    grid = [D(i) / 24 for i in range(25)]
    for lam in map(D, ["0.125", "0.25", "0.5", "1", "2", "4", "8", "32"]):
        s, w, k, value, cutoff = threshold(lam)
        queries = [
            -start,
            -ln3,
            -h,
            ZERO,
            h,
            ln3,
            ln3 + k,
            cutoff,
            cutoff + D(".01"),
            start,
        ]
        counts = []
        for v in queries:
            scores = [inspect(a, b, v, lam) for a, b in product(grid, repeat=2)]
            counts.append(
                {
                    "v": v,
                    "positive": sum(x > D("1e-58") for x in scores),
                    "grid_max": max(scores),
                }
            )
        check("neutral_attainment", inspect(w, 1 - w, ZERO, lam) - value)
        positives = [proof_witness(lam, k / (10**j)) for j in (0, 2, 5, 9, 15, 23)]
        for mix in grid:
            check(
                "blind_neutral",
                inspect(mix, mix, ZERO, lam) + kl(D(".75") - mix / 2, HALF),
            )
        if lam == 1:
            check("unit_cutoff", start - cutoff - log(D(256) / 75))
            check("unit_tilt", s - D(".6"))
            check("unit_error", w - ONE / 3)
        rows.append(
            {
                "price": lam,
                "tilt": s,
                "critical_logit": cutoff,
                "strict_infimum": start - cutoff,
                "neutral_gain": value,
                "neutral_error": w,
                "near_boundary": positives,
                "grid": counts,
            }
        )
    print(
        json.dumps(
            {
                "precision": getcontext().prec,
                "grid_cases": len(rows) * len(grid) ** 2 * len(queries),
                "strict_witnesses": len(rows) * len(positives),
                "max_abs_error": err,
                "prices": rows,
            },
            default=str,
            indent=2,
        )
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the arithmetic check without Python optimization")
    main()
