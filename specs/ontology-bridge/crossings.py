"""Bracket strict recognition reversals on one ray per reviewed experiment.

Run with python -m specs.ontology-bridge.crossings. Fix the posterior p,
grouping C and future penalties x, y. For the first maximizing point i,
q(t) = (1-t)p + t delta_i. A reversal means that d(t) lies strictly
between x and y, where d is the conditional KL lost by grouping.

A shared cell makes the conditional law at that cell differ from the
posterior conditional for every t > 0, hence d(t) > 0. Convexity of d
(by the log-sum inequality) gives d(s) <= (s/t)d(t) < d(t) for 0 < s < t.
Continuity on the supported segment then gives unique crossings. A ray
with zero maximum has no strict reversal. Bisection can be inconclusive,
including when a crossing falls exactly on a tick.
"""

from __future__ import annotations

import json
from collections.abc import Callable
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor

from fep_formal.methods.probes import _exact_push as push
from fep_formal.methods.probes import _exact_require as require
from fep_formal.methods.probes import _resolution_inputs as reconstruct

from .minima import Interval
from .recognition import profile, reversal
from .replay import reviewed_exchange

TICKS = 10**8
_UNITS = 10**24
_TERMS = 26
_Loss = Callable[[Q], tuple[Q, Q]]


def _bounded(value) -> bool:
    return (
        type(value) in (int, Q)
        and value > 0
        and max(value.numerator.bit_length(), value.denominator.bit_length()) <= 4096
    )


@lru_cache(maxsize=128)
def _series(m: Q) -> tuple[int, int]:
    """Enclose log(m) in integer units for 1 <= m <= 2.

    For z = (m-1)/(m+1) in (0, 1/3], the remaining positive terms of
    2 atanh(z) sum to strictly less than the first omitted term divided
    by 1-z², since every subsequent odd denominator is larger. At z=0
    both the partial sum and the remainder are exactly zero.
    """
    z = (m - 1) / (m + 1)
    square = z * z
    term = 2 * z
    lower = Q(0)
    for k in range(1, 2 * _TERMS, 2):
        lower += term / k
        term *= square
    upper = lower + term / ((2 * _TERMS + 1) * (1 - square))
    return floor(lower * _UNITS), ceil(upper * _UNITS)


def log_bounds(value: Q) -> tuple[Q, Q]:
    """Outward rational bounds in nats, with a bounded mantissa and exponent."""
    require(_bounded(value), "expected a bounded positive rational logarithm argument")
    x = Q(value)
    if x < 1:
        low, high = log_bounds(1 / x)
        return -high, -low
    shift = (x.numerator // x.denominator).bit_length() - 1
    m = x / (1 << shift)
    # Floor the mantissa on [1,2). Since log' <= 1 here, rounding costs
    # strictly less than one unit whenever there is a nonzero remainder.
    n, remainder = divmod(m.numerator * _UNITS, m.denominator)
    a, b = _series(Q(n, _UNITS))
    u, v = _series(Q(2))
    return Q(a + shift * u, _UNITS), Q(b + shift * v + bool(remainder), _UNITS)


def _loss(p, grouping, state: int, t: Q) -> tuple[Q, Q]:
    """Sum q_i C_iz log(R_q(i|z) / R_p(i|z)) over occupied pairs, in nats."""
    q = tuple((1 - t) * w + t * (i == state) for i, w in enumerate(p))
    base, actual = push(p, grouping), push(q, grouping)
    low = high = Q(0)
    for i, row in enumerate(grouping):
        for z, c in enumerate(row):
            if weight := q[i] * c:
                a, b = log_bounds(q[i] * base[z] / (p[i] * actual[z]))
                low += weight * a
                high += weight * b
    return low, high


def _bracket(band: Interval, scale: int, loss: _Loss) -> tuple[int, int] | None:
    """Locate an interior threshold only when each comparison is strict."""
    # The profile factors are exp(scale * penalty). Compare in nats.
    lower = log_bounds(band.lower)[0] / scale
    upper = log_bounds(band.upper)[1] / scale
    left, right = 0, TICKS
    while right - left > 1:
        mid = (left + right) // 2
        low, high = loss(Q(mid, TICKS))
        if high < lower:
            left = mid
        elif low > upper:
            right = mid
        else:
            return None
    return left, right


def _display(pair):
    return [f"{n // TICKS}.{n % TICKS:08d}" for n in pair]


def _interval(cap: Q, trial: Q, future: Interval, scale: int, loss: _Loss) -> dict:
    """Use the profile's common scale and a strictly increasing loss in nats.

    Endpoint tests compare exact factors. A non-singleton band touching
    an endpoint cannot certify whether the corresponding gap ties there.
    """
    require(type(scale) is int and 1 <= scale <= 120, "invalid profile scale")
    require(
        isinstance(future, Interval)
        and all(_bounded(x) for x in (cap, trial, *future)),
        "expected bounded rational penalty factors",
    )
    decision = reversal(cap, trial, future)
    if decision["status"] == "impossible":
        return {"status": "empty"}
    if decision["status"] == "unresolved":
        return {"status": "unresolved", "reason": "penalty order or reachability"}
    fixed = Interval(trial, trial)
    first, last = (fixed, future) if trial < future.lower else (future, fixed)
    if first.lower == 1 < first.upper or (
        last.lower <= cap <= last.upper and last.lower != last.upper
    ):
        return {"status": "unresolved", "reason": "endpoint tie uncertain"}
    start = (0, 0) if first.lower == 1 else _bracket(first, scale, loss)
    end = (TICKS, TICKS) if last.lower >= cap else _bracket(last, scale, loss)
    if start is None or end is None:
        return {"status": "unresolved", "reason": "inconclusive tick comparison"}
    if start[1] >= end[0]:
        return {"status": "unresolved", "reason": "brackets lack strict separation"}
    return {
        "status": "upper-included" if last.lower > cap else "open",
        "direction": decision["direction"],
        "start": _display(start),
        "end": _display(end),
        "width": _display((end[0] - start[1], end[1] - start[0])),
    }


def path(case: dict) -> dict:
    """Replay the case and select the first supported maximum by state index."""
    row = profile(case)
    model = reconstruct(case)
    evidence = sum(model.joint)
    p = tuple(w / evidence for w in model.joint)
    cells = model.grouping
    state = row["maximizing_states"][0]
    cap = Q(row["maximum_loss"])
    shared = [
        z
        for z, mass in enumerate(push(p, cells))
        if cells[state][z] and mass > p[state] * cells[state][z]
    ]
    require(p[state] > 0 and bool(shared) == (cap > 1), "inconsistent point maximum")
    trial = Q(row["trial_range"][1])
    future = Interval(*map(Q, row["minimum_range"]["right"]))

    def loss(t):
        return _loss(p, cells, state, t)

    return {
        "state": state,
        "shared_cells": shared,
        "scale": row["scale"],
        "maximum_loss": str(cap),
        "trial_penalty": str(trial),
        "minimum_penalty": list(map(str, future)),
        **_interval(cap, trial, future, row["scale"], loss),
    }


def report() -> dict:
    _, index, exchange = reviewed_exchange()
    return {
        "schema": "fep-formal/recognition-crossings/v1",
        "exchange_sha256": index["exchange_sha256"],
        "ticks": TICKS,
        "log_units_per_nat": _UNITS,
        "series_terms": _TERMS,
        "convention": {
            "ray": "(1-t) posterior + t point, first maximizing state, zero-based",
            "factors": "exp(scale * cost in nats), one scale per example",
            "gaps": "grouped minus fine GFE, each penalty minus recognition loss",
            "brackets": "start, end and width are enclosures in t. Equal bounds are exact.",
            "endpoints": "start is excluded. Only upper-included contains t = 1.",
            "unresolved": "the bounds or tick precision do not decide the interval",
        },
        "examples": {
            name: path(case) for name, case in sorted(exchange["examples"].items())
        },
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))
