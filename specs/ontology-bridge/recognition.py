"""How far can changing only the recognition law move the comparison?

Run with python -m specs.ontology-bridge.recognition. The range is exact
over real recognition laws supported by the posterior. The future minimum
may have an enclosure. All reported factors are positive rationals.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction as Q

from fep_formal.methods.probes import _exact_channel as channel
from fep_formal.methods.probes import _exact_law as law
from fep_formal.methods.probes import _exact_push as push
from fep_formal.methods.probes import _exact_require as require
from fep_formal.methods.probes import _resolution_inputs as reconstruct

from .minima import Interval
from .replay import reviewed_exchange
from .thresholds import penalties


def reversal(cap: Q, trial: Q, future: Interval) -> dict:
    """Check for opposite strict signs at some attainable recognition loss.

    Choose an interior loss that works for the entire future enclosure.
    The witness is a factor for that loss. It need not have a rational
    preimage on the segment from the posterior to a point mass.
    """
    values = (cap, trial, *future)
    require(
        all(type(v) in (int, Q) for v in values), "expected rational penalty factors"
    )
    cap, trial, lo, hi = map(Q, values)
    require(cap >= 1 and trial >= 1 and 1 <= lo <= hi, "invalid penalty factors")
    if trial < lo and trial < cap:
        witness = (trial + min(lo, cap)) / 2
        direction = "trial-favors-grouping"
    elif hi < trial and hi < cap:
        witness = (hi + min(trial, cap)) / 2
        direction = "minimum-favors-grouping"
    else:
        impossible = cap <= min(trial, lo) or trial == lo == hi
        return {
            "status": "impossible" if impossible else "unresolved",
            "loss": None,
            "direction": None,
        }
    require(
        1 < witness < cap and (trial < witness < lo or hi < witness < trial),
        "reversal witness must lie strictly between the penalties",
    )
    return {"status": "possible", "loss": str(witness), "direction": direction}


def _events(joint, grouping):
    """State, cell, grouping probability and conditional state probability."""
    past = push(joint, grouping)
    # Normalizing the joint first gives the same reverse probabilities.
    return [
        (i, z, v, j * v / past[z])
        for i, (j, row) in enumerate(zip(joint, grouping, strict=True))
        if j
        for z, v in enumerate(row)
        if v
    ]


def _points(joint, events, scale):
    scores = [Q(1)] * len(joint)
    for i, _, v, reverse in events:
        scores[i] *= reverse ** -int(scale * v)
    return [scores[i] if j else None for i, j in enumerate(joint)]


def perfect(posterior: list[str], grouping: list[list[str]]) -> dict:
    """Perfect report and forecast equal to posterior. See perfect_iff.

    This test uses no future optimizer. Input masses are reduced rational
    strings as in the exchange. A failure gives a state whose point law
    makes the grouped minimum lower when preference equals the forecast.
    """
    p = law(posterior)
    require(isinstance(grouping, list) and bool(grouping), "missing grouping")
    cells = channel(grouping, len(p), len(law(grouping[0])))
    events = _events(p, cells)
    scale = math.lcm(
        *(w.denominator for i, _, v, r in events for w in (v, r, p[i] * v))
    )
    require(1 <= scale <= 120, "outside the perfect report power budget")
    point = _points(p, events, scale)
    entropies = [Q(1)] * len(cells[0])
    mean = Q(1)
    for i, z, v, r in events:
        entropies[z] *= r ** -int(scale * r)
        mean *= r ** -int(scale * p[i] * v)
    rows = [x if t else None for x, t in zip(entropies, push(p, cells), strict=True)]
    states_equal = all(x == mean for x in point if x is not None)
    cells_equal = all(x == mean for x in rows if x is not None)
    never_lower = states_equal and cells_equal
    largest = max(x for x in point if x is not None)
    require((largest == mean) == states_equal and largest >= mean, "inconsistent mean")
    return {
        "posterior": list(map(str, p)),
        "grouping": [list(map(str, row)) for row in cells],
        "scale": scale,
        "point_losses": [str(x) if x else None for x in point],
        "cell_entropies": [str(x) if x else None for x in rows],
        "conditional_entropy": str(mean),
        "constant_on_states": states_equal,
        "constant_on_cells": cells_equal,
        "grouped_minimum_never_lower": never_lower,
        "counterexample_state": None if never_lower else point.index(largest),
    }


def profile(case: dict) -> dict:
    """Vary observed recognition, retaining the evidence and every future input."""
    row = penalties(case)
    model = reconstruct(case)
    q, grouping = model.recognition, model.grouping
    events = _events(model.joint, grouping)
    actual = push(q, grouping)
    scale = math.lcm(
        row.scale,
        *(w.denominator for i, _, v, _ in events for w in (v, q[i] * v)),
    )
    require(1 <= scale <= 120, "outside the recognition power budget")
    power = scale // row.scale
    loss = row.observed**power
    trial = row.trial**power
    # Intersect the enclosure with futureLoss_nonneg. Its upper end has
    # already been checked against the occupied rows by penalties().
    future = Interval(max(Q(1), row.future.lower) ** power, row.future.upper**power)
    point = _points(model.joint, events, scale)
    average = entropy = Q(1)
    for i, z, v, r in events:
        if q[i]:
            weight = int(scale * q[i] * v)
            average *= r**-weight
            entropy *= (actual[z] / (q[i] * v)) ** weight
    cap = max(x for x in point if x is not None)
    require(
        1 <= loss <= average <= cap and loss * entropy == average,
        "recognition loss must equal mean point loss minus conditional entropy",
    )
    largest = [i for i, x in enumerate(point) if x == cap]
    supported = {i for i, w in enumerate(q) if w}
    determined = all(
        sum(bool(cells[i]) for i in supported) <= 1
        for cells in zip(*grouping, strict=True)
    )
    require(
        (entropy == 1) == determined
        and (loss == cap) == (determined and supported.issubset(largest)),
        "recognition endpoint criterion",
    )
    return {
        "scale": scale,
        "point_losses": [None if x is None else str(x) for x in point],
        "maximum_loss": str(cap),
        "maximizing_states": largest,
        "given": {
            "average_point_loss": str(average),
            "conditional_entropy": str(entropy),
            "loss": str(loss),
        },
        "trial_range": [str(trial / cap), str(trial)],
        "minimum_range": {
            "left": [str(future.lower / cap), str(future.upper / cap)],
            "right": [str(future.lower), str(future.upper)],
        },
        "strict_reversal": reversal(cap, trial, future),
    }


def witness(case: dict, recognition: list[str]) -> dict:
    """Certify a particular strict reversal by two absolute observed scores.

    The evidence cancels in the ratio. Multiplication by a past factor
    commutes with the separate future minimizations.
    """
    row = penalties(case)
    model = reconstruct(case)
    q = law(recognition)
    j = model.joint
    require(
        len(q) == len(j) and all(not u or v for u, v in zip(q, j, strict=True)),
        "invalid witness support",
    )
    qc = push(q, model.grouping)
    jc = push(j, model.grouping)
    scale = math.lcm(row.scale, *(v.denominator for v in q + qc))
    require(1 <= scale <= 120, "outside the witness power budget")

    def past(weights, joint):
        return math.prod(
            (u / v) ** int(scale * u) for u, v in zip(weights, joint, strict=True) if u
        )

    loss = past(q, j) / past(qc, jc)
    power = scale // row.scale
    fixed = row.trial**power / loss
    lo, hi = (x**power / loss for x in row.future)
    require(fixed < 1 < lo or hi < 1 < fixed, "witness must give opposite strict signs")
    return {
        "recognition": list(recognition),
        "scale": scale,
        "loss": str(loss),
        "trial_gap": str(fixed),
        "minimum_gap": [str(lo), str(hi)],
    }


def report() -> dict:
    _, index, exchange = reviewed_exchange()
    examples = exchange["examples"]
    profiles = {name: profile(case) for name, case in sorted(examples.items())}
    proposals = {
        "overlap-asymmetric": ["7/10", "1/15", "7/30"],
        "overlap-blind": ["3/4", "1/4"],
        "partition-mismatch": ["0", "3/5", "2/5"],
        "partition-posterior": ["0", "3/5", "2/5"],
        "partition-predictive": ["0", "3/5", "2/5"],
    }
    require(
        {k for k, v in profiles.items() if v["strict_reversal"]["status"] == "possible"}
        == proposals.keys(),
        "each possible reversal needs a checked recognition law",
    )
    return {
        "schema": "fep-formal/recognition-range/v1",
        "exchange_sha256": index["exchange_sha256"],
        "convention": {
            "quantity": "coarse minus fine conditional GFE for one policy and one future step",
            "factors": "exp(scale * cost in nats), using the scale of that example",
            "indices": "zero-based states, null point loss outside posterior support",
            "minimum_range": "each endpoint has its own outward enclosure",
            "reversal": "existence over real recognition laws, with fixed posterior and future",
        },
        "examples": profiles,
        "perfect_controls": {
            "one-cell": perfect(["1/3", "2/3"], [["1"], ["1"]]),
            "erasure": perfect(
                ["1/2", "1/2"], [["1/2", "0", "1/2"], ["0", "1/2", "1/2"]]
            ),
            "noisy-grouping": perfect(["1/2", "1/2"], [["3/4", "1/4"], ["1/4", "3/4"]]),
            "shared-state": perfect(
                ["1/4", "1/2", "1/4"], [["1", "0"], ["1/2", "1/2"], ["0", "1"]]
            ),
        },
        "rational_witnesses": {
            name: witness(examples[name], q) for name, q in proposals.items()
        },
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))
