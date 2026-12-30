"""Enclose two optimized GFE scores and compare them by rational inequalities.

Run with python -m specs.ontology-bridge.minima. For the Lean derivation
of the intervals and their signs, run the separate native exchange probe.
"""

from __future__ import annotations

import json
import math
from copy import deepcopy
from fractions import Fraction as Q
from typing import NamedTuple

from fep_formal.methods.probes import _exact_require as require
from fep_formal.methods.probes import _replay_case as replay_case
from fep_formal.methods.probes import _resolution_inputs as reconstruct

from .optimize import Problem, Witness, exponents, problem, products, solve
from .replay import reviewed_exchange

# Round outwards for compact, independently checkable Lean witnesses.
_GRID = 10**14


class Interval(NamedTuple):
    """Positive bounds on exp(D * value), including their endpoints."""

    lower: Q
    upper: Q

    def sign(self) -> str:
        require(0 < self.lower <= self.upper, "invalid exponential interval")
        if self.lower > 1:
            return "positive"
        if self.upper < 1:
            return "negative"
        if self.lower == self.upper == 1:
            return "zero"
        return "unresolved"


class Minimum(NamedTuple):
    task: Problem
    witness: Witness
    past_factor: Q
    interval: Interval


class Comparison(NamedTuple):
    scale: int
    fine: Minimum
    coarse: Minimum

    def gap(self) -> Interval:
        f, c = self.fine.interval, self.coarse.interval
        return Interval(c.lower / f.upper, c.upper / f.lower)


def _minimum(task: Problem, past: dict, scale: int) -> Minimum:
    witness = solve(task)
    d, values = products(task, witness.law)
    k = past["denominator"]
    require(scale % d == scale % k == 0, "incompatible exponents")
    v = Q(past["ratio"]) ** (scale // k)
    lo = v * min(values.values()) ** (scale // d)
    hi = v * max(values.values()) ** (scale // d)
    if lo != hi:
        lo = Q(math.floor(lo * _GRID), _GRID)
        hi = Q(math.ceil(hi * _GRID), _GRID)
    require(0 < lo <= hi, "unrepresentable minimum interval")
    return Minimum(task, witness, v, Interval(lo, hi))


def compare(case: dict) -> Comparison:
    """Keep recognition fixed. Permit independent future laws on the two faces."""
    replay_case(case)
    x = reconstruct(case)
    levels = ("fine", "coarse")
    tasks = [problem(x, level) for level in levels]
    scores = [case["costs"][level]["VFE"] for level in levels]
    scale = math.lcm(
        *(exponents(task.sensor)[0] for task in tasks),
        *(score["denominator"] for score in scores),
    )
    require(1 <= scale <= 64, "outside the minimum comparison budget")
    fine, coarse = (
        _minimum(task, score, scale) for task, score in zip(tasks, scores, strict=True)
    )
    return Comparison(scale, fine, coarse)


def recognition_control(source: dict) -> dict:
    """Relocate one quarter of the recognition mass inside the merged cell.

    The fine observed cost increases by log(2)/2. No future input changes.
    Check all five affected products independently against the new inputs.
    """
    replay_case(source)
    case = deepcopy(source)
    require(
        case["inputs"]["recognition"] == ["1/4", "1/4", "1/2"],
        "expected partition posterior",
    )
    case["inputs"]["recognition"] = ["1/2", "0", "1/2"]
    costs = case["costs"]
    costs["fine"]["VFE"] = {"ratio": "8", "denominator": 2}
    costs["components"]["observed_kl"] = {"ratio": "2", "denominator": 2}
    costs["coarse_minus_fine"]["VFE"] = {"ratio": "1/2", "denominator": 2}
    # exp(8 * log(2)/2) = 16. Coarse recognition is unchanged.
    for block, factor in (("fine", Q(16)), ("coarse_minus_fine", Q(1, 16))):
        product = costs[block]["GFE"]
        require(product["denominator"] == 8, "expected eighth powers")
        product["ratio"] = str(Q(product["ratio"]) * factor)
    replay_case(case)
    return case


def _summary(case: dict) -> dict:
    result = compare(case)
    gap = result.gap()

    def bounds(interval: Interval) -> dict:
        return {"lower": str(interval.lower), "upper": str(interval.upper)}

    return {
        "fixed_gap": case["costs"]["coarse_minus_fine"]["GFE"],
        "scale": result.scale,
        "fine": bounds(result.fine.interval),
        "coarse": bounds(result.coarse.interval),
        "optimized_gap": {**bounds(gap), "sign": gap.sign()},
    }


def report() -> dict:
    _, index, exchange = reviewed_exchange()
    cases = exchange["examples"]
    control = recognition_control(cases["partition-posterior"])
    return {
        "schema": "fep-formal/conditional-gfe-minima/v1",
        "exchange_sha256": index["exchange_sha256"],
        "convention": {
            "quantity": "coarse minus fine conditional GFE, fixed past, one future step",
            "fixed_gap": "log(ratio)/denominator for the given cell law and its lift",
            "intervals": "[log(lower)/scale, log(upper)/scale] in nats after separate minimization",
        },
        "examples": {k: _summary(case) for k, case in sorted(cases.items())},
        "additional_control": {
            "source": "partition-posterior",
            "recognition": control["inputs"]["recognition"],
            **_summary(control),
        },
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))
