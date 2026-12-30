"""Compare optimized conditional GFE at a shared report distribution.

The certificates use positive rational powers. The two proposed laws are
the state tilts for one report reference. They need not minimize either
nonlinear objective. Run with python -m specs.ontology-bridge.reference.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction as Q
from typing import NamedTuple

from fep_formal.methods.probes import _exact_push as push
from fep_formal.methods.probes import _exact_require as require
from fep_formal.methods.probes import _RationalLaw as Law
from fep_formal.methods.probes import _replay_case as replay_case
from fep_formal.methods.probes import _resolution_inputs as reconstruct

from .optimize import Problem, problem, reference_products


class LogValue(NamedTuple):
    """The number log(ratio) / denominator in nats."""

    ratio: Q
    denominator: int

    def record(self) -> dict:
        return {"ratio": str(self.ratio), "denominator": self.denominator}


def _sum(terms: list[tuple[Q, Q]]) -> LogValue:
    """Clear denominators of a small rational linear combination of logs."""
    scale = 1
    for weight, base in terms:
        require(base > 0, "nonpositive logarithm")
        scale = math.lcm(scale, weight.denominator)
        require(scale <= 10_000, "reference exponent budget exceeded")
    product = Q(1)
    remaining = 12_000
    for weight, base in terms:
        exponent = int(weight * scale)
        remaining -= abs(exponent) * max(
            base.numerator.bit_length(), base.denominator.bit_length()
        )
        require(remaining >= 0, "reference product budget exceeded")
        product *= base**exponent
    return LogValue(product, scale)


class ReferenceBound(NamedTuple):
    """A lower bound and the nonnegative error on its upper endpoint."""

    reference: Law
    tilt: Law
    output: Law
    cost: LogValue
    residual: LogValue

    def record(self) -> dict:
        return {
            "reference": list(map(str, self.reference)),
            "tilt": list(map(str, self.tilt)),
            "output": list(map(str, self.output)),
            "cost": self.cost.record(),
            "residual": self.residual.record(),
        }


def certify(task: Problem, reference: Law, tilt: Law) -> ReferenceBound:
    """Check the equalizer and retain the report KL even when it is positive."""
    scale, values = reference_products(task, tilt, reference)
    require(len(set(values.values())) == 1, "unequal row costs at the reference")
    cost = LogValue(next(iter(values.values())), scale)
    output = push(tilt, task.sensor)
    residual = _sum([(w, w / v) for w, v in zip(output, reference, strict=True) if w])
    require(residual.ratio >= 1, "negative report KL")
    return ReferenceBound(reference, tilt, output, cost, residual)


class ReferenceComparison(NamedTuple):
    fine: ReferenceBound
    coarse: ReferenceBound
    lower: LogValue
    upper: LogValue

    def record(self) -> dict:
        return {name: obj.record() for name, obj in self._asdict().items()}


def endpoint_terms(
    case: dict, fine: ReferenceBound, coarse: ReferenceBound, *, lower: bool
):
    """The lower endpoint subtracts the fine residual. The upper adds the coarse."""

    def past(level):
        value = case["costs"][level]["VFE"]
        return LogValue(Q(value["ratio"]), value["denominator"])

    return [
        (Q(sign, value.denominator), value.ratio)
        for sign, value in (
            (1, past("coarse")),
            (-1, past("fine")),
            (1, coarse.cost),
            (-1, fine.cost),
            (-1, fine.residual) if lower else (1, coarse.residual),
        )
    ]


def compare(
    case: dict, reference: Law, fine_tilt: Law, cell_tilt: Law
) -> ReferenceComparison:
    """Bound the difference of independent minima without solving either problem."""
    replay_case(case)
    x = reconstruct(case)
    fine = certify(problem(x, "fine"), reference, fine_tilt)
    coarse = certify(problem(x, "coarse"), reference, cell_tilt)
    lower = _sum(endpoint_terms(case, fine, coarse, lower=True))
    upper = _sum(endpoint_terms(case, fine, coarse, lower=False))
    return ReferenceComparison(fine, coarse, lower, upper)


def overlap(*, swap: bool) -> dict:
    """The middle state belongs to each cell with probability one half.

    The future report identifies the state. Recognition selects the middle
    state. Both the projected recognition law and the trial are fair. The
    exchange stays at eight examples. This is a separate control.
    """
    require(type(swap) is bool, "expected a Boolean preference switch")
    prior = ["1/4", "1/2", "1/4"]
    sensor = [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]]

    def product(ratio, d):
        return {"ratio": str(ratio), "denominator": d}

    case = {
        "inputs": {
            "joint": ["1/8", "1/4", "1/8"],
            "recognition": ["0", "1", "0"],
            "prediction": prior,
            "channel": sensor,
            "candidate": ["1/2", "1/2"],
            "preference": ["1/2", "1/4", "1/4"] if swap else prior.copy(),
            "grouping": [["1", "0"], ["1/2", "1/2"], ["0", "1"]],
        },
        "posterior_gain": {
            "reports": [
                {"mass": p, "posterior": row.copy()}
                for p, row in zip(prior, sensor, strict=True)
            ],
            "mean_kl": product(64, 4),
        },
        "costs": {
            "fine": {
                "VFE": product(4, 1),
                "EFE": product(2, 4) if swap else product(1, 1),
                "GFE": product(512, 4) if swap else product(4, 1),
            },
            "coarse": {
                "VFE": product(4, 2),
                "EFE": product(32 if swap else 16, 4),
                "GFE": product(512 if swap else 256, 4),
            },
            "components": {
                "observed_kl": product(4, 2),
                "predictive_information": product(16, 4),
                "candidate_information": product(16, 4),
                "state_kl_loss": product(1, 1),
            },
            "coarse_minus_fine": {
                "VFE": product("1/4", 2),
                "EFE": product(16, 4),
                "GFE": product(1, 4),
            },
        },
    }
    replay_case(case)
    return case


def experiment(swap: bool) -> ReferenceComparison:
    case = overlap(swap=swap)
    if not swap:
        prior = (Q(1, 4), Q(1, 2), Q(1, 4))
        return compare(case, prior, prior, (Q(1, 2),) * 2)
    # Choose v_i proportional to c_i/s_i² for s=(6,4,5). Both tilts
    # are then rational. The row products check these proposals exactly.
    return compare(
        case,
        tuple(Q(i, 569) for i in (200, 225, 144)),
        tuple(Q(i, 93) for i in (36, 32, 25)),
        (Q(6, 11), Q(5, 11)),
    )


def report() -> dict:
    return {
        "schema": "fep-formal/shared-report-bounds/v1",
        "quantity": "coarse minus fine optimized conditional GFE in nats",
        "encoding": "log(ratio) / denominator",
        "original": experiment(False).record(),
        "swapped": experiment(True).record(),
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))
