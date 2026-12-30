"""Read the two future penalties and the observed KL that determines each sign.

Run with python -m specs.ontology-bridge.thresholds. Each displayed factor
is the exponential of scale times a cost in nats. Compare factors directly.
"""

from __future__ import annotations

import json
import math
from copy import deepcopy
from fractions import Fraction as Q
from typing import NamedTuple

from fep_formal.methods.probes import _exact_require as require
from fep_formal.methods.probes import _replay_case as replay_case

from .minima import Interval, RowMismatch, compare, recognition_control
from .replay import reviewed_exchange


def blind_control(source: dict) -> dict:
    """Change only the recognition law of the overlapping, blind experiment.

    Its observed KL increases by log(27/16)/4. The pooled observation and
    every future input stay fixed. The independent reader checks all scores.
    """
    replay_case(source)
    case = deepcopy(source)
    require(
        case["inputs"]["recognition"] == ["1/2", "1/2"],
        "expected blind recognition",
    )
    case["inputs"]["recognition"] = ["3/4", "1/4"]
    costs = case["costs"]
    costs["fine"]["VFE"] = {"ratio": "27", "denominator": 4}
    costs["fine"]["GFE"] = {"ratio": "432", "denominator": 4}
    costs["components"]["observed_kl"] = {"ratio": "729/256", "denominator": 8}
    changes = costs["coarse_minus_fine"]
    changes["VFE"] = {"ratio": "256/729", "denominator": 8}
    changes["GFE"] = {"ratio": "65536/729", "denominator": 8}
    replay_case(case)
    return case


def balanced_control(width: int, *, swap: bool = False) -> dict:
    """Two equally likely cells of k states each, with perfect reports.

    The forecast is uniform. Recognition selects one state per cell.
    Preference odds between cells are 1 : 2. The optimal cell odds are
    1 : sqrt(2) at both resolutions before swapping the first and last
    preference masses. The independent reader checks every proposed
    cost certificate from the inputs.
    """
    require(type(width) is int and 2 <= width <= 8, "expected a cell width from 2 to 8")
    require(type(swap) is bool, "expected a Boolean preference switch")
    n = 2 * width  # The exact exchange reader permits up to 16 states.
    identity = [[str(int(i == j)) for j in range(n)] for i in range(n)]
    inputs = {
        "joint": [f"1/{2 * n}"] * n,
        "recognition": (["1/2"] + ["0"] * (width - 1)) * 2,
        "prediction": [f"1/{n}"] * n,
        "channel": identity,
        "candidate": ["1/2", "1/2"],
        "preference": [str(Q(w, 3 * width)) for w in (1, 2) for _ in range(width)],
        "grouping": [["1", "0"] if i < width else ["0", "1"] for i in range(n)],
    }

    if swap:
        prefs = inputs["preference"]
        prefs[0], prefs[-1] = prefs[-1], prefs[0]

    def product(ratio, scale=n):
        return {"ratio": str(ratio), "denominator": scale}

    # Both trial report laws are uniform. Permuting the preferences
    # leaves this risk at log(9/8)/2, even if the cell totals change.
    risk = Q(9, 8) ** width
    loss = width**n
    total = n**n * risk
    case = {
        "inputs": inputs,
        "costs": {
            "fine": {
                "VFE": product(n**2, 2),
                "EFE": product(risk),
                "GFE": product(total),
            },
            "coarse": {
                "VFE": product(4, 2),
                "EFE": product(loss * risk),
                "GFE": product(total),
            },
            "components": {
                "observed_kl": product(width**2, 2),
                "predictive_information": product(loss),
                "candidate_information": product(loss),
                "state_kl_loss": product(1, 1),
            },
            "coarse_minus_fine": {
                "VFE": product(Q(1, width**2), 2),
                "EFE": product(loss),
                "GFE": product(1),
            },
        },
        "posterior_gain": {
            "reports": [
                {"mass": f"1/{n}", "posterior": row.copy()} for row in identity
            ],
            "mean_kl": product(n**n),
        },
    }
    replay_case(case)
    return case


class Penalties(NamedTuple):
    """Exponential factors on one scale, even when a sign is unresolved."""

    scale: int
    observed: Q
    trial: Q
    future: Interval
    mismatches: tuple[RowMismatch, ...]


def penalties(case: dict) -> Penalties:
    """Replay all products and retain the full enclosure of the future loss."""
    result = compare(case)
    parts = case["costs"]["components"]
    fixed = case["costs"]["coarse_minus_fine"]["GFE"]
    scale = math.lcm(
        result.scale,
        fixed["denominator"],
        *(item["denominator"] for item in parts.values()),
    )
    require(1 <= scale <= 120, "outside the threshold power budget")

    def factor(certificate):
        return Q(certificate["ratio"]) ** (scale // certificate["denominator"])

    observed = factor(parts["observed_kl"])
    trial = factor(parts["candidate_information"]) * factor(parts["state_kl_loss"])
    require(
        observed >= 1 and trial >= 1 and factor(fixed) * observed == trial,
        "trial threshold does not reproduce the GFE gap",
    )

    gap = result.gap()
    power = scale // result.scale
    future = Interval(observed * gap.lower**power, observed * gap.upper**power)
    differing = result.mismatches
    predicted = factor(parts["predictive_information"])
    require(
        predicted > 1 if differing else predicted == 1,
        "within-cell information disagrees with the occupied rows",
    )
    require(
        0 < future.lower <= future.upper
        and (future.upper > 1 if differing else future.lower == future.upper == 1),
        "inconsistent future penalty interval",
    )
    return Penalties(scale, observed, trial, future, differing)


def thresholds(case: dict) -> dict:
    """Require decisive signs for both comparisons at the given recognition."""
    scale, observed, trial, future, differing = penalties(case)
    require(
        future.lower > 1 if differing else future.lower == future.upper == 1,
        "minimum penalty disagrees with the occupied rows",
    )
    fixed = trial / observed
    trial_sign = Interval(fixed, fixed).sign()
    best_sign = Interval(future.lower / observed, future.upper / observed).sign()
    require(best_sign != "unresolved", "undecided optimized sign")
    reversed_order = trial < observed < future.lower or future.upper < observed < trial
    require(
        reversed_order == ({trial_sign, best_sign} == {"negative", "positive"}),
        "reversal criterion disagrees with the signs",
    )
    return {
        "scale": scale,
        "observed_loss": str(observed),
        "trial_penalty": str(trial),
        "future_loss": {"lower": str(future.lower), "upper": str(future.upper)},
        "row_mismatches": [row._asdict() for row in differing],
        "trial_sign": trial_sign,
        "optimized_sign": best_sign,
        "strict_reversal": reversed_order,
    }


def _balanced_summary(width: int) -> dict:
    """Swap two preference masses, keeping every fixed-trial score."""
    given, changed = (
        thresholds(balanced_control(width, swap=flag)) for flag in (False, True)
    )
    fixed = ("scale", "observed_loss", "trial_penalty", "trial_sign")
    require(
        all(given[k] == changed[k] for k in fixed), "changed trial under permutation"
    )
    return {
        "width": width,
        **{k: given[k] for k in fixed},
        "future_loss": given["future_loss"],
        "optimized_sign": given["optimized_sign"],
        "swapped_future_loss": changed["future_loss"],
        "swapped_sign": changed["optimized_sign"],
    }


def report() -> dict:
    _, index, exchange = reviewed_exchange()
    examples = exchange["examples"]
    controls = {}
    for name, change in (
        ("partition-posterior", recognition_control),
        ("overlap-blind", blind_control),
    ):
        case = change(examples[name])
        controls[name] = {
            "recognition": case["inputs"]["recognition"],
            **thresholds(case),
        }
    return {
        "schema": "fep-formal/resolution-thresholds/v1",
        "exchange_sha256": index["exchange_sha256"],
        "convention": {
            "factors": "exp(scale * cost in nats), on one scale per row",
            "signs": "coarse minus fine GFE, negative favors grouping",
            "indices": "zero-based cell, state and first report with unequal masses",
            "balanced_controls": "two cells of equal width, first and last preference masses swapped",
        },
        "examples": {name: thresholds(case) for name, case in sorted(examples.items())},
        "recognition_controls": controls,
        "balanced_controls": [_balanced_summary(k) for k in range(2, 9)],
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))
