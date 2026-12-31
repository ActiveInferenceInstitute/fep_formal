"""Render the exact reversal witnesses using the existing score and minimum proofs."""

from __future__ import annotations

import math
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

from fep_formal.methods.probes import _exact_push as push
from fep_formal.methods.probes import _exact_require as require
from fep_formal.methods.probes import _replay_case as replay
from fep_formal.methods.probes import _resolution_inputs as reconstruct

from .lean_probe import _HEADER, _render_case
from .recognition import report
from .replay import reviewed_exchange


def _changed(case, item):
    """Replace the two observed factors in the six absolute scores.

    The GFE update uses only its old future contribution. Replay the
    changed experiment from its inputs before emitting any Lean terms.
    """
    result = deepcopy(case)
    result["inputs"]["recognition"] = item["recognition"].copy()
    x = reconstruct(result)
    q, j = x.recognition, x.joint
    qc, jc = push(q, x.grouping), push(j, x.grouping)
    costs = result["costs"]
    scale = math.lcm(*(v.denominator for v in q + qc))
    levels = ("fine", "coarse")
    k = math.lcm(
        scale,
        *(
            costs[level][key]["denominator"]
            for level in levels
            for key in ("VFE", "GFE")
        ),
    )
    require(1 <= k <= 120 and k % scale == 0, "outside the native witness budget")

    def old(cert):
        return Q(cert["ratio"]) ** (k // cert["denominator"])

    def product(value, power):
        return {"ratio": str(value), "denominator": power}

    for level, law, joint in (("fine", q, j), ("coarse", qc, jc)):
        scores = costs[level]
        future = old(scores["GFE"]) / old(scores["VFE"])
        past = math.prod(
            (w / p) ** int(scale * w) for w, p in zip(law, joint, strict=True) if w
        )
        scores["VFE"] = product(past, scale)
        scores["GFE"] = product(future * past ** (k // scale), k)

    def ratio(key):
        return Q(costs["coarse"][key]["ratio"]) / Q(costs["fine"][key]["ratio"])

    observed, fixed = ratio("VFE"), ratio("GFE")
    costs["coarse_minus_fine"].update(
        VFE=product(observed, scale), GFE=product(fixed, k)
    )
    costs["components"]["observed_kl"] = product(1 / observed, scale)
    replay(result)
    d = item["scale"]
    require(
        observed**d * Q(item["loss"]) ** scale == 1
        and fixed**d == Q(item["trial_gap"]) ** k,
        "recognition comparison disagrees with absolute scores",
    )
    return result


def witnesses():
    _, _, exchange = reviewed_exchange()
    laws = report()["rational_witnesses"]
    cases = {
        name: _changed(exchange["examples"][name], row) for name, row in laws.items()
    }
    require(
        cases["partition-mismatch"] == cases["partition-posterior"],
        "partition inputs differ after replacing recognition",
    )
    return cases


def _reversal(namespace, positive):
    fixed, best = ("0 < fixed", "best < 0") if positive else ("fixed < 0", "0 < best")
    sign = "sub_pos" if positive else "sub_neg"
    return f"""namespace {namespace}

theorem reversal :
    let vf := observed trial posterior (-Real.log (1 / 2))
    let vc := observed (cells.predictive trial) (cells.predictive posterior) (-Real.log (1 / 2))
    let t := cells.predictive prediction
    let A := sensor.comp expansion
    let fixed := generalized vc candidate t A preferences -
      generalized vf (expansion.predictive candidate) prediction sensor preferences
    let best := minimumCost vc t A preferences - minimumCost vf prediction sensor preferences
    {fixed} ∧ {best} := by
  dsimp only
  refine ⟨?_, minimumGap.2⟩
  rw [coarseGFE, fineGFE]
  exact {sign}.mpr (div_lt_div_of_pos_right
    (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num))

end {namespace}
"""


def general():
    folder = Path(__file__).parent
    return "\n".join(
        (folder / name).read_text(encoding="utf-8")
        for name in (
            "Minimum.lean",
            "Recognition.lean.in",
            "Sensitivity.lean.in",
            "Reversal.lean.in",
            "Perfect.lean.in",
        )
    )


def render():
    parts = [general(), _HEADER]
    names = [
        f"OntologyReplay.Recognition.{key}"
        for key in (
            "loss_add_entropy",
            "exists_largest",
            "upper_iff",
            "point",
            "attainable",
            "lower_bound_iff",
            "reversal_possible",
            "mixture_gap",
            "along_zero_iff",
            "along_strictMono",
            "unique_crossing",
            "strict_band",
            "mem_reversalParameters",
            "reversal_parameter_cases",
            "rational_reversal_iff",
            "cost_reversals_along",
            "forecast_bound",
            "forecast_iff",
            "perfect_gaps",
            "perfect_iff",
        )
    ]
    cases = witnesses()
    for key, namespace in (
        ("overlap-asymmetric", "AsymmetricWitness"),
        ("overlap-blind", "BlindWitness"),
        ("partition-posterior", "PartitionWitness"),
        ("partition-predictive", "PredictiveWitness"),
    ):
        case = cases[key]
        require(sum(map(Q, case["inputs"]["joint"])) == Q(1, 2), "unexpected evidence")
        body, claims = _render_case(namespace, case)
        parts.extend((body, _reversal(namespace, key == "overlap-blind")))
        names.extend((*claims, f"OntologyReplay.{namespace}.reversal"))
    return "\n".join([*parts, "end OntologyReplay\nend\n"]), tuple(names)


if __name__ == "__main__":
    print(render()[0], end="")
