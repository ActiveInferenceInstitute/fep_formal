"""Emit a standalone Lean consumer of the shared-reference comparison.

The trial models are fixed here. Only parsed rational laws and products
become Lean syntax. The imported example also computes the independent
minimum intervals, which the shared-reference proof does not use.
"""

from __future__ import annotations

from fractions import Fraction as Q
from pathlib import Path
from textwrap import indent

from . import lean_probe as native
from . import reference
from .optimize import problem

_GENERAL = (
    "minimumCost_report_bounds",
    "reportShift_identity",
    "reportShift_nonneg",
    "futureLoss_report_bounds",
    "futureLoss_one_tilt",
    "reportShift_cascade",
    "report_equalizer",
    "perfect_loss_connected",
)
_NORM = (
    native._NORM
    + ", referenceLaw, fineTilt, cellTilt, entropy, crossEntropy, Real.negMulLog_eq_neg"
)


def _log(value: reference.LogValue) -> str:
    return f"Real.log {native._number(value.ratio)} / {value.denominator}"


def _equations(task, bound: reference.ReferenceBound) -> str:
    """Certify the constant cost on every state in this full-support example."""
    blocks = []
    for j, row in enumerate(task.sensor):
        terms = [(Q(1), bound.tilt[j]), (Q(-1), task.prediction[j])]
        for p, c, v in zip(row, task.preference, bound.reference, strict=True):
            if p:
                terms.extend([(-p, p), (-p, c), (p, v)])
        _, proof = native._expansion(tuple(terms), bound.cost.record())
        blocks.append("·\n" + proof + f"\n  finish_score norm_num [rowCost, {_NORM}]")
    return indent("\n".join(blocks), "    ")


def _model(x, level: str, bound: reference.ReferenceBound):
    prior, sensor = native._future(level)
    law = "fineTilt" if level == "fine" else "cellTilt"
    residual = f"finiteKL (FiniteKernel.predictive {law} {sensor}) referenceLaw"
    score = f"minimumCost 0 {prior} {sensor} preferences"
    cost = _log(bound.cost)
    yield (
        level + "Reference",
        f"""{cost} ≤ {score} ∧
    {score} ≤ {cost} + {residual} := by
  refine report_equalizer {prior} {law} {sensor} preferences referenceLaw ({cost}) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> norm_num [{_NORM}]
  · intro i _
    fin_cases i <;> norm_num [preferences]
  · intro i _
    fin_cases i <;> norm_num [referenceLaw]
  · intro i _
    fin_cases i
{_equations(problem(x, level), bound)}""",
    )
    terms = native._kl(bound.output, bound.reference)
    rhs, proof = native._expansion(terms, bound.residual.record())
    yield (
        level + "Error",
        f"""{residual} = {rhs} := by
{proof}
  rw [finiteKL_eq_crossEntropy_sub_entropy _ _ (by intro i; fin_cases i <;> norm_num [referenceLaw])]
  finish_score norm_num [{_NORM}]""",
    )


def _signed_bounds(case, result):
    fine, coarse = result.fine, result.coarse

    def past(level):
        value = case["costs"][level]["VFE"]
        return _log(reference.LogValue(Q(value["ratio"]), value["denominator"]))

    center = (
        f"{past('coarse')} + {_log(coarse.cost)} - ({past('fine')} + {_log(fine.cost)})"
    )
    for name, sign, error in [
        ("lower", "-", fine.residual),
        ("upper", "+", coarse.residual),
    ]:
        terms = reference.endpoint_terms(case, fine, coarse, lower=name == "lower")
        rhs, proof = native._expansion(tuple(terms), getattr(result, name).record())
        yield (
            name + "Product",
            f"""{center} {sign} {_log(error)} = {rhs} := by
{proof}
  finish_score norm_num""",
        )
    e = sum(native.reconstruct(case).joint)
    gap = native._minimum("coarse", e) + " - " + native._minimum("fine", e)
    lo, hi = _log(result.lower), _log(result.upper)
    yield (
        "strictAtOneReference",
        f"""0 < {lo} ∧ {lo} ≤ {gap} ∧ {gap} ≤ {hi} := by
  have hf := fineReference.2
  have hc := coarseReference.2
  rw [fineError] at hf
  rw [coarseError] at hc
  have pos : 0 < {lo} := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨pos, ?_⟩
  rw [minimumCost_shift _ (cells.predictive prediction) (sensor.comp expansion) preferences
        (by intro i _; fin_cases i <;> norm_num [preferences]),
      minimumCost_shift _ prediction sensor preferences (by intro i _; fin_cases i <;> norm_num [preferences]),
      coarseVFE, fineVFE]
  rw [← lowerProduct, ← upperProduct]
  constructor
  · linarith only [coarseReference.1, hf]
  · linarith only [fineReference.1, hc]""",
    )


def render() -> tuple[str, tuple[str, ...]]:
    """Emit both reference controls and the proof for any positive preference."""
    prelude, header = native._preamble()
    theory = Path(__file__).with_name("Reference.lean.in").read_text(encoding="utf-8")
    blocks = [prelude, theory, header]
    names = ["OntologyReplay." + key for key in _GENERAL]
    case = reference.overlap(swap=True)
    for label, example in (
        ("MixedOriginal", reference.overlap(swap=False)),
        ("MixedSwap", case),
    ):
        body, group = native._render_case(label, example)
        blocks.append(body)
        names.extend(group)

    result = reference.experiment(True)
    blocks.extend(
        [
            "namespace MixedSwap",
            native._law("referenceLaw", result.fine.reference),
            native._law("fineTilt", result.fine.tilt),
            native._law("cellTilt", result.coarse.tilt),
        ]
    )
    x = native.reconstruct(case)
    for label, statement in (
        *_model(x, "fine", result.fine),
        *_model(x, "coarse", result.coarse),
        *_signed_bounds(case, result),
    ):
        names.append(f"OntologyReplay.MixedSwap.{label}")
        blocks.append(f"theorem {label} :\n    {statement}\n")
    blocks.append(
        Path(__file__).with_name("Overlap.lean.in").read_text(encoding="utf-8")
    )
    names.extend(
        [
            "OntologyReplay.MixedSwap.halfDivergence",
            "OntologyReplay.MixedSwap.trialGap",
            "OntologyReplay.MixedSwap.exactBoundary",
            "OntologyReplay.MixedSwap.optimizedCriterion",
        ]
    )
    blocks.append("end MixedSwap\nend OntologyReplay\nend\n")
    body = Path(__file__).with_name("ClosedForm.lean.in").read_text(encoding="utf-8")
    blocks.append(body)
    names.extend(
        "OntologyReplay.MixedSwap.ClosedForm." + suffix
        for suffix in (
            "covers",
            "constant_product",
            "Weights.fine_profile",
            "Weights.cell_profile",
            "Weights.fine_minimum",
            "Weights.cell_minimum",
            "Weights.coefficients",
            "Weights.trial_identity",
            "Weights.trial_bound",
            "Weights.separation",
            "Weights.shared_loss",
            "Weights.split_loss",
            "Weights.fair_bound",
            "solve",
        )
    )
    return "\n".join(blocks), tuple(names)


if __name__ == "__main__":
    print(render()[0], end="")
