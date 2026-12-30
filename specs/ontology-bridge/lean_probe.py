"""Emit a finite Lean experiment from the pinned JSON. No sibling code is run.

Run with python -m specs.ontology-bridge.lean_probe. Laws, evidence and
kernels are rational. Target scores are logarithms of positive rationals
divided by positive integers. Lean checks every product and the equality
to the corresponding cost, then certifies the optimizer bounds and the signs of the
changes after independent minimization.
"""

from __future__ import annotations

import math
from fractions import Fraction as Q
from pathlib import Path

from fep_formal.methods.probes import _RESOLUTION_CASES as CASES
from fep_formal.methods.probes import _check_log_product as _check_product
from fep_formal.methods.probes import _exact_mass as _rational
from fep_formal.methods.probes import _exact_push as _push
from fep_formal.methods.probes import _exact_require as require
from fep_formal.methods.probes import _kl_terms as _kl
from fep_formal.methods.probes import _LogTerms as Terms
from fep_formal.methods.probes import _resolution_inputs as reconstruct
from fep_formal.methods.probes import _ResolutionExperiment as Experiment

from .minima import Comparison, Minimum, compare, recognition_control
from .optimize import exponents
from .replay import reviewed_exchange

_HEADER = """noncomputable section
namespace OntologyReplay

-- Rational simplification closes point-mass experiments directly.
-- For mixtures the remaining polynomial identity is over real logarithms.
local macro "finish_score " t:tactic : tactic => `(tactic| $t:tactic <;> ring)

private theorem observed_score {S : Type} [Fintype S]
    (q p : FiniteLaw S) (s : ℝ) (h : ∀ i, q i ≠ 0 → 0 < p i) :
    observed q p s = crossEntropy q p - entropy q + s := by
  rw [observed, finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ h]

private theorem predictive_score {S Y : Type} [Fintype S] [Fintype Y]
    (w : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (h : ∀ i, 0 < c i) :
    predictiveCost w A c =
      crossEntropy (A.predictive w) c - entropy (A.predictive w) + conditionalEntropy w A := by
  rw [predictiveCost, finiteKL_eq_crossEntropy_sub_entropy _ _ h]

private theorem generalized_score {S Y : Type} [Fintype S] [Fintype Y]
    (v : ℝ) (u r : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (h : ∀ i, u i ≠ 0 → 0 < r i) (hc : ∀ y, 0 < c y) :
    generalized v u r A c =
      v + (crossEntropy u r - entropy u) +
        (crossEntropy (A.predictive u) c - entropy (A.predictive u) + conditionalEntropy u A) := by
  rw [generalized, finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ h,
      predictive_score _ _ _ hc]

"""

_NORM = (
    "Fin.sum_univ_succ, FiniteKernel.predictive_mass, FiniteKernel.row, FiniteKernel.comp, "
    "trial, posterior, prediction, sensor, cells, expansion, candidate, preferences"
)
_SUPPORT = "(by intro i; fin_cases i <;> norm_num [" + _NORM + "])"


def _number(x: Q) -> str:
    # Never interpolate a raw JSON string as Lean syntax.
    return (
        str(x.numerator) if x.denominator == 1 else f"({x.numerator} / {x.denominator})"
    )


def _vector(row):
    return "![" + ", ".join(_number(x) for x in row) + "]"


def _law(name, row):
    return f"""def {name} : FiniteLaw (Fin {len(row)}) where
  mass := {_vector(row)}
  nonneg i := by fin_cases i <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]
"""


def _kernel(name, table):
    rows = ", ".join(_vector(row) for row in table)
    return f"""def {name} : FiniteKernel (Fin {len(table)}) (Fin {len(table[0])}) where
  mass := ![{rows}]
  nonneg i y := by fin_cases i <;> fin_cases y <;> norm_num
  sum_one i := by fin_cases i <;> norm_num [Fin.sum_univ_succ]
"""


def _expansion(terms: Terms, certificate):
    """Produce kernel-checkable hints even when the producer reduced the ratio."""
    _check_product(terms, certificate, "Lean logarithm")
    ratio = _rational(certificate["ratio"], limit=7400)
    d = certificate["denominator"]
    weights: dict[Q, Q] = {}
    for w, base in terms:
        if base != 1:
            weights[base] = weights.get(base, Q(0)) + w
    scale = math.lcm(d, *(x.denominator for x in weights.values()))
    require(scale <= 10_000 and len(weights) <= 32, "outside native probe budget")
    factors = [
        f"({_number(x)} : ℝ) ^ ({int(scale * w)} : ℤ)"
        for x, w in sorted(weights.items())
        if w
    ]
    product = " * ".join(["(1 : ℝ)", *factors])
    rhs = f"Real.log {_number(ratio)} / {d}"
    if not factors:
        require(ratio == 1, "nontrivial certificate for cancelling terms")
        return rhs, "  rw [Real.log_one, zero_div]"
    proof = f"""  have power : ({_number(ratio)} : ℝ) ^ ({scale // d} : ℕ) = {product} := by norm_num
  have cert : {rhs} = Real.log ({product}) / {scale} := by
    rw [← power, Real.log_pow]
    finish_score norm_num
  rw [cert]
  simp (disch := positivity) only [Real.log_mul, Real.log_zpow, Real.log_one]"""
    return rhs, proof


def _risk_terms(w, sensor, c) -> Terms:
    """Lean uses risk plus expected row entropy, independently of the Python replay."""
    return _kl(_push(w, sensor), c) + tuple(
        (-mass * p, p)
        for mass, row in zip(w, sensor, strict=True)
        for p in row
        if mass and p
    )


def _scores(experiment: Experiment, level: str, certificates):
    j, q, r, a, b, c, group, reverse = experiment
    evidence = sum(j)
    p = tuple(x / evidence for x in j)
    if level == "fine":
        u = _push(b, reverse)
        trial, posterior, prediction, sensor, candidate = (
            "trial",
            "posterior",
            "prediction",
            "sensor",
            "(expansion.predictive candidate)",
        )
    else:
        q, p, r = (_push(x, group) for x in (q, p, r))
        a = tuple(_push(row, a) for row in reverse)
        u = b
        trial, posterior, prediction, sensor, candidate = (
            "(cells.predictive trial)",
            "(cells.predictive posterior)",
            "(cells.predictive prediction)",
            "(sensor.comp expansion)",
            "candidate",
        )
    observed = f"observed {trial} {posterior} (-Real.log {_number(evidence)})"
    past = _kl(q, p) + ((Q(-1), evidence),)
    law = f"observed_score _ _ _ {_SUPPORT}"
    scores = (
        ("VFE", observed, past, law),
        (
            "EFE",
            f"predictiveCost {prediction} {sensor} preferences",
            _risk_terms(r, a, c),
            f"predictive_score _ _ _ {_SUPPORT}",
        ),
        (
            "GFE",
            f"generalized ({observed}) {candidate} {prediction} {sensor} preferences",
            past + _kl(u, r) + _risk_terms(u, a, c),
            f"generalized_score _ _ _ _ _ {_SUPPORT} {_SUPPORT}, {law}",
        ),
    )
    for label, expression, terms, rewrite in scores:
        rhs, proof = _expansion(terms, certificates[label])
        yield (
            level + label,
            f"""{expression} = {rhs} := by
{proof}
  rw [{rewrite}]
  finish_score norm_num [conditionalEntropy, crossEntropy, entropy, Real.negMulLog_eq_neg, {_NORM}]
""",
        )


def _future(level: str) -> tuple[str, str]:
    if level == "fine":
        return "prediction", "sensor"
    return "(cells.predictive prediction)", "(sensor.comp expansion)"


def _powers(values):
    return "![" + ", ".join(_vector(row) for row in values) + "]"


def _past(level: str, evidence: Q) -> str:
    q, p = "trial", "posterior"
    if level == "coarse":
        q, p = (f"(cells.predictive {x})" for x in (q, p))
    return f"observed {q} {p} (-Real.log {_number(evidence)})"


def _minimum(level: str, evidence: Q) -> str:
    r, a = _future(level)
    return f"minimumCost ({_past(level, evidence)}) {r} {a} preferences"


def _minimum_bounds(level: str, evidence: Q, result: Minimum, scale: int, past: dict):
    """The Lean checker multiplies one factor per state, independent of rounding."""
    r, sensor = _future(level)
    a = level + "Approx"
    norm = f"{a}, {_NORM}"
    powers = _powers([[int(p * scale) for p in row] for row in result.task.sensor])
    lo, hi = map(_number, result.interval)
    v = _number(result.past_factor)
    base = _number(_rational(past["ratio"], limit=7400))
    exponent = scale // past["denominator"]
    return (
        level + "Minimum",
        f"""LogBand {scale} ({_minimum(level, evidence)}) {lo} {hi} := by
  refine minimum_band _ {a} {r} {sensor} preferences {scale} {powers} {v} _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · rw [{level}VFE]
    conv_lhs => rw [show ({v} : ℝ) = ({base} : ℝ) ^ ({exponent} : ℕ) by norm_num, Real.log_pow]
    finish_score norm_num
  · intro i y
    fin_cases i <;> fin_cases y <;> norm_num [{norm}]
  · intro i
    fin_cases i <;> norm_num [{norm}]
  · intro i
    fin_cases i <;> norm_num [{norm}]
  · intro i
    fin_cases i <;> norm_num [GeneralizedInference.marginalProduct, Fin.prod_univ_succ, {norm}]
""",
    )


def _minimum_gap(evidence: Q, result: Comparison):
    gap = result.gap()
    lo, hi = map(_number, gap)
    cost = f"{_minimum('coarse', evidence)} - {_minimum('fine', evidence)}"
    band = f"LogBand {result.scale} ({cost}) {lo} {hi}"
    require(gap.sign() != "unresolved", "interval does not certify a sign")
    conclusion, proof = {
        "positive": (f"0 < {cost}", "h.positive (by norm_num)"),
        "negative": (f"{cost} < 0", "h.negative (by norm_num)"),
        "zero": (f"{cost} = 0", "h.zero (by norm_num) (by norm_num)"),
    }[gap.sign()]
    return (
        "minimumGap",
        f"""{band} ∧
    {conclusion} := by
  have h : {band} := by
    convert coarseMinimum.sub fineMinimum using 1 <;> norm_num
  exact ⟨h, {proof}⟩
""",
    )


def _candidate(result: Minimum, level: str):
    """Bound a proposed law against every supported state law in Lean."""
    p, found = result.task, result.witness
    d, powers = exponents(p.sensor)
    m = _powers(powers)
    r, sensor = _future(level)
    name = level + "Approx"
    norm = f"{name}, {_NORM}"
    return _law(name, found.law), (
        level + "Bound",
        f"""∀ (past : ℝ) (b : FiniteLaw (Fin {len(p.prediction)})),
    (∀ i, b i ≠ 0 → 0 < {r} i) →
    generalized past {name} {r} {sensor} preferences -
      generalized past b {r} {sensor} preferences ≤ {_number(found.error)} := by
  intro past b hb
  refine GeneralizedInference.generalized_sub_le_product_bound past b {name} {r}
    {sensor} preferences {d} {m} _ (by norm_num) ?_ ?_ hb ?_ ?_
  · intro i y
    fin_cases i <;> fin_cases y <;> norm_num [{norm}]
  · intro i
    fin_cases i <;> norm_num [{norm}]
  · intro i
    fin_cases i <;> norm_num [{norm}]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [GeneralizedInference.marginalProduct, Fin.prod_univ_succ, {norm}]
""",
    )


def render_case(name, case):
    """Return one fixed namespace, with normalized inputs and both score triples."""
    require(name in CASES, "unknown native experiment")
    return _render_case(name.replace("-", "_"), case)


def _render_case(namespace: str, case: dict):
    result = compare(case)
    m = reconstruct(case)
    j, q, r, a, b, c, group, reverse = m
    e = sum(j)
    parts = [
        f"namespace {namespace}",
        _law("posterior", tuple(x / e for x in j)),
        _law("trial", q),
        _law("prediction", r),
        _law("candidate", b),
        _law("preferences", c),
        _kernel("sensor", a),
        _kernel("cells", group),
        _kernel("expansion", reverse),
    ]
    checks = [
        (
            "inputLaws",
            f"""(∀ i, {_number(e)} * posterior i = {_vector(j)} i) ∧
    (∀ z i, cells.predictive prediction z * expansion z i = prediction i * cells i z) ∧
    expansion.predictive (cells.predictive prediction) = prediction := by
  refine ⟨?_, ?_, FiniteLaw.ext_mass ?_⟩
  · intro i
    fin_cases i <;> norm_num [{_NORM}]
  · intro z i
    fin_cases z <;> fin_cases i <;> norm_num [{_NORM}]
  · funext i
    fin_cases i <;> norm_num [{_NORM}]
""",
        )
    ]
    for level in ("fine", "coarse"):
        checks.extend(_scores(m, level, case["costs"][level]))
    trials = (("fine", result.fine), ("coarse", result.coarse))
    for level, values in trials:
        law, theorem = _candidate(values, level)
        parts.append(law)
        checks.append(theorem)
    for level, values in trials:
        checks.append(
            _minimum_bounds(level, e, values, result.scale, case["costs"][level]["VFE"])
        )
    checks.append(_minimum_gap(e, result))
    qualified = []
    for label, body in checks:
        qualified.append(f"OntologyReplay.{namespace}.{label}")
        parts.append(f"theorem {label} :\n    {body}")
    parts.append(f"end {namespace}\n")
    return "\n".join(parts), tuple(qualified)


_PAIR = {"partition-mismatch", "partition-posterior"}

_PAIR_HEADER = """
namespace PartitionChoice

open GeneralizedInference partition_mismatch

-- false is the mismatched recognition law, true is the posterior.
-- These are alternative policy-conditioned trials with common evidence,
-- prediction, sensor, grouping and preferences. Only recognition varies.
def habit : FiniteLaw Bool where
  mass i := if i then 1 / 4 else 3 / 4
  nonneg i := by cases i <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

theorem sharedInputs :
    posterior = partition_posterior.posterior ∧
    prediction = partition_posterior.prediction ∧
    sensor = partition_posterior.sensor ∧
    cells = partition_posterior.cells ∧
    expansion = partition_posterior.expansion ∧
    preferences = partition_posterior.preferences ∧
    trial ≠ partition_posterior.trial := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro h
  have bad := congrArg (fun u : FiniteLaw (Fin 3) => u 0) h
  norm_num [trial, partition_posterior.trial] at bad

private theorem policy_mass (e : FiniteLaw Bool) (g : Bool → ℝ) (k : ℝ) (hk : 0 < k)
    (h0 : g false = Real.log k) (h1 : g true = Real.log 2) :
    ControlledMarkov.controlPosterior e 1 g false =
      e false / (e false + k / 2 * (1 - e false)) := by
  have h := e.sum_one
  rw [Fintype.sum_bool] at h
  have he : e true = 1 - e false := by linarith only [h]
  simp only [ControlledMarkov.controlPosterior, ControlledMarkov.boltzmannPosterior,
    ControlledMarkov.boltzmannWeight, ControlledMarkov.boltzmannPartition,
    Fintype.sum_bool, h0, h1, one_mul, Real.exp_neg, Real.exp_log hk,
    Real.exp_log (show (0 : ℝ) < 2 by norm_num), he]
  refine (mul_div_mul_right _ _ hk.ne').symm.trans ?_
  congr 1 <;> finish_score field_simp
"""


def _joint(level: str) -> str:
    """Apply the joint theorem to two actual observed scores at one resolution."""
    if level == "fine":
        n, r, a, k, odds, d, err = (
            3,
            "prediction",
            "sensor",
            8,
            7,
            4,
            "(1 / 1000000000000)",
        )
    else:
        n, r, a, k, odds, d, err = (
            2,
            "(cells.predictive prediction)",
            "(sensor.comp expansion)",
            4,
            5,
            2,
            "0",
        )

    def observed(prefix):
        x, y = prefix + "trial", prefix + "posterior"
        if level == "coarse":
            x, y = (f"({prefix}cells.predictive {z})" for z in (x, y))
        return f"observed {x} {y} (-Real.log (1 / 2))"

    return f"""
def {level}Past (i : Bool) : ℝ :=
  if i then {observed("partition_posterior.")}
  else {observed("")}

theorem {level}Mass (e : FiniteLaw Bool) :
    ControlledMarkov.controlPosterior e 1 {level}Past false =
      e false / (e false + {k // 2} * (1 - e false)) := by
  refine (policy_mass e {level}Past {k} (by norm_num) ?_ ?_).trans (by norm_num)
  · change {observed("")} = _
    rw [{level}VFE, div_one]
  · change {observed("partition_posterior.")} = _
    rw [partition_posterior.{level}VFE, show ({2**d} : ℝ) = 2 ^ {d} by norm_num, Real.log_pow]
    finish_score norm_num

theorem {level}Optimum :
    let v := ControlledMarkov.controlPosterior habit 1 {level}Past
    let J := total habit {level}Past (fun _ => {r}) {a} preferences
    v false = 3 / {odds} ∧ ∃ u : FiniteLaw (Fin {n}), (∀ s, 0 < u s ↔ 0 < {r} s) ∧
      ∀ (w : FiniteLaw Bool) (x : Bool → FiniteLaw (Fin {n})),
        (∀ i, w i ≠ 0 → 0 < habit i) → (∀ i, w i ≠ 0 → ∀ s, x i s ≠ 0 → 0 < {r} s) →
          J v (fun _ => u) ≤ J w x ∧
            (J w x = J v (fun _ => u) ↔ w = v ∧ ∀ i, 0 < habit i → x i = u) := by
  intro v J
  refine ⟨?_, common_future_minimum habit {level}Past {r} {a} preferences
    (by intro y _; fin_cases y <;> norm_num [preferences])⟩
  exact ({level}Mass habit).trans (by norm_num [habit])

theorem {level}JointBound (w : FiniteLaw Bool) (x : Bool → FiniteLaw (Fin {n}))
    (hx : ∀ i, w i ≠ 0 → ∀ s, x i s ≠ 0 → 0 < {r} s) :
    let v := ControlledMarkov.controlPosterior habit 1 {level}Past
    let J := total habit {level}Past (fun _ => {r}) {a} preferences
    J v (fun _ => {level}Approx) - J w x + finiteKL w v ≤ {err} :=
  common_future_bound habit {level}Past {r} {a} preferences w {level}Approx x _
    (by intro i _; cases i <;> norm_num [habit]) hx {level}Bound
"""


_THRESHOLDS = """
-- This result covers every real prior, including both point masses.
theorem priorThresholds (e : FiniteLaw Bool) :
    let f := ControlledMarkov.controlPosterior e 1 finePast false
    let g := ControlledMarkov.controlPosterior e 1 coarsePast false
    f ≤ g ∧ (f = 1 / 2 ↔ e false = 4 / 5) ∧ (g = 1 / 2 ↔ e false = 2 / 3) ∧
      (f < 1 / 2 ∧ 1 / 2 < g ↔ 2 / 3 < e false ∧ e false < 4 / 5) := by
  dsimp only
  rw [fineMass, coarseMass]
  have hi := e.mass_le_one false
  have df : 0 < e false + 4 * (1 - e false) := by linarith only [hi]
  have dg : 0 < e false + 2 * (1 - e false) := by linarith only [hi]
  refine ⟨div_le_div_of_nonneg_left (e.nonneg false) dg (by linarith only [hi]), ?_⟩
  rw [div_eq_iff df.ne', div_eq_iff dg.ne', div_lt_iff₀ df, lt_div_iff₀ dg]
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith only [h]
  · constructor <;> intro h <;> linarith only [h]
  · constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith only [a, b]
"""


_CONTROL = """
namespace RecognitionControl

theorem sharedData :
    posterior = partition_posterior.posterior ∧
    prediction = partition_posterior.prediction ∧
    sensor = partition_posterior.sensor ∧
    preferences = partition_posterior.preferences ∧
    cells = partition_posterior.cells ∧
    expansion = partition_posterior.expansion ∧
    candidate = partition_posterior.candidate ∧
    cells.predictive trial = cells.predictive partition_posterior.trial := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, FiniteLaw.ext_mass ?_⟩
  funext i
  fin_cases i <;> norm_num [FiniteKernel.predictive_mass, Fin.sum_univ_succ,
    cells, trial, partition_posterior.trial]

-- Holding the future trial fixed and optimizing separately give opposite signs.
theorem reversal :
    let vf := observed trial posterior (-Real.log (1 / 2))
    let vc := observed (cells.predictive trial) (cells.predictive posterior) (-Real.log (1 / 2))
    let r := cells.predictive prediction
    let A := sensor.comp expansion
    let change := generalized vc candidate r A preferences -
      generalized vf (expansion.predictive candidate) prediction sensor preferences
    change = -(Real.log 2) / 4 ∧ change < 0 ∧
    minimumCost vf prediction sensor preferences < minimumCost vc r A preferences := by
  dsimp only
  rw [coarseGFE, fineGFE, ← sub_div,
    ← Real.log_div (by norm_num : (4782969 / 16 : ℝ) ≠ 0) (by norm_num : (4782969 / 4 : ℝ) ≠ 0),
    show (4782969 / 16 : ℝ) / (4782969 / 4) = (2 ^ 2)⁻¹ by norm_num,
    Real.log_inv, Real.log_pow]
  refine ⟨by ring, ?_, sub_pos.mp minimumGap.2⟩
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr
    (mul_pos (by norm_num) (Real.log_pos (by norm_num)))) (by norm_num)

end RecognitionControl
"""


def render(selected=None):
    _, _, exchange = reviewed_exchange()
    selected = sorted(CASES) if selected is None else selected
    require(
        bool(selected)
        and len(set(selected)) == len(selected)
        and set(selected) <= CASES,
        "invalid case selection",
    )
    parts = [
        Path(__file__).with_name("Minimum.lean").read_text(encoding="utf-8"),
        _HEADER,
    ]
    names = [
        f"OntologyReplay.LogBand.{name}"
        for name in ("sub", "positive", "negative", "zero")
    ]
    names.append("OntologyReplay.minimum_band")
    for name in selected:
        source, declared = render_case(name, exchange["examples"][name])
        parts.append(source)
        names.extend(declared)
    if _PAIR.issubset(selected):
        parts.append(_PAIR_HEADER)
        names.append("OntologyReplay.PartitionChoice.sharedInputs")
        for level in ("fine", "coarse"):
            parts.append(_joint(level))
            names.extend(
                f"OntologyReplay.PartitionChoice.{level}{suffix}"
                for suffix in ("Mass", "Optimum", "JointBound")
            )
        parts.append(_THRESHOLDS)
        names.append("OntologyReplay.PartitionChoice.priorThresholds")
        parts.append("end PartitionChoice")
    if "partition-posterior" in selected:
        control = recognition_control(exchange["examples"]["partition-posterior"])
        source, declared = _render_case("RecognitionControl", control)
        parts.extend((source, _CONTROL))
        names.extend(declared)
        names.extend(
            f"OntologyReplay.RecognitionControl.{s}" for s in ("sharedData", "reversal")
        )
    parts.append("end OntologyReplay\nend\n")
    return "\n".join(parts), tuple(names)


if __name__ == "__main__":
    print(render()[0], end="")
