"""Prove the crossing intervals and boundary cases for all eight examples.

Run with python -m specs.ontology-bridge.tick_probe. Python proposes
rational witnesses. Lean checks the log bounds, actual trial and optimized
penalties, both tie locations and the sign criterion for every parameter.
"""

from __future__ import annotations

from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path

from fep_formal.methods.probes import _exact_push as push
from fep_formal.methods.probes import _exact_require as require
from fep_formal.methods.probes import _kl_terms as kl
from fep_formal.methods.probes import _negate_terms as negate
from fep_formal.methods.probes import _resolution_inputs as reconstruct

from . import algebraic_probe, crossings
from .lean_probe import _HEADER, _expansion, _kernel, _law, _number, _risk_terms
from .replay import reviewed_exchange

_UNITS = 10**13
_PARTITION = "partition_posterior"
_ASYMMETRIC = "overlap_asymmetric"


def _fragment(name):
    return (Path(__file__).parent / name).read_text(encoding="utf-8")


def _rounded(x: Q, y: Q):
    return Q(floor(_UNITS * x), _UNITS), Q(ceil(_UNITS * y), _UNITS)


def _log_source(index, x):
    """Reduce by 9/8. Mathlib bounds the remaining odd series after five terms."""
    require(Q(1, 10**6) <= x <= 10**6, "outside the tick logarithm budget")
    m = x if x >= 1 else 1 / x
    k = 0
    while m >= Q(9, 8):
        k += 1
        m *= Q(8, 9)
    z = (m - 1) / (m + 1)
    twice = 2 * sum(z**i / i for i in range(1, 10, 2))
    lo, hi = _rounded(
        k * Q(1177830356563, _UNITS) + twice,
        k * Q(1177830356565, _UNITS) + twice + 2 * z**11 / (1 - z**2),
    )
    proof = f"  refine log_range _ {_number(z)} {k} _ _ ?_ ?_ ?_ ?_ ?_ <;> norm_num [S]"
    if x < 1:
        lo, hi = -hi, -lo
        proof = "  apply log_reciprocal\n" + proof
    name = f"logBound{index}"
    return (
        name,
        f"""private theorem {name} :
    Real.log {_number(x)} ∈ Set.Icc {_number(lo)} {_number(hi)} := by
{proof}
""",
    )


def _loss_source(asymmetric, n, log):
    """At one tick bound just the three or four logs in the proved identity."""
    t = Q(n, crossings.TICKS)
    args = [1 + 3 * t, 1 - t]
    args.extend([1 + t / 3, 1 - t / 5] if asymmetric else [1 + t])
    return [log(x) for x in args]


def _trial(model, cert, name):
    """Supply one rational product for the difference of the two full future scores."""
    r, a, c = model.prediction, model.sensor, model.preference
    b, reverse = model.candidate, model.expansion
    u = push(b, reverse)
    t = push(r, model.grouping)
    pooled = tuple(push(row, a) for row in reverse)
    terms = (
        kl(b, t) + _risk_terms(b, pooled, c) + negate(kl(u, r) + _risk_terms(u, a, c))
    )
    rhs, proof = _expansion(terms, cert)
    norm = (
        "Fin.sum_univ_succ, FiniteKernel.predictive_mass, FiniteKernel.row, "
        "FiniteKernel.comp, prediction, sensor, cells, expansion, preferences, " + name
    )
    return f"""{_law(name, b)}
theorem {name}_score :
    fixed prediction cells expansion sensor preferences {name} = {rhs} := by
{proof}
  have pc : ∀ j, 0 < preferences j := by intro j; fin_cases j <;> norm_num [preferences]
  have pp : ∀ i, 0 < prediction i := by intro i; fin_cases i <;> norm_num [prediction]
  have cp : ∀ i, 0 < cells.predictive prediction i := by
    intro i; fin_cases i <;> norm_num [{norm}]
  rw [fixed, generalized_score _ _ _ _ _ (fun i _ => cp i) pc,
      generalized_score _ _ _ _ _ (fun i _ => pp i) pc]
  finish_score norm_num [conditionalEntropy, crossEntropy, entropy, Real.negMulLog_eq_neg, {norm}]
"""


def _ticks(row):
    require(
        row["status"] == "open" and row["direction"] == "trial-favors-grouping",
        "expected an interior reversal from trial to optimized scores",
    )
    result = []
    for end in ("start", "end"):
        lo, hi = (Q(v) * crossings.TICKS for v in row[end])
        require(
            lo.denominator == 1 and hi == lo + 1 and 0 < lo < hi < 10**8,
            "expected a pair of adjacent interior ticks",
        )
        result.extend((int(lo), int(hi)))
    return result


def _comparison(name, case, log):
    row = crossings.path(case)
    m = reconstruct(case)
    asymmetric = name == "overlap-asymmetric"
    ns = _ASYMMETRIC if asymmetric else _PARTITION
    require(
        m.prediction == tuple(x / sum(m.joint) for x in m.joint)
        and row["state"] == int(asymmetric)
        and crossings.TICKS == 10**8,
        "unexpected recognition segment",
    )
    if asymmetric:
        label, bound = "asymmetric", "penalty_band"
        ratio, d = Q(3**42 * 5**50, 2**68 * 7**35), 60
        left = 1778236494201096822288059532
    else:
        label, bound = "partition", "Algebra.penalty_band"
        ratio, d = Q(2), 2 if name == "partition-predictive" else 4
        left = 2360352651103868096925025989
    trial = "predictive" if name == "partition-predictive" else "trial"
    score = _trial(m, {"ratio": str(ratio), "denominator": d}, trial)
    ns_score = f"{ns}.Crossing.{trial}"
    ticks = _ticks(row)
    points = " ".join(f"(tick {n} (by decide))" for n in ticks)
    fixed = log(ratio)
    low, high = (log(Q(i, 10**27)) for i in (left, left + 1))
    tests = []
    for i, n in enumerate(ticks):
        logs = _loss_source(asymmetric, n, log)
        hints = ", ".join(f"{key}.1, {key}.2" for key in logs)
        if i < 2:
            hints += f", {fixed}.1, {fixed}.2"
            rewrite = f"{trial}_score, "
        else:
            hints += f", {low}.1, {high}.2, opt.lower, opt.upper"
            rewrite = "best, "
        tests.append(
            f"""  · rw [{rewrite}{label}_loss]
    norm_num [tick, xlog]
    linarith only [{hints}]"""
        )
    tests = "\n".join(tests)
    theorem = f"""namespace {ns}.Crossing
open Tick

{score}
theorem {trial}_crossings :
    Bracketed prediction (FiniteLaw.pointMass {int(asymmetric)}) cells expansion sensor
      preferences {trial} {points} := by
  have opt := {bound}
  refine certify _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · intro i _
    fin_cases i <;> norm_num [prediction]
  · intro j
    fin_cases j <;> norm_num [preferences]
  · exact show ((tick {ticks[1]} (by decide)).val ≤ (tick {ticks[2]} (by decide)).val) by norm_num [tick]
{tests}

end {ns}.Crossing
"""
    return theorem, (ns_score + "_score", ns_score + "_crossings")


_EDGES = (
    ("overlap-blind", "reversal"),
    ("overlap-revealing", "noReversal"),
    ("revealing-optimum", "noReversal"),
    ("null-cell", "noReversal"),
)


def _boundaries(examples) -> tuple[str, tuple[str, ...]]:
    """Append tables and proofs in the same Lean module as CrossingBand."""
    parts = ["noncomputable section\nnamespace OntologyReplay.Tick"]
    names = []
    for key, claim in _EDGES:
        m = reconstruct(examples[key])
        evidence = sum(m.joint)
        namespace = key.replace("-", "_")
        parts.extend(
            (
                f"namespace {namespace}",
                _law("posterior", tuple(w / evidence for w in m.joint)),
                _law("prediction", m.prediction),
                _law("candidate", m.candidate),
                _law("preferences", m.preference),
                _kernel("sensor", m.sensor),
                _kernel("cells", m.grouping),
                _kernel("expansion", m.expansion),
                f"end {namespace}",
            )
        )
        names.append(f"Tick.{namespace}.{claim}")
    parts.append("end OntologyReplay.Tick\nend")
    parts.append(_fragment("EdgeCases.lean.in"))
    return "\n".join(parts), tuple(names)


def render() -> tuple[str, tuple[str, ...]]:
    _, _, exchange = reviewed_exchange()
    cases = exchange["examples"]
    require(
        _future_context(cases["partition-mismatch"])
        == _future_context(cases["partition-posterior"]),
        "partition cases must share the ray and trial law",
    )
    table = {}
    claims = []
    names = [
        "Tick.log_range",
        "Tick.log_reciprocal",
        "Tick.partition_loss",
        "Tick.asymmetric_loss",
        "Tick.certify",
    ]

    def log(x):
        if x not in table:
            table[x] = _log_source(len(table), x)
        return table[x][0]

    for name in ("partition-posterior", "partition-predictive", "overlap-asymmetric"):
        proof, declarations = _comparison(name, cases[name], log)
        claims.append(proof)
        names.extend(declarations)
    fragments = [
        _fragment(name + ".lean.in")
        for name in (
            "Recognition",
            "Sensitivity",
            "Reversal",
            "Perfect",
            "LogRange",
            "RayFormula",
            "CrossingBand",
        )
    ]
    boundary, extra = _boundaries(cases)
    names.extend(extra)
    parts = [
        algebraic_probe._source(cases),
        *fragments,
        _HEADER,
        "namespace Tick",
        *(body for _, body in table.values()),
        "end Tick",
        *claims,
        "end OntologyReplay\nend\n",
        boundary,
    ]
    return "\n".join(parts), tuple("OntologyReplay." + n for n in names)


def _future_context(case):
    return {k: v for k, v in case["inputs"].items() if k != "recognition"}


if __name__ == "__main__":
    print(render()[0], end="")
