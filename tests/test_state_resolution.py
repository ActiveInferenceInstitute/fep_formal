"""Check the state-resolution theorems through an independent Lean import."""

import json
from fractions import Fraction as Q
from importlib import import_module
from pathlib import Path

import pytest

from fep_formal.verification.formalism_audit import parse_axiom_output
from tests._support.lake import lake_executable
from tests._support.lean_runner import run_lean_compile_probe
from tests._support.resolution_review import RESOLUTION_OWNERS

ROOT = Path(__file__).resolve().parents[1]


@pytest.mark.serial_lean
def test_resolution_controls_and_trusted_axioms(tmp_path: Path) -> None:
    source = (ROOT / "specs/ontology-bridge/Controls.lean").read_text(encoding="utf-8")
    expected = (
        *RESOLUTION_OWNERS,
        "OntologyControls.direct_cycle",
        "OntologyControls.tilt_change",
        "OntologyControls.joint_optimum",
    )
    _compile(tmp_path, source, expected)


def _expected_case(case: str) -> tuple[str, ...]:
    return tuple(
        f"OntologyReplay.{case.replace('-', '_')}.{suffix}"
        for suffix in (
            "inputLaws",
            "fineVFE",
            "fineEFE",
            "fineGFE",
            "coarseVFE",
            "coarseEFE",
            "coarseGFE",
            "fineBound",
            "coarseBound",
            "fineMinimum",
            "coarseMinimum",
            "futurePenalty",
            "minimumGap",
        )
    )


@pytest.mark.serial_lean
def test_exchange_inputs_and_all_absolute_scores_in_lean(tmp_path: Path) -> None:
    probe = import_module("specs.ontology-bridge.lean_probe")
    source, names = probe.render()
    expected = (
        "OntologyReplay.LogBand.sub",
        "OntologyReplay.LogBand.positive",
        "OntologyReplay.LogBand.negative",
        "OntologyReplay.LogBand.zero",
        "OntologyReplay.minimum_band",
        "OntologyReplay.minimumCost_shift",
        "OntologyReplay.penalty_band",
        "OntologyReplay.minimumCost_map_le",
        "OntologyReplay.futureLoss_eq_rowShift",
        "OntologyReplay.perfect_optimum_ratio",
        "OntologyReplay.perfect_loss_iff",
        "OntologyReplay.minimumCost_gap",
        "OntologyReplay.futureLoss_decomposition",
        "OntologyReplay.futureLoss_nonneg",
        "OntologyReplay.futureLoss_cascade",
        "OntologyReplay.rowStatistic_preserved",
        "OntologyReplay.futureLoss_eq_zero_iff",
        "OntologyReplay.futureLoss_pos_iff",
        "OntologyReplay.sufficient_minimum_gap",
        "OntologyReplay.reversal_iff",
        "OntologyReplay.trial_preference_invariant",
        "OntologyReplay.minimumCost_constant",
        "OntologyReplay.matched_report_bound",
    )
    for case in sorted(probe.CASES):
        expected += _expected_case(case)
    expected += tuple(
        f"OntologyReplay.PartitionChoice.{suffix}"
        for suffix in (
            "sharedInputs",
            "fineMass",
            "fineOptimum",
            "fineJointBound",
            "coarseMass",
            "coarseOptimum",
            "coarseJointBound",
            "priorThresholds",
        )
    )
    expected += _expected_case("BlindControl")
    expected += (
        "OntologyReplay.BlindControl.sharedData",
        "OntologyReplay.BlindControl.reversal",
        "OntologyReplay.BlindControl.uniformReversal",
    )
    expected += _expected_case("RecognitionControl")
    expected += (
        "OntologyReplay.RecognitionControl.sharedData",
        "OntologyReplay.RecognitionControl.reversal",
        "OntologyReplay.RecognitionControl.sharpReversal",
    )
    expected += _expected_case("BalancedControl") + _expected_case("SwappedControl")
    expected += ("OntologyReplay.SwappedControl.aboveBit",)
    assert len(expected) == 194 and names == expected
    _compile(tmp_path, source, expected)


@pytest.mark.serial_lean
def test_lean_rejects_suboptimal_forecast_as_exact_optimizer(tmp_path: Path) -> None:
    probe = import_module("specs.ontology-bridge.lean_probe")
    source, _ = probe.render(selected=["revealing-optimum"])
    # The fair prediction is a valid supported law. Replacing the proposed
    # optimum only in its definition must invalidate the product bound.
    prefix, body = source.split("def fineApprox :", 1)
    assert body.startswith(" FiniteLaw (Fin 2) where\n  mass := ![(1 / 3), (2 / 3)]")
    body = body.replace("![(1 / 3), (2 / 3)]", "![(1 / 2), (1 / 2)]", 1)
    bad = prefix + "def fineApprox :" + body
    result = _run_probe(tmp_path, bad)
    output = result.stdout + result.stderr
    assert result.returncode != 0 and "unsolved goals" in output, output
    first = bad[: bad.index("theorem fineBound")].count("\n") + 1
    last = bad[: bad.index("theorem coarseBound")].count("\n")
    assert any(
        f"ResolutionConsumer.lean:{n}:" in output for n in range(first, last + 1)
    ), output


@pytest.mark.serial_lean
def test_lean_rejects_a_false_minimum_even_when_the_gap_is_a_tie(
    tmp_path: Path,
) -> None:
    probe = import_module("specs.ontology-bridge.lean_probe")
    source, _ = probe.render(selected=["overlap-blind"])
    # Both minima are log(16)/2. Replacing both 16s by 17s keeps the
    # reported zero difference but must fail at each absolute bound.
    original = "preferences) 16 16 := by"
    assert source.count(original) == 2
    bad = source.replace(original, "preferences) 17 17 := by")
    result = _run_probe(tmp_path, bad)
    output = result.stdout + result.stderr
    assert result.returncode != 0 and "unsolved goals" in output, output
    for start, end in (
        ("fineMinimum", "coarseMinimum"),
        ("coarseMinimum", "futurePenalty"),
    ):
        first = bad[: bad.index("theorem " + start)].count("\n") + 1
        last = bad[: bad.index("theorem " + end)].count("\n")
        assert any(
            f"ResolutionConsumer.lean:{n}:" in output for n in range(first, last + 1)
        ), output


@pytest.mark.serial_lean
def test_lean_rejects_an_equal_report_as_a_row_mismatch(tmp_path: Path) -> None:
    probe = import_module("specs.ontology-bridge.lean_probe")
    source, _ = probe.render(selected=["overlap-asymmetric"])
    # Cell 0 mixes states 0 and 1. Their probabilities for report 0
    # differ, while both assign zero to report 2. Keep the true result
    # and substitute a report that cannot witness it.
    original = "(fun a : FiniteLaw (Fin 3) => a 0) equality"
    assert source.count(original) == 1
    bad = source.replace(original, "(fun a : FiniteLaw (Fin 3) => a 2) equality")
    result = _run_probe(tmp_path, bad)
    output = result.stdout + result.stderr
    assert result.returncode != 0 and "unsolved goals" in output, output
    first = bad[: bad.index("theorem futurePenalty")].count("\n") + 1
    last = bad[: bad.index("theorem minimumGap")].count("\n")
    assert any(
        f"ResolutionConsumer.lean:{n}:" in output for n in range(first, last + 1)
    ), output


@pytest.mark.serial_lean
def test_lossless_grouping_proves_a_tie_between_inexact_minima(tmp_path: Path) -> None:
    minima = import_module("specs.ontology-bridge.minima")
    thresholds = import_module("specs.ontology-bridge.thresholds")
    probe = import_module("specs.ontology-bridge.lean_probe")
    # Identity grouping preserves the full sensor. The new perfect-sensor
    # optimum has odds 1 : sqrt(2), so neither rational witness is exact.
    _, _, exchange = minima.reviewed_exchange()
    case = exchange["examples"]["revealing-optimum"]
    case["inputs"]["preference"] = ["1/3", "2/3"]
    for side in ("fine", "coarse"):
        case["costs"][side]["EFE"] = {"ratio": "9/8", "denominator": 2}
        case["costs"][side]["GFE"] = {"ratio": "65536/729", "denominator": 6}

    result = minima.compare(case)
    assert not result.mismatches
    outer = result.independent_gap()
    assert outer.lower < 1 < outer.upper and outer.sign() == "unresolved"
    assert result.gap() == (1, 1)
    row = thresholds.thresholds(case)
    assert row["future_loss"] == {"lower": "1", "upper": "1"}
    assert row["optimized_sign"] == "zero" and not row["strict_reversal"]
    # The structural equality cannot excuse a contradictory score band.
    altered = result.fine._replace(interval=minima.Interval(1, 1))
    with pytest.raises(ValueError, match="contradicts the minimum intervals"):
        result._replace(fine=altered).gap()

    source, names = probe.render_case("revealing-optimum", case, standalone=True)
    assert "refine penalty_band " in source and len(names) == 13
    _compile(tmp_path, source, names)


@pytest.mark.serial_lean
def test_lean_rejects_entropy_shift_without_preserved_preferences(
    tmp_path: Path,
) -> None:
    thresholds = import_module("specs.ontology-bridge.thresholds")
    probe = import_module("specs.ontology-bridge.lean_probe")
    case = thresholds.balanced_control(2)
    # Relabel the first two reports together. Both have preference
    # 1/6, so their common mass stays in place. The channel and the
    # corresponding posterior rows must move together.
    for row in case["inputs"]["channel"]:
        row[0], row[1] = row[1], row[0]
    rows = case["posterior_gain"]["reports"]
    rows[0], rows[1] = rows[1], rows[0]
    source, names = probe.render_case("revealing-optimum", case, standalone=True)
    assert len(names) == 13 and "refine futureLoss_eq_rowShift" in source
    _compile(tmp_path, source, names)
    # Swapping these masses leaves the six trial scores intact. It
    # invalidates the premise that pooling reports preserves preferences.
    prefix, body = source.split("def preferences :", 1)
    law = "![(1 / 6), (1 / 6), (1 / 3), (1 / 3)]"
    assert body.count(law) == 1
    bad = (
        prefix
        + "def preferences :"
        + body.replace(law, "![(1 / 3), (1 / 6), (1 / 3), (1 / 6)]")
    )
    result = _run_probe(tmp_path, bad)
    output = result.stdout + result.stderr
    assert result.returncode != 0 and "unsolved goals" in output, output
    first = bad[: bad.index("theorem futurePenalty")].count("\n") + 1
    last = bad[: bad.index("theorem minimumGap")].count("\n")
    assert any(
        f"ResolutionConsumer.lean:{n}:" in output for n in range(first, last + 1)
    ), output


@pytest.mark.serial_lean
def test_common_report_certificate_and_connected_support(tmp_path: Path) -> None:
    probe = import_module("specs.ontology-bridge.reference_probe")
    source, names = probe.render()
    expected = tuple(
        f"OntologyReplay.{key}"
        for key in (
            "minimumCost_report_bounds",
            "reportShift_identity",
            "reportShift_nonneg",
            "futureLoss_report_bounds",
            "futureLoss_one_tilt",
            "reportShift_cascade",
            "report_equalizer",
            "perfect_loss_connected",
        )
    )
    expected += _expected_case("MixedOriginal") + _expected_case("MixedSwap")
    expected += tuple(
        f"OntologyReplay.MixedSwap.{key}"
        for key in (
            "fineReference",
            "fineError",
            "coarseReference",
            "coarseError",
            "lowerProduct",
            "upperProduct",
            "strictAtOneReference",
            "halfDivergence",
            "trialGap",
            "exactBoundary",
            "optimizedCriterion",
        )
    )
    scope = "OntologyReplay.MixedSwap.ClosedForm"
    expected += (f"{scope}.covers", f"{scope}.constant_product")
    expected += tuple(
        f"{scope}.Weights.{name}"
        for name in (
            "fine_profile",
            "cell_profile",
            "fine_minimum",
            "cell_minimum",
            "coefficients",
            "trial_identity",
            "trial_bound",
            "separation",
            "shared_loss",
            "split_loss",
            "fair_bound",
        )
    )
    expected += (f"{scope}.solve",)
    assert names == expected and len(set(names)) == 59
    _compile(tmp_path, source, expected)


@pytest.mark.serial_lean
def test_lean_rejects_a_wrong_common_reference(tmp_path: Path) -> None:
    """A normalized but permuted external reference breaks both equalizers."""
    probe = import_module("specs.ontology-bridge.reference_probe")
    source, _ = probe.render()
    before, body = source.split("def referenceLaw :", 1)
    law = "![(200 / 569), (225 / 569), (144 / 569)]"
    assert body.count(law) == 1
    wrong = "![(225 / 569), (200 / 569), (144 / 569)]"
    bad = before + "def referenceLaw :" + body.replace(law, wrong, 1)
    result = _run_probe(tmp_path, bad)
    output = result.stdout + result.stderr
    assert result.returncode != 0, output
    errors = [line for line in output.splitlines() if ": error" in line]
    assert errors and all("unsolved goals" in line for line in errors), output
    for level in ("fine", "coarse"):
        first = bad[: bad.index(f"theorem {level}Reference")].count("\n") + 1
        last = bad[: bad.index(f"theorem {level}Error")].count("\n")
        assert any(
            f"ResolutionConsumer.lean:{n}:" in line
            for n in range(first, last + 1)
            for line in errors
        ), output


@pytest.mark.serial_lean
def test_lean_rejects_fine_coefficient_in_cell_profile(tmp_path: Path) -> None:
    """Even with the correct minimum, using the full report KL is unsound."""
    probe = import_module("specs.ontology-bridge.reference_probe")
    source, _ = probe.render()
    prefix, statement = source.split("theorem cell_profile ", 1)
    # Stop after this proof so downstream uses of its type cannot be
    # responsible for the rejection.
    statement, _ = statement.split("private theorem from_profile ", 1)
    term = "3 / 2 * finiteKL b w.h"
    assert statement.count(term) == 1
    changed = statement.replace(term, "2 * finiteKL b w.h")
    bad = prefix + "theorem cell_profile " + changed
    first, last = prefix.count("\n") + 1, bad.count("\n")
    bad += "end Weights\nend OntologyReplay.MixedSwap.ClosedForm\nend\n"
    result = _run_probe(tmp_path, bad)
    output = result.stdout + result.stderr
    errors = [line for line in output.splitlines() if ": error" in line]
    assert result.returncode != 0 and errors, output
    assert all(
        "unsolved goals" in line
        and any(f"ResolutionConsumer.lean:{n}:" in line for n in range(first, last + 1))
        for line in errors
    ), output


def _table_checks(namespace, data, **extra) -> str:
    """Read the Bayesian lift from the joint state-cell law independently."""

    def term(x):
        if isinstance(x, (list, tuple)):
            return "![" + ", ".join(map(term, x)) + "]"
        v = Q(x)
        return str(v) if v.denominator == 1 else f"({v})"

    rows = []
    for column in zip(*data["grouping"], strict=True):
        masses = [Q(r) * Q(w) for r, w in zip(data["prediction"], column, strict=True)]
        total = sum(masses)
        # The exchange extends the predictive reverse by the forecast on
        # a null cell. Check that row too, even though its trial mass is zero.
        rows.append([m / total for m in masses] if total else data["prediction"])
    checks = [""]
    for key, law in {
        "prediction": data["prediction"],
        "preferences": data["preference"],
        "sensor": data["channel"],
        "cells": data["grouping"],
        "expansion": rows,
        **extra,
    }.items():
        target = f"OntologyReplay.{namespace}.{key}.mass"
        checks.append(f"example : {target} = {term(law)} := rfl")
    return "\n".join(checks) + "\n"


def _algebraic_probe():
    return import_module("specs.ontology-bridge.algebraic_probe")


@pytest.mark.serial_lean
def test_algebraic_minima_and_exact_penalty_bands(tmp_path: Path) -> None:
    names = (
        "OntologyReplay.marginal_profile",
        "OntologyReplay.row_optimum",
        "OntologyReplay.Roots.partition_root",
        "OntologyReplay.Roots.fine_root",
        "OntologyReplay.Roots.cell_root",
        "OntologyReplay.partition_posterior.Algebra.fine_optimum",
        "OntologyReplay.partition_posterior.Algebra.cell_forecast",
        "OntologyReplay.partition_posterior.Algebra.pooled_sensor",
        "OntologyReplay.partition_posterior.Algebra.coarse_optimum",
        "OntologyReplay.partition_posterior.Algebra.minimum_gap",
        "OntologyReplay.overlap_asymmetric.FineRoot.optimum",
        "OntologyReplay.overlap_asymmetric.CellRoot.optimum",
        "OntologyReplay.overlap_asymmetric.minimum_gap",
        "OntologyReplay.partition_posterior.Algebra.certified",
        "OntologyReplay.overlap_asymmetric.certified",
        "OntologyReplay.partition_posterior.Algebra.penalty_band",
        "OntologyReplay.overlap_asymmetric.penalty_band",
    )
    path = ROOT / "specs/ontology-bridge/fixtures/formal-exchange.json"
    cases = json.loads(path.read_bytes())["examples"]
    source, declared = _algebraic_probe().render()
    assert declared == names and len(set(declared)) == 17
    for name in ("partition-posterior", "partition-mismatch", "partition-predictive"):
        source += _table_checks("partition_posterior", cases[name]["inputs"])
    source += _table_checks("overlap_asymmetric", cases["overlap-asymmetric"]["inputs"])
    # Require unconditional rational bounds on the actual two infima.
    for case, fragment, scale, lower in (
        ("partition_posterior", "Algebra.", 2, 2360352651103868096925025989),
        ("overlap_asymmetric", "", 3, 1778236494201096822288059532),
    ):
        source += f"""
namespace OntologyReplay.{case}
example : LogBand {scale}
    (minimumCost 0 (cells.predictive prediction) (sensor.comp expansion) preferences -
      minimumCost 0 prediction sensor preferences)
    ({lower} / 10 ^ 27) ({lower + 1} / 10 ^ 27) :=
  {fragment}penalty_band
end OntologyReplay.{case}
"""
    _compile(tmp_path, source, names)


@pytest.mark.serial_lean
def test_lean_rejects_shifted_root_brackets(tmp_path: Path) -> None:
    """Move each bracket by one last-place unit, retaining its width."""
    source, _ = _algebraic_probe().render()
    end = "end OntologyReplay.Roots\nend\n"
    source = source.split(end, 1)[0] + end
    lines = []
    for name, n in (
        ("partition_root", 812198440869924696939737855655),
        ("fine_root", 530977063893708400208394451277),
        ("cell_root", 509354087344991832668154347906),
    ):
        start = source.index("theorem " + name)
        target = source.index(" := by", start)
        lines.append(source[:target].count("\n") + 1)
        for i in (n + 1, n):
            assert source.count(str(i)) == 1
            source = source.replace(str(i), str(i + 1))
    result = _run_probe(tmp_path, source)
    output = result.stdout + result.stderr
    errors = [line for line in output.splitlines() if ": error" in line]
    assert result.returncode == 1 and len(errors) == len(lines), output
    assert all("unsolved goals" in e for e in errors), output
    assert output.count("case ha") == len(lines), output
    for line in lines:
        assert any(f"ResolutionConsumer.lean:{line}:" in e for e in errors), output


def _tick_probe():
    return import_module("specs.ontology-bridge.tick_probe")


@pytest.mark.serial_lean
def test_lean_pins_both_reversal_crossings_for_the_reviewed_trials(
    tmp_path: Path,
) -> None:
    names = (
        "OntologyReplay.Tick.log_range",
        "OntologyReplay.Tick.log_reciprocal",
        "OntologyReplay.Tick.partition_loss",
        "OntologyReplay.Tick.asymmetric_loss",
        "OntologyReplay.Tick.certify",
        "OntologyReplay.partition_posterior.Crossing.trial_score",
        "OntologyReplay.partition_posterior.Crossing.trial_crossings",
        "OntologyReplay.partition_posterior.Crossing.predictive_score",
        "OntologyReplay.partition_posterior.Crossing.predictive_crossings",
        "OntologyReplay.overlap_asymmetric.Crossing.trial_score",
        "OntologyReplay.overlap_asymmetric.Crossing.trial_crossings",
        "OntologyReplay.Tick.overlap_blind.reversal",
        "OntologyReplay.Tick.overlap_revealing.noReversal",
        "OntologyReplay.Tick.revealing_optimum.noReversal",
        "OntologyReplay.Tick.null_cell.noReversal",
    )
    source, declared = _tick_probe().render()
    assert declared == names
    cases = json.loads(
        (ROOT / "specs/ontology-bridge/fixtures/formal-exchange.json").read_bytes()
    )["examples"]
    # Bind the actual inputs, lift and choice of cell trial, then pin the
    # exact claim from a second consumer independent of the tick finder.
    for key, namespace, trial, state, left, right in (
        ("partition-posterior", "partition_posterior", "trial", 0, 48670216, 79870888),
        ("partition-mismatch", "partition_posterior", "trial", 0, 48670216, 79870888),
        (
            "partition-predictive",
            "partition_posterior",
            "predictive",
            0,
            71240719,
            79870888,
        ),
        ("overlap-asymmetric", "overlap_asymmetric", "trial", 1, 39042005, 39292348),
    ):
        data = cases[key]["inputs"]
        joint = tuple(map(Q, data["joint"]))
        assert tuple(w / sum(joint) for w in joint) == tuple(map(Q, data["prediction"]))
        source += _table_checks(
            namespace, data, **{f"Crossing.{trial}": data["candidate"]}
        )
        source += f"""
namespace OntologyReplay.{namespace}
open Tick
example : Bracketed prediction (FiniteLaw.pointMass {state}) cells expansion sensor
    preferences Crossing.{trial}
    (tick {left} (by decide)) (tick {left + 1} (by decide))
    (tick {right} (by decide)) (tick {right + 1} (by decide)) :=
  Crossing.{trial}_crossings
end OntologyReplay.{namespace}
"""
    empty = ("null-cell", "revealing-optimum", "overlap-revealing")
    for key in ("overlap-blind", *empty):
        data = cases[key]["inputs"]
        joint = tuple(map(Q, data["joint"]))
        ns = "Tick." + key.replace("-", "_")
        source += _table_checks(
            ns,
            data,
            posterior=[w / sum(joint) for w in joint],
            candidate=data["candidate"],
        )
        source += f"""
namespace OntologyReplay.{ns}
open OntologyReplay.Recognition
"""
        if key in empty:
            source += """
example (q : FiniteLaw (Fin 2)) (hq : Supported q posterior) (s : ℝ) :
    let z := gapsAt q posterior prediction cells expansion sensor preferences candidate s
    ¬ z.1 * z.2 < 0 := noReversal q hq s
"""
        else:
            source += """
example (s : ℝ) (t : Parameter) :
    let z := gapsAt (along posterior (FiniteLaw.pointMass 0) t) posterior prediction
      cells expansion sensor preferences candidate s
    (z.1 = 0 ↔ t = 1) ∧ (z.2 = 0 ↔ t = 0) ∧
      (z.1 * z.2 < 0 ↔ 0 < t ∧ t < 1) := reversal s t
"""
        source += f"end OntologyReplay.{ns}\n"
    _compile(tmp_path, source, names)


@pytest.mark.serial_lean
def test_lean_rejects_a_shifted_crossing_with_recomputed_log_bounds(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Feed a well-formed but false adjacent bracket to the proof generator."""
    probe = _tick_probe()
    path = probe.crossings.path

    def shifted(case):
        row = path(case)
        if row["end"] == ["0.39292348", "0.39292349"]:
            return {**row, "end": ["0.39292349", "0.39292350"]}
        return row

    monkeypatch.setattr(probe.crossings, "path", shifted)
    source, _ = probe.render()
    start = source.index("namespace overlap_asymmetric.Crossing")
    assert "(tick 39292350 (by decide))" in source[start:]
    point = source.index(
        "linarith only", source.index("rw [best, asymmetric_loss]", start)
    )
    line = source[:point].count("\n") + 1
    result = _run_probe(tmp_path, source)
    output = result.stdout + result.stderr
    errors = [s for s in output.splitlines() if ": error" in s]
    assert result.returncode == 1 and len(errors) == 1, output
    assert f"ResolutionConsumer.lean:{line}:" in errors[0], output
    assert "linarith failed" in output, output


def _pinned_recognition_inputs() -> str:
    """Check the elaborated probability tables independently of the generator.

    Two controls have the same signs but different cell trials. Bind each
    Lean namespace to the fixture and only substitute the documented q.
    Reconstruct the Bayesian lift from the joint law of states and cells.
    """
    path = ROOT / "specs/ontology-bridge/fixtures/formal-exchange.json"
    cases = json.loads(path.read_bytes())["examples"]
    partition = ("0", "3/5", "2/5")
    expected = {
        "AsymmetricWitness": ("overlap-asymmetric", ("7/10", "1/15", "7/30")),
        "BlindWitness": ("overlap-blind", ("3/4", "1/4")),
        "PartitionWitness": ("partition-posterior", partition),
        "PredictiveWitness": ("partition-predictive", partition),
    }

    checks = []
    for namespace, (name, q) in expected.items():
        data = cases[name]["inputs"]
        j = tuple(map(Q, data["joint"]))
        assert sum(j) == Q(1, 2)
        checks.append(
            _table_checks(
                namespace,
                data,
                posterior=[2 * w for w in j],
                trial=q,
                candidate=data["candidate"],
            )
        )
    return "".join(checks)


# Independent consumers pin the direction of both gaps and the open endpoints.
_REVERSAL_READER = """

namespace ReversalReader
open FEP FEP.StateResolution OntologyReplay.Recognition
variable {S Z : Type*} [Fintype S] [Fintype Z]

example (p q : FiniteLaw S) (C : FiniteKernel S Z)
    (support : Supported q p) (lo hi : ℝ)
    (h₀ : 0 ≤ lo) (h₁ : lo < hi) (h₂ : hi ≤ discarded q p C) :
    ∃ a b : Set.Icc (0 : ℝ) 1, a < b ∧
      discarded (along p q a) p C = lo ∧ discarded (along p q b) p C = hi ∧
      ∀ t : Set.Icc (0 : ℝ) 1,
        (lo - discarded (along p q t) p C < 0 ∧ 0 < hi - discarded (along p q t) p C)
          ↔ a < t ∧ t < b :=
  strict_band p q C support lo hi h₀ h₁ h₂

example (p q : FiniteLaw S) (C : FiniteKernel S Z)
    (hq : Supported q p) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∃ r : ℚ, ∃ hr : (r : ℝ) ∈ Set.Ioo 0 1,
      discarded (along p q ⟨r, Set.mem_Icc_of_Ioo hr⟩) p C ∈ Set.Ioo (min x y) (max x y)) ↔
        x ≠ y ∧ min x y < discarded q p C :=
  rational_reversal_iff p q C hq x y hx hy

end ReversalReader
"""


def _recognition_probe():
    return import_module("specs.ontology-bridge.recognition_probe")


@pytest.mark.serial_lean
def test_recognition_range_and_perfect_reports(tmp_path: Path) -> None:
    names = tuple(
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
    )
    source, declared = _recognition_probe().render()
    for namespace in (
        "AsymmetricWitness",
        "BlindWitness",
        "PartitionWitness",
        "PredictiveWitness",
    ):
        names += _expected_case(namespace) + (f"OntologyReplay.{namespace}.reversal",)
    assert declared == names and len(set(declared)) == 76
    _compile(tmp_path, source + _pinned_recognition_inputs() + _REVERSAL_READER, names)


@pytest.mark.serial_lean
def test_lean_rejects_including_the_reversal_endpoint(tmp_path: Path) -> None:
    """A point loss equal to the smaller penalty can give only a tie."""
    prefix, proof = (
        _recognition_probe().general().split("theorem reversal_possible ", 1)
    )
    proof = proof.split("end OntologyReplay.Recognition", 1)[0]
    target = "min x y < pointLoss p C i"
    assert proof.count(target) == 1
    bad = (
        prefix
        + "theorem reversal_possible "
        + proof.replace(target, "min x y ≤ pointLoss p C i")
    )
    first, last = prefix.count("\n") + 1, bad.count("\n")
    bad += "end OntologyReplay.Recognition\nend\n"
    result = _run_probe(tmp_path, bad)
    output = result.stdout + result.stderr
    errors = [line for line in output.splitlines() if ": error" in line]
    assert result.returncode != 0 and errors, output
    assert all(
        any(f"ResolutionConsumer.lean:{n}:" in line for n in range(first, last + 1))
        for line in errors
    ), output
    assert "mismatch" in output.lower(), output


@pytest.mark.serial_lean
def test_lean_rejects_both_closed_reversal_endpoints(tmp_path: Path) -> None:
    """Compile both wrong statements with the original proof and require both errors."""
    source = _recognition_probe().general()
    target = "theorem strict_band "
    prefix, theorem = source.split(target)
    theorem = theorem.split("end OntologyReplay.Recognition", 1)[0]
    band = "↔ a < t ∧ t < b"
    assert theorem.count(band) == 1
    wrong = prefix
    lines = []
    for name, changed in (("left", "↔ a ≤ t ∧ t < b"), ("right", "↔ a < t ∧ t ≤ b")):
        wrong += f"theorem closed_{name} " + theorem.replace(band, changed)
        # Only count failure in the final step of the affected proof.
        end = "  exact and_congr mono.lt_iff_lt mono.lt_iff_lt"
        lines.append(wrong[: wrong.rindex(end)].count("\n") + 1)
    wrong += "end OntologyReplay.Recognition\nend\n"
    result = _run_probe(tmp_path, wrong)
    output = result.stdout + result.stderr
    errors = [line for line in output.splitlines() if ": error" in line]
    assert result.returncode == 1 and len(errors) == 2, output
    for line in lines:
        assert any(f"ResolutionConsumer.lean:{line}:" in e for e in errors), output


@pytest.mark.serial_lean
def test_reversal_endpoint_requires_positive_loss_and_correct_inclusion(
    tmp_path: Path,
) -> None:
    """Reject removing positive loss and dropping a strictly reversing endpoint."""
    source = _recognition_probe().general()
    theorem = source.split("theorem reversal_parameter_cases ", 1)[1]
    signature = theorem.split(" := by", 1)[0]
    assert signature.count("U = Set.Ioc a 1") == 1
    weakened = signature.replace("U = Set.Ioc a 1", "U = Set.Ioo a 1")
    source += """
open FEP FEP.StateResolution OntologyReplay.Recognition
variable {S Z : Type*} [Fintype S] [Fintype Z]

example (p q : FiniteLaw S) (C : FiniteKernel S Z) (hq : Supported q p) :
    StrictMono (fun t => discarded (along p q t) p C) := by
  exact along_strictMono p q C hq

"""
    source += f"example {weakened} := by\n"
    source += "  exact reversal_parameter_cases p q C hq x y hx hy\n"
    lines = [
        source[: source.rindex("  exact " + name)].count("\n") + 1
        for name in ("along_strictMono", "reversal_parameter_cases")
    ]
    result = _run_probe(tmp_path, source)
    output = result.stdout + result.stderr
    errors = [line for line in output.splitlines() if ": error" in line]
    assert result.returncode == 1 and len(errors) == 2, output
    for line in lines:
        assert any(f"ResolutionConsumer.lean:{line}:" in e for e in errors), output


def _run_probe(tmp_path: Path, source: str):
    consumer = tmp_path / "ResolutionConsumer.lean"
    consumer.write_text(source, encoding="utf-8")
    return run_lean_compile_probe(
        consumer,
        cwd=ROOT / "lean",
        import_root=tmp_path,
        timeout_s=600,
        executable=lake_executable(
            missing="raise", context="state resolution controls"
        ),
    )


def _compile(tmp_path: Path, source: str, expected: tuple[str, ...]) -> None:
    source += "".join(f"\n#print axioms {name}\n" for name in expected)
    result = _run_probe(tmp_path, source)
    output = result.stdout + result.stderr
    assert result.returncode == 0 and "warning:" not in output.lower(), output
    reports, errors = parse_axiom_output(output, expected=expected)
    assert not errors and set(reports) == set(expected), (errors, output)
    for name, axioms in reports.items():
        assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, (
            name,
            axioms,
        )
