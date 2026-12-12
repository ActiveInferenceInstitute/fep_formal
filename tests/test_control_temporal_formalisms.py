"""Native boundaries for controlled-Markov and temporal-inference families."""

from __future__ import annotations

import re
import subprocess
from pathlib import Path

import pytest

from fep_formal.catalogue.bodies.controlled_markov import BODIES as CONTROL_BODIES
from fep_formal.catalogue.bodies.temporal_inference import BODIES as TEMPORAL_BODIES
from tests._support.lake import lake_executable
from tests._support.lean_module_contract import (
    assert_exposed_module_header,
    exposed_module_body,
)
from tests._support.lean_runner import run_lean_compile_probe

PROJECT_ROOT = Path(__file__).resolve().parents[1]
LEAN_ROOT = PROJECT_ROOT / "lean"
FORMAL_ROOT = PROJECT_ROOT / "src" / "fep_formal" / "formal"

CONTROL_IDS = tuple(f"fep-{number:03d}" for number in range(65, 72))
TEMPORAL_IDS = tuple(f"fep-{number:03d}" for number in range(72, 79))


def _compile(source: Path) -> subprocess.CompletedProcess[str]:
    return run_lean_compile_probe(
        source,
        cwd=LEAN_ROOT,
        timeout_s=300,
        executable=lake_executable(),
    )


_PATH_IMPORTS = ("FepSketches.variational_duality", "FepSketches.decision_risk")


def _temporal_closure(temporal: str) -> str:
    """Rebuild the two owners in one module with the complete direct dependencies."""
    controlled = (FORMAL_ROOT / "controlled_markov.lean").read_text(encoding="utf-8")
    body = exposed_module_body(controlled, ("FepSketches.active_inference",))
    temporal_body = exposed_module_body(
        temporal, ("FepSketches.controlled_markov", *_PATH_IMPORTS)
    )
    imports = ("FepSketches.active_inference", *_PATH_IMPORTS)
    header = "module\n" + "".join(f"public import {module}\n" for module in imports)
    return header + "\n@[expose] public section\n" + body + "\n" + temporal_body


def _foundation_closure(tmp_path: Path, resource: str) -> Path:
    """Materialize a source-only closure without mutating shared projections."""
    source = FORMAL_ROOT / resource
    if resource == "controlled_markov.lean":
        return source
    temporal = source.read_text(encoding="utf-8")
    closure = tmp_path / resource
    closure.write_text(_temporal_closure(temporal), encoding="utf-8")
    return closure


def _topic_closure(tmp_path: Path, topic_id: str, body: str) -> Path:
    """Materialize one topic with its canonical family foundation closure."""
    if topic_id in CONTROL_IDS:
        foundation = (FORMAL_ROOT / "controlled_markov.lean").read_text(
            encoding="utf-8"
        )
        import_line = "import FepSketches.controlled_markov\n"
    else:
        temporal = (FORMAL_ROOT / "temporal_inference.lean").read_text(encoding="utf-8")
        foundation = _temporal_closure(temporal)
        import_line = "import FepSketches.temporal_inference\n"
    assert body.startswith(import_line)
    source = tmp_path / f"{topic_id}.lean"
    source.write_text(
        foundation + "\n" + body.removeprefix(import_line), encoding="utf-8"
    )
    return source


def test_exposed_module_body_keeps_only_the_verified_dependency_body() -> None:
    body = "\nnamespace Example\ndef value : Nat := 1\nend Example\n"
    source = "module\npublic import Mathlib\n\n@[expose] public section\n" + body
    assert exposed_module_body(source, ("Mathlib",)) == body


@pytest.mark.parametrize(
    "source",
    (
        "import Mathlib\n\nnamespace Example\nend Example\n",
        "module\nimport Mathlib\n\n@[expose] public section\n",
        "module\npublic import Mathlib\n\npublic section\n",
        "module\npublic import Other\n\n@[expose] public section\n",
        "module\npublic import Mathlib\n\n@[expose] public section\nimport Other\n",
        "module\npublic import Mathlib\n\n@[expose] public section\nmodule\n",
    ),
)
def test_exposed_module_contract_rejects_changed_scope_or_imports(source: str) -> None:
    with pytest.raises(AssertionError):
        exposed_module_body(source, ("Mathlib",))


def test_temporal_closures_retain_one_outer_module_and_exact_dependencies(
    tmp_path: Path,
) -> None:
    foundation = _foundation_closure(tmp_path, "temporal_inference.lean")
    closures = [foundation]
    for topic_id, body in (
        ("fep-065", CONTROL_BODIES["fep-065"]),
        ("fep-072", TEMPORAL_BODIES["fep-072"]),
    ):
        closures.append(_topic_closure(tmp_path, topic_id, body))
    for closure in closures:
        assert_exposed_module_header(
            closure.read_text(encoding="utf-8"),
            ("FepSketches.active_inference",)
            if closure.name == "fep-065.lean"
            else ("FepSketches.active_inference", *_PATH_IMPORTS),
        )


def test_slice03_body_modules_own_one_exact_ordered_roster() -> None:
    assert tuple(CONTROL_BODIES) == CONTROL_IDS
    assert tuple(TEMPORAL_BODIES) == TEMPORAL_IDS
    assert not (set(CONTROL_BODIES) & set(TEMPORAL_BODIES))


@pytest.mark.parametrize(
    ("topic_id", "body"),
    (*CONTROL_BODIES.items(), *TEMPORAL_BODIES.items()),
)
def test_slice03_bodies_are_standalone_scoped_sources(topic_id: str, body: str) -> None:
    digits = topic_id.removeprefix("fep-")
    assert body.startswith("import FepSketches.")
    assert f"namespace FEP{digits}\n" in body
    assert body.rstrip().endswith(f"end FEP{digits}")
    assert re.search(rf"\btheorem fep{digits}_[A-Za-z0-9_]+", body)
    assert not re.search(r"(?m)^\s*(?:axiom|opaque)\b", body)
    assert not re.search(r"\b(?:sorry|admit)\b", body)


@pytest.mark.parametrize(
    ("resource", "declarations"),
    (
        (
            "controlled_markov.lean",
            (
                "controlledKernel_sum_one",
                "actionBeliefUpdate_reconstruction",
                "reachableBelief_policyValue_eq",
                "softBellmanPartition_pos",
                "softBellmanValue_succ",
                "softBellmanValue_le_actionEnergy",
                "desirabilityStep_nonneg",
                "controlPosterior_sum_one",
                "sophisticatedEFEValue_succ",
                "boolReachablePOMDP_update_sound",
                "twoStageFeedback_changes_action",
                "twoStageFeedback_beats_openLoop",
            ),
        ),
        (
            "temporal_inference.lean",
            (
                "forwardFilter_reconstruction",
                "backwardMessage_nonneg",
                "smoothingNormalizer_map",
                "forwardBackwardSmoothing_factorization",
                "forwardBackwardSmoothing_map",
                "forwardBackwardSmoothing_sum_one",
                "pairedRead_prevalence_identified",
                "pairedRead_sensitivities_identified",
                "smoothingNormalizer_eq_mul_of_specific",
                "pairedRead_prevalence_of_specific",
                "pairedRead_cells_feasible_iff",
                "pairedRead_competing_prevalence_interval",
                "terminalTiltKernel_factorization",
                "terminalTiltJoint_eq_smoothing",
                "terminalTiltJoint_fallback_invariant",
                "terminalTiltSource_null",
                "terminalTiltTwoStep_weight",
                "terminalTiltTwoStepPath_eq_smoothing",
                "terminalTiltTwoStepPath_fallback_invariant",
                "terminalTiltKernel_comp_of_pos",
                "boolTerminalTwoStep_reachable_null_witness",
                "boolTerminalTwoStep_positive_path",
                "boolTerminalTwoStep_distinct_fallbacks",
                "variationalStateUpdate_sum_one",
                "hierarchicalPredictive_eq",
                "modelAverage_sum_one",
                "forward_backward_evidence_agree",
                "boolForwardFilter_true_mass",
                "boolSmoothing_sum_one",
            ),
        ),
    ),
)
def test_slice03_foundations_expose_exact_witness_contracts(
    resource: str, declarations: tuple[str, ...]
) -> None:
    source = (FORMAL_ROOT / resource).read_text(encoding="utf-8")
    for declaration in declarations:
        assert re.search(rf"(?m)^theorem {declaration}\b", source), declaration
    assert not re.search(r"(?m)^\s*(?:axiom|opaque)\b", source)
    assert not re.search(r"\b(?:sorry|admit)\b", source)


def test_soft_bellman_topic_requires_nonempty_actions_and_uses_temperature() -> None:
    foundation = (FORMAL_ROOT / "controlled_markov.lean").read_text(encoding="utf-8")
    body = CONTROL_BODIES["fep-068"]

    assert "[Nonempty Action]" in body
    assert "softBellmanValue_partition_pos" in body
    assert "softBellmanValue_le_actionEnergy" in body
    assert "hTemperature" in body
    assert "∀ action" in body
    assert "softBellmanValue_le_actionEnergy" in foundation


@pytest.mark.serial_lean
@pytest.mark.parametrize(
    "resource", ("controlled_markov.lean", "temporal_inference.lean")
)
def test_slice03_foundations_compile_warning_free(
    tmp_path: Path, resource: str
) -> None:
    result = _compile(_foundation_closure(tmp_path, resource))

    assert result.returncode == 0, result.stdout + result.stderr
    assert "warning:" not in (result.stdout + result.stderr).lower()


@pytest.mark.serial_lean
@pytest.mark.parametrize(
    ("topic_id", "body"),
    (*CONTROL_BODIES.items(), *TEMPORAL_BODIES.items()),
)
def test_slice03_topic_bodies_compile_warning_free(
    tmp_path: Path, topic_id: str, body: str
) -> None:
    result = _compile(_topic_closure(tmp_path, topic_id, body))

    assert result.returncode == 0, result.stdout + result.stderr
    assert "warning:" not in (result.stdout + result.stderr).lower()


@pytest.mark.serial_lean
def test_sparse_efe_policy_scores(tmp_path: Path) -> None:
    probe = tmp_path / "consumer318.lean"
    probe.write_text(
        """import FepSketches.efe_policy_selection

open FEP FEP.ActiveInference FEP.EFEPolicy FEP.FiniteInformation
open scoped ENNReal

variable {P X Y : Type*} [Fintype P] [Fintype X] [Fintype Y]

example (m : GenerativeModel P X Y) (a : P)
    (hs : ∀ y, 0 < predictedOutcome m a y → 0 < m.preferences y) :
    pragmaticCost m a - epistemicValue m a = risk m a + ambiguity m a ∧
      0 ≤ expectedFreeEnergy m a :=
  ⟨expectedFreeEnergy_eq_risk_add_ambiguity_of_relativeSupport m a hs,
   expectedFreeEnergy_nonneg_of_relativeSupport m a hs⟩

example [DecidableEq Y] (m : GenerativeModel P X Y) (a : P)
    (hs : ∀ y, 0 < predictedOutcome m a y → 0 < m.preferences y) :
    expectedFreeEnergy m a = 0 ↔
      predictedOutcome m a = m.preferences ∧
        ∀ x, 0 < predictedState m a x →
          ∃ y, m.likelihood.row x = FiniteLaw.pointMass y :=
  expectedFreeEnergy_eq_zero_iff_of_relativeSupport m a hs

example : expectedFreeEnergy (sparseEFEModel false sparseGibbsPrior) () = 0 :=
  sparseEFE_supported false

example : expectedFreeEnergy (sparseEFEModel true sparseGibbsPrior) () = Real.log 2 :=
  sparseEFE_supported true

example : extendedExpectedFreeEnergy (sparseEFEModel true sparseGibbsPrior) () =
    ENNReal.ofReal (Real.log 2) := by
  rw [extendedExpectedFreeEnergy_eq_of_relativeSupport, sparseEFE_supported]
  · rfl
  · intro y hy
    rw [sparseEFE_prediction] at hy
    exact hy

example : let m := sparseEFEModel false (FiniteLaw.pointMass 0)
    pragmaticCost m () = 0 ∧ expectedFreeEnergy m () = -Real.log 2 ∧
    expectedFreeEnergy m () < 0 ∧ extendedExpectedFreeEnergy m () = ∞ :=
  sparseEFE_forbidden

-- Compare posterior updates with the existing repeated open-loop score.
example :
    cumulativeExpectedFreeEnergy
      (sensingModel fairBoolLaw FiniteKernel.identity fairBoolLaw) [(), ()] = 0 ∧
    FEP.PolicyTrees.historySum (fun _ : Unit => FiniteKernel.identity)
      (fun _ => fairBoolLaw) (adaptiveEFE (fun _ => fairBoolLaw))
      2 repeatBitTree [] fairBoolLaw = Real.log 2 :=
  ⟨repeatBit_information_and_efe.2.2.2, repeatBit_information_and_efe.2.2.1⟩

#print axioms FEP.EFEPolicy.entropy_eq_zero_iff_pointMass
#print axioms FEP.EFEPolicy.conditionalEntropy_eq_zero_iff_pointMass
#print axioms FEP.EFEPolicy.epistemicValue_eq_entropy_sub_ambiguity_sparse
#print axioms FEP.EFEPolicy.expectedFreeEnergy_eq_risk_add_ambiguity_of_relativeSupport
#print axioms FEP.EFEPolicy.expectedFreeEnergy_nonneg_of_relativeSupport
#print axioms FEP.EFEPolicy.expectedFreeEnergy_eq_zero_iff_of_relativeSupport
#print axioms FEP.EFEPolicy.extendedExpectedFreeEnergy_eq_of_relativeSupport
#print axioms FEP.EFEPolicy.extendedExpectedFreeEnergy_eq_top_iff
#print axioms FEP.EFEPolicy.sparseEFE_prediction
#print axioms FEP.EFEPolicy.sparseEFE_ambiguity
#print axioms FEP.EFEPolicy.sparseEFE_supported
#print axioms FEP.EFEPolicy.sparseEFE_forbidden
""",
        encoding="utf-8",
    )
    result = _compile(probe)
    output = result.stdout + result.stderr
    assert result.returncode == 0, output
    assert "warning:" not in output.lower()
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    assert len(reports) == 12, output
    for report in reports:
        assert {item.strip() for item in report.split(",")} <= {
            "propext",
            "Classical.choice",
            "Quot.sound",
        }, output


@pytest.mark.serial_lean
def test_endpoint_bridge_consumer(tmp_path: Path) -> None:
    probe = tmp_path / "endpoint_bridge_consumer.lean"
    probe.write_text(
        """import FepSketches.temporal_inference

open FEP FEP.TemporalInference.Bridge FEP.FiniteInformation

example (q : FiniteLaw (Fin 3 → Bool))
    (h : Coupling (q.map endpoints) bitCoupling.fstMarginal bitCoupling.sndMarginal)
    (hs : ∀ ω, q ω ≠ 0 → 0 < bitReference ω) :
    finiteKL bitCoupling (bitReference.map endpoints) ≤ finiteKL q bitReference := by
  have opt := bridge_minimum bitReference endpoints bit_reference_pos
    (a := bitCoupling.fstMarginal) (b := bitCoupling.sndMarginal) ⟨rfl, rfl⟩ bit_scaling.1
  rw [← opt.2.1]
  exact (opt.2.2.1 q h hs).1

example (F : Fin 2 → FiniteLaw Bool) :=
  markov_realization (FiniteLaw.uniform : FiniteLaw Bool)
    ![flipKernel (1/6) (by norm_num) (by norm_num), flipKernel (1/4) (by norm_num) (by norm_num)]
    bit_reference_pos bit_scaling.1 F

#check FEP.TemporalInference.WeightedPath.row_fallback_invariant
#check FEP.TemporalInference.WeightedPath.unique_optimum
#check FEP.TemporalInference.WeightedPath.bellman

#print axioms FEP.TemporalInference.Bridge.scaling_exists
#print axioms FEP.TemporalInference.Bridge.potentials_unique
#print axioms FEP.TemporalInference.Bridge.lift_map
#print axioms FEP.TemporalInference.Bridge.lift_supported
#print axioms FEP.TemporalInference.Bridge.det_map
#print axioms FEP.TemporalInference.Bridge.conditional_lift
#print axioms FEP.TemporalInference.Bridge.endpoint_chain
#print axioms FEP.TemporalInference.Bridge.lift_kl
#print axioms FEP.TemporalInference.Bridge.scaled_mass
#print axioms FEP.TemporalInference.Bridge.path_pythagoras
#print axioms FEP.TemporalInference.Bridge.bridge_minimum
#print axioms FEP.TemporalInference.Bridge.endpoint_product
#print axioms FEP.TemporalInference.Bridge.markov_realization
#print axioms FEP.TemporalInference.Bridge.bit_endpoints
#print axioms FEP.TemporalInference.Bridge.bit_reference_pos
#print axioms FEP.TemporalInference.Bridge.bit_scaling
#print axioms FEP.TemporalInference.Bridge.middle_given_ends
#print axioms FEP.TemporalInference.Bridge.identity_infeasible
""",
        encoding="utf-8",
    )
    result = run_lean_compile_probe(
        probe,
        cwd=Path(__file__).resolve().parents[1] / "lean",
        executable=lake_executable(),
        timeout_s=300,
    )
    output = result.stdout + result.stderr
    assert result.returncode == 0, output
    assert "warning:" not in output.lower()
    names = re.findall(r"(?m)^#print axioms (.+)$", probe.read_text(encoding="utf-8"))
    assert len(names) == 18
    for name in names:
        match = re.search(
            rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", output
        )
        assert match, output
        assert {a.strip() for a in match[1].split(",")} <= {
            "propext",
            "Classical.choice",
            "Quot.sound",
        }


@pytest.mark.serial_lean
def test_sinkhorn_bit_consumer(tmp_path: Path) -> None:
    """Check the first rescaling, its marginal defect and exact TV limit."""
    source = tmp_path / "SinkhornBitConsumer.lean"
    source.write_text(
        """import FepSketches.variational_duality
import FepSketches.temporal_inference
namespace FEP.TemporalInference
open FEP
namespace Bridge

open FEP.VariationalDuality.Sinkhorn Filter Topology

theorem bit_fst_pos (i : Bool) : 0 < bitCoupling.fstMarginal i := by
  cases i <;> norm_num [FiniteLaw.fstMarginal, bitCoupling, Fintype.sum_bool]

theorem bit_snd_pos (j : Bool) : 0 < bitCoupling.sndMarginal j := by
  cases j <;> norm_num [FiniteLaw.sndMarginal, bitCoupling, Fintype.sum_bool]

/-- The first update fixes the row marginal and misses the column target. -/
theorem bit_first_rescaling :
    let P := FEP.VariationalDuality.Sinkhorn.law (bitReference.map endpoints)
      bitCoupling.fstMarginal bitCoupling.sndMarginal bit_reference_pos bit_fst_pos bit_snd_pos 1
    P (false,false) = 10/39 ∧ P (false,true) = 5/39 ∧
      P (true,false) = 8/39 ∧ P (true,true) = 16/39 ∧
      P.sndMarginal false = 6/13 ∧ P.sndMarginal ≠ bitCoupling.sndMarginal := by
  intro P
  have h (i j : Bool) :
      P (i,j) = (if i = j then 2/6 else 1/6) *
        (bitCoupling.fstMarginal i / ∑ y : Bool, (if i = y then (2:ℝ)/6 else 1/6)) := by
    change rowStep bitCoupling.fstMarginal (bitReference.map endpoints).mass (i,j) = _
    simp only [rowStep, bit_endpoints]
  have hc : P.sndMarginal false = 6/13 := by
    norm_num [FiniteLaw.sndMarginal, Fintype.sum_bool, h, FiniteLaw.fstMarginal, bitCoupling]
  have hne : P.sndMarginal ≠ bitCoupling.sndMarginal := by
    intro he
    rw [he] at hc
    norm_num [FiniteLaw.sndMarginal, bitCoupling, Fintype.sum_bool] at hc
  refine ⟨?_, ?_, ?_, ?_, hc, hne⟩ <;>
    norm_num [h, FiniteLaw.fstMarginal, bitCoupling, Fintype.sum_bool]

theorem bit_sinkhorn_converges :
    Tendsto (fun n ↦ tv (FEP.VariationalDuality.Sinkhorn.law (bitReference.map endpoints)
      bitCoupling.fstMarginal bitCoupling.sndMarginal bit_reference_pos bit_fst_pos bit_snd_pos n)
      bitCoupling) atTop (𝓝 0) := by
  obtain ⟨hu, hv, hs⟩ := bit_scaling.1
  exact tendsto_tv _ _ _ _ _ _ _ rfl rfl _ _ hu hv hs

theorem bit_path_converges :
    Tendsto (fun n => tv
      (lift bitReference endpoints bit_reference_pos
        (law (bitReference.map endpoints) bitCoupling.fstMarginal bitCoupling.sndMarginal
          bit_reference_pos bit_fst_pos bit_snd_pos n))
      (lift bitReference endpoints bit_reference_pos bitCoupling)) atTop (𝓝 0) :=
  lift_converges bitReference endpoints bit_reference_pos bit_fst_pos bit_snd_pos
    ⟨rfl, rfl⟩ bit_scaling.1

end Bridge
end FEP.TemporalInference
#print axioms FEP.TemporalInference.Bridge.lift_tv
#print axioms FEP.TemporalInference.Bridge.lift_converges
#print axioms FEP.TemporalInference.Bridge.bit_path_converges
#print axioms FEP.TemporalInference.Bridge.bit_first_rescaling
#print axioms FEP.TemporalInference.Bridge.bit_sinkhorn_converges
#print axioms FEP.VariationalDuality.Sinkhorn.scaling_minimizes
#print axioms FEP.VariationalDuality.Sinkhorn.telescope
#print axioms FEP.VariationalDuality.Sinkhorn.tendsto_entry
#print axioms FEP.VariationalDuality.Sinkhorn.tendsto_tv
#print axioms FEP.VariationalDuality.Sinkhorn.diagonal_cycle
#print axioms FEP.VariationalDuality.Sinkhorn.diagonal_infeasible
""",
        encoding="utf-8",
    )
    result = _compile(source)
    output = result.stdout + result.stderr
    assert result.returncode == 0, output
    assert "warning:" not in output.lower()
    assert "sorryAx" not in output
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    assert len(reports) == 11, output
    for report in reports:
        assert {item.strip() for item in report.split(",")} <= {
            "propext",
            "Classical.choice",
            "Quot.sound",
        }, output
