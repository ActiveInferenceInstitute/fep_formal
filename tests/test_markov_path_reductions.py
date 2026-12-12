"""Actual finite-path marginal reductions and reversible endpoint KL contracts."""

from __future__ import annotations

import re
from pathlib import Path

import pytest

from fep_formal.lean_source import lean_code_without_comments
from tests._support.lake import lake_executable
from tests._support.lean_runner import run_lean_compile_probe

ROOT = Path(__file__).resolve().parents[1]
FOUNDATION = ROOT / "src/fep_formal/formal/path_thermodynamics.lean"
COMPOSITION = ROOT / "src/fep_formal/formal/compositions/thermo_geometry.lean"
NEW_FOUNDATION_THEOREMS = (
    "markovPathLaw_sum_snoc",
    "markovPathLaw_sum_coordinate",
    "markovPathLaw_sum_stage",
    "markovPathLaw_map_coordinate",
    "markovPathLaw_map_stage",
    "entropyProduction_markov_marginal_decomposition",
    "kernelPower_predictive_pos",
    "entropyProduction_markov_stationary_horizon",
    "pathwiseEntropyProduction_markov_reversible",
    "entropyProduction_markov_reversible_KL_drop",
    "biasedCycle_entropyProduction_horizon",
    "biasedCycle_entropyProduction_horizon_pos",
    "entropyProduction_markov_adjoint_KL_drop",
    "entropyProduction_markov_adjoint_split",
    "entropyProduction_markov_costs_nonneg",
    "entropyProduction_markov_eq_adjoint_iff",
    "entropyProduction_markov_adjoint_zero_iff",
    "biasedCycle_transient_costs_pos",
)
BRIDGE = "fep099_markov_path_KL_drop_reduction"


def _declaration(source: str, name: str) -> str:
    code = lean_code_without_comments(source)
    match = re.search(
        rf"(?ms)^theorem {re.escape(name)}\b.*?(?=^theorem |^private theorem |^end |\Z)",
        code,
    )
    assert match is not None, name
    return match[0]


def test_actual_marginals_use_existing_path_law_and_kernel_powers() -> None:
    source = FOUNDATION.read_text()
    for name in NEW_FOUNDATION_THEOREMS:
        assert len(re.findall(rf"(?m)^theorem {name}\b", source)) == 1
    coordinate = _declaration(source, "markovPathLaw_map_coordinate")
    stage = _declaration(source, "markovPathLaw_map_stage")
    assert ".map (fun path => path t)" in coordinate
    assert "(kernelPower kernel t.val).predictive initial" in coordinate
    assert "(fun path => (path t.castSucc, path t.succ))" in stage
    assert "kernel.joint ((kernelPower kernel t.val).predictive initial)" in stage
    for statement in (coordinate.partition(":= by")[0], stage.partition(":= by")[0]):
        assert "(h" not in statement
        assert "FiniteLaw S" in statement
    snoc = _declaration(source, "markovPathLaw_sum_snoc")
    assert "markovPathMass_snoc" in snoc
    assert "Fin.snocEquiv" in snoc
    assert "induction n" in _declaration(source, "markovPathLaw_sum_coordinate")
    assert "induction n" in _declaration(source, "markovPathLaw_sum_stage")


def test_mean_production_reduces_to_actual_endpoint_and_stage_laws() -> None:
    source = FOUNDATION.read_text()
    reduction = _declaration(source, "entropyProduction_markov_marginal_decomposition")
    assert (
        "crossEntropy ((kernelPower kernel n).predictive initial) final - entropy initial"
        in reduction
    )
    assert "∑ t : Fin n, ∑ source, ∑ target," in reduction
    assert "Real.log (kernel source target / reverse target source)" in reduction
    assert "entropyProduction_markov_decomposition" in reduction
    assert "markovPathLaw_sum_coordinate" in reduction
    assert "markovPathLaw_sum_stage" in reduction
    assert all(
        premise in reduction
        for premise in ("hInitial", "hFinal", "hKernel", "hReverse")
    )


def test_reversible_drop_requires_the_actual_forward_endpoint() -> None:
    source = FOUNDATION.read_text()
    drop = _declaration(source, "entropyProduction_markov_reversible_KL_drop")
    statement = drop.partition(":= by")[0]
    assert "(actual stationary : FiniteLaw S)" in statement
    assert "(hReversible : IsReversible stationary kernel)" in statement
    assert "((kernelPower kernel n).predictive actual) n)" in statement
    assert "finiteKL actual stationary -" in statement
    assert "finiteKL ((kernelPower kernel n).predictive actual) stationary" in statement
    assert "(final :" not in statement
    assert "kernelPower_predictive_pos" in drop
    assert "pathwiseEntropyProduction_markov_reversible" in drop
    assert "markovPathLaw_sum_coordinate" in drop
    pathwise = _declaration(source, "pathwiseEntropyProduction_markov_reversible")
    assert "markovReverseMass_reversedKernel" in pathwise
    assert "reversedKernel_eq_of_reversible" in pathwise


def test_arbitrary_horizon_witness_and_qualified_fep099_bridge() -> None:
    source = FOUNDATION.read_text()
    witness = _declaration(source, "biasedCycle_entropyProduction_horizon")
    positive = _declaration(source, "biasedCycle_entropyProduction_horizon_pos")
    assert "(n : ℝ) * (Real.log 2 / 4)" in witness
    assert "entropyProduction_markov_stationary_horizon" in witness
    assert "(hn : 0 < n)" in positive
    assert "biasedCycle_entropyProduction_horizon" in positive
    bridge = _declaration(COMPOSITION.read_text(), BRIDGE)
    assert "(kernel.predictive actual) 1)" in bridge
    assert "entropyProduction_markov_reversible_KL_drop" in bridge
    assert "fep_fep099.FEP099.fep099_reversibleChain_oneStep_KL_dissipation" in bridge
    for path in (FOUNDATION, COMPOSITION):
        code = lean_code_without_comments(path.read_text())
        assert code.startswith("module\npublic import ")
        assert "@[expose] public section" in code
        assert not re.search(r"\b(?:sorry|admit|axiom|opaque)\b", code)


_ADJOINT_PROBE = r"""

example (K : FiniteKernel Bool Bool) (p q : FiniteLaw Bool)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hK : ∀ i j, 0 < K i j)
    (h : IsReversible q K) (n : ℕ) :
    entropyProduction (markovPathProtocol K p K ((kernelPower K n).predictive p) n) =
      finiteKL p q - finiteKL ((kernelPower K n).predictive p) q := by
  have hDrop := entropyProduction_markov_adjoint_KL_drop K p q hp hq hK
    (isInvariant_of_isReversible q K h) n
  rw [reversedKernel_eq_of_reversible q K hq h] at hDrop
  exact hDrop

example (n : ℕ) :
    let π : FiniteLaw (Fin 3) := FiniteLaw.uniform
    let adj := reversedKernel π biasedCycleKernel
      (fun _ => by simp [π, FiniteLaw.uniform]) biasedCycle_invariant
    entropyProduction (markovPathProtocol biasedCycleKernel π adj π n) = 0 ∧
    entropyProduction (markovPathProtocol biasedCycleKernel π biasedCycleKernel π n) =
      (n : ℝ) * (Real.log 2 / 4) :=
  ⟨entropyProduction_markov_reversedKernel_zero _ _ _ _ n,
    biasedCycle_entropyProduction_horizon n⟩

example (n : ℕ) (hn : 0 < n) :
    let π : FiniteLaw (Fin 3) := FiniteLaw.uniform
    let adj := reversedKernel π biasedCycleKernel
      (fun _ => by simp [π, FiniteLaw.uniform]) biasedCycle_invariant
    (∑ t : Fin n, conditionalKL ((kernelPower biasedCycleKernel t.val).predictive π)
      biasedCycleKernel adj) > 0 := by
  have hp : ∀ i, 0 < (FiniteLaw.uniform : FiniteLaw (Fin 3)) i := by simp [FiniteLaw.uniform]
  have hSplit := entropyProduction_markov_adjoint_split biasedCycleKernel FiniteLaw.uniform
    FiniteLaw.uniform hp hp biasedCycleKernel_pos biasedCycle_invariant n
  rw [show (kernelPower biasedCycleKernel n).predictive FiniteLaw.uniform = FiniteLaw.uniform from
        isInvariant_kernelPower _ _ biasedCycle_invariant n,
    entropyProduction_markov_reversedKernel_zero, zero_add] at hSplit
  exact (biasedCycle_entropyProduction_horizon_pos n hn).trans_eq hSplit

example :
    let p := biasedCycleKernel.row 2
    let π : FiniteLaw (Fin 3) := FiniteLaw.uniform
    let adj := reversedKernel π biasedCycleKernel
      (fun _ => by simp [π, FiniteLaw.uniform]) biasedCycle_invariant
    entropyProduction (markovPathProtocol biasedCycleKernel p adj p 0) = 0 ∧
    entropyProduction (markovPathProtocol biasedCycleKernel p biasedCycleKernel p 0) = 0 := by
  have hp : ∀ i, 0 < (biasedCycleKernel.row 2) i := biasedCycleKernel_pos 2
  have hπ : ∀ i, 0 < (FiniteLaw.uniform : FiniteLaw (Fin 3)) i := by simp [FiniteLaw.uniform]
  have hDrop := entropyProduction_markov_adjoint_KL_drop biasedCycleKernel (biasedCycleKernel.row 2)
    FiniteLaw.uniform hp hπ biasedCycleKernel_pos biasedCycle_invariant 0
  have hSplit := entropyProduction_markov_adjoint_split biasedCycleKernel (biasedCycleKernel.row 2)
    FiniteLaw.uniform hp hπ biasedCycleKernel_pos biasedCycle_invariant 0
  simp only [kernelPower_zero, FiniteKernel.predictive_identity, sub_self, Fin.sum_univ_zero,
    add_zero] at hDrop hSplit
  exact ⟨hDrop, hSplit.trans hDrop⟩
"""


_WRONG_ENDPOINT_PROBE = r"""
noncomputable def resetKernel : FiniteKernel Bool Bool where
  mass _ state := irreversibleReverse state
  nonneg _ state := irreversibleReverse.nonneg state
  sum_one _ := irreversibleReverse.sum_one

example : IsReversible irreversibleReverse resetKernel := by
  intro source target
  change irreversibleReverse source * irreversibleReverse target =
    irreversibleReverse target * irreversibleReverse source
  ring

-- At horizon zero the actual endpoint is the initial law. Even for a
-- reversible reset kernel, substituting its stationary law gives positive
-- production, whereas the claimed initial-minus-initial KL drop is zero.
example : ¬ entropyProduction (markovPathProtocol resetKernel irreversibleForward
    resetKernel irreversibleReverse 0) =
    finiteKL irreversibleForward irreversibleReverse -
      finiteKL irreversibleForward irreversibleReverse := by
  have hInitial : ∀ state, 0 < irreversibleForward state := by
    intro state; cases state <;> norm_num [irreversibleForward]
  have hFinal : ∀ state, 0 < irreversibleReverse state := by
    intro state; cases state <;> norm_num [irreversibleReverse]
  have hKernel : ∀ source target, 0 < resetKernel source target := by
    intro source target; exact hFinal target
  rw [entropyProduction_markov_marginal_decomposition resetKernel resetKernel
    irreversibleForward irreversibleReverse hInitial hFinal hKernel hKernel 0]
  simp only [kernelPower_zero, FiniteKernel.predictive_identity,
    Fin.sum_univ_zero, add_zero, sub_self]
  rw [← finiteKL_eq_crossEntropy_sub_entropy irreversibleForward irreversibleReverse hFinal]
  exact ne_of_gt irreversibleBool_entropyProduction_pos
"""


@pytest.mark.serial_lean
def test_native_path_reductions_have_exact_types_and_standard_axioms(
    tmp_path: Path,
) -> None:
    names = tuple(f"FEP.PathThermodynamics.{name}" for name in NEW_FOUNDATION_THEOREMS)
    names += (f"FEPComposed.{BRIDGE}",)
    probe = tmp_path / "MarkovPathReductions.lean"
    probe.write_text(
        "module\nimport FepSketches.compositions.thermo_geometry\n"
        "open FEP FEP.PathThermodynamics FEP.FiniteMarkovDynamics FEP.FiniteInformation\n"
        "example (K : FiniteKernel Bool Bool) (p : FiniteLaw Bool)\n"
        "    (hp : ∀ state, 0 < p state) (hK : ∀ a b, 0 < K a b)\n"
        "    (hRev : IsReversible p K) (n : ℕ) :\n"
        "    entropyProduction (markovPathProtocol K p K p n) = 0 := by\n"
        "  rw [entropyProduction_markov_stationary_horizon K p hp hK\n"
        "    (isInvariant_of_isReversible p K hRev) n,\n"
        "    entropyProduction_markov_reversible_zero K p hRev, mul_zero]\n"
        "example : entropyProduction (markovPathProtocol biasedCycleKernel "
        "FiniteLaw.uniform biasedCycleKernel FiniteLaw.uniform 0) = 0 := by\n"
        "  simpa using biasedCycle_entropyProduction_horizon 0\n"
        "example : 0 < entropyProduction (markovPathProtocol biasedCycleKernel "
        "FiniteLaw.uniform biasedCycleKernel FiniteLaw.uniform 3) :=\n"
        "  biasedCycle_entropyProduction_horizon_pos 3 (by decide)\n"
        "example (K : FiniteKernel Bool Bool) (p : FiniteLaw Bool) :\n"
        "    (markovPathLaw K p 2).map (fun path => path (1 : Fin 3)) =\n"
        "      (kernelPower K 1).predictive p :=\n"
        "  markovPathLaw_map_coordinate K p 2 1\n"
        "example (K : FiniteKernel Bool Bool) (p : FiniteLaw Bool) :\n"
        "    (markovPathLaw K p 2).map (fun path => (path (1 : Fin 3), path 2)) =\n"
        "      K.joint ((kernelPower K 1).predictive p) :=\n"
        "  markovPathLaw_map_stage K p 2 1\n"
        + _WRONG_ENDPOINT_PROBE
        + _ADJOINT_PROBE
        + "".join(f"#check {name}\n#print axioms {name}\n" for name in names)
    )
    result = run_lean_compile_probe(
        probe,
        cwd=ROOT / "lean",
        executable=lake_executable(missing="raise", context="finite path reductions"),
        timeout_s=300,
    )
    output = result.stdout + result.stderr
    assert result.returncode == 0, output
    assert "warning:" not in output.lower()
    assert "sorryAx" not in output
    for name in names:
        assert f"'{name}'" in output
    axiom_lists = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    for axioms in axiom_lists:
        assert {name.strip() for name in axioms.split(",")} <= {
            "propext",
            "Classical.choice",
            "Quot.sound",
        }


_SAMPLED_PRODUCTION_PROBE = r"""module
import FepSketches.compositions.continuous_time

open FEP FEPComposed FEP.ContinuousTimeMarkov FEP.PathThermodynamics Filter Topology

example (r : TwoStateRates) (h : ℝ) :
    sampledProduction r.rateGenerator r.stationaryLaw h = 0 := by
  let K := r.rateGenerator.semigroup.kernel (max h 0) (le_max_right _ _)
  have hRev : FiniteMarkovDynamics.IsReversible r.stationaryLaw K := by
    unfold K
    rw [r.uniformised_kernel_eq, ← r.certifiedSemigroup_kernel_eq_kernel]
    exact r.certifiedSemigroup_detailedBalanced _ _
  have hInv : K.predictive r.stationaryLaw = r.stationaryLaw :=
    isInvariant_of_isReversible _ _ hRev
  change entropyProduction (markovPathProtocol K _ K (K.predictive _) 1) = _
  rw [hInv]
  exact entropyProduction_markov_reversible_zero _ _ hRev

noncomputable def biased : FiniteRateGenerator (Fin 3) where
  rate i j := biasedCycleKernel i j - if i = j then 1 else 0
  offDiagonal_nonneg i j h := by simp [h, (biasedCycleKernel_pos i j).le]
  row_sum_zero i := by rw [Finset.sum_sub_distrib, biasedCycleKernel.sum_one]; simp

theorem bias_stationary : biased.IsStationary FiniteLaw.uniform := by
  intro j
  fin_cases j <;> norm_num [biased, biasedCycleKernel, FiniteLaw.uniform, Fin.sum_univ_succ]

theorem bias_connected (i j : Fin 3) : biased.Reachable i j := by
  by_cases he : i = j
  · subst j; exact .refl
  · exact .single ⟨he, by simp [biased, he, biasedCycleKernel_pos]⟩

theorem bias_paired (i j : Fin 3) : 0 < biased i j ↔ 0 < biased j i := by
  by_cases he : i = j
  · subst j; rfl
  · simp [biased, he, Ne.symm he, biasedCycleKernel_pos]

theorem bias_rate : fluxRate biased FiniteLaw.uniform FiniteLaw.uniform = Real.log 2 / 4 := by
  norm_num [fluxRate, Finset.sum_filter, Fin.sum_univ_succ, biased, biasedCycleKernel, FiniteLaw.uniform]
  rw [show (1 / 2 : ℝ) = 2⁻¹ from one_div 2, Real.log_inv]
  ring

example (T : ℝ) (hT : 0 < T) :
    Tendsto (stationaryGridProduction biased FiniteLaw.uniform T) atTop
      (𝓝 (T * (Real.log 2 / 4))) := by
  rw [← bias_rate]
  exact stationaryGridProduction_tendsto biased bias_connected bias_paired _
    (by simp [FiniteLaw.uniform]) bias_stationary hT

def line : FiniteRateGenerator (Fin 3) where
  rate := ![![-1, 1, 0], ![1, -2, 1], ![0, 1, -1]]
  offDiagonal_nonneg i j h := by fin_cases i <;> fin_cases j <;> simp_all
  row_sum_zero i := by fin_cases i <;> norm_num [Fin.sum_univ_succ]

theorem line_connected (i j : Fin 3) : line.Reachable i j := by
  have h1 (k : Fin 3) : line.Reachable k 1 := by
    by_cases h : k = 1
    · subst k; exact .refl
    · exact .single ⟨h, by fin_cases k <;> norm_num [line] at *⟩
  have h2 (k : Fin 3) : line.Reachable 1 k := by
    by_cases h : 1 = k
    · subst k; exact .refl
    · exact .single ⟨h, by fin_cases k <;> norm_num [line] at *⟩
  exact Relation.ReflTransGen.trans (h1 i) (h2 j)

example : line 0 2 = 0 ∧ line 2 0 = 0 ∧
    Tendsto (fun t => sampledProduction line FiniteLaw.uniform t / t) (𝓝[>] 0) (𝓝 0) := by
  have hπ : ∀ i, 0 < (FiniteLaw.uniform : FiniteLaw (Fin 3)) i := by simp [FiniteLaw.uniform]
  have hInv : line.IsStationary FiniteLaw.uniform := by
    intro j
    fin_cases j <;> norm_num [line, FiniteLaw.uniform, Fin.sum_univ_succ]
  have hBi : ∀ i j, 0 < line i j ↔ 0 < line j i := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [line]
  have h := sampledProduction_tendsto_fluxRate line line_connected hBi _ _ hπ hπ hInv
  have hRate : fluxRate line FiniteLaw.uniform FiniteLaw.uniform = 0 := by
    norm_num [fluxRate, Finset.sum_filter, Fin.sum_univ_succ, line, FiniteLaw.uniform]
  rw [hRate] at h
  exact ⟨rfl, rfl, h⟩

theorem cycle_connected (i j : Fin 3) : threeCycleGenerator.Reachable i j := by
  have h01 : threeCycleGenerator.Reachable 0 1 :=
    .single ⟨by decide, by norm_num [threeCycleGenerator]⟩
  have h12 : threeCycleGenerator.Reachable 1 2 :=
    .single ⟨by decide, by norm_num [threeCycleGenerator]⟩
  have h20 : threeCycleGenerator.Reachable 2 0 :=
    .single ⟨by decide, by norm_num [threeCycleGenerator]⟩
  fin_cases i <;> fin_cases j
  · exact .refl
  · exact h01
  · exact Relation.ReflTransGen.trans h01 h12
  · exact Relation.ReflTransGen.trans h12 h20
  · exact .refl
  · exact h12
  · exact h20
  · exact Relation.ReflTransGen.trans h20 h01
  · exact .refl

theorem uniform_pos (i : Fin 3) : 0 < threeCycleStationaryLaw i := by
  simp [threeCycleStationaryLaw, FiniteLaw.uniform]

example : Tendsto (fun t => sampledProduction threeCycleGenerator threeCycleStationaryLaw t / t)
    (𝓝[>] 0) atTop :=
  sampledProduction_tendsto_atTop threeCycleGenerator cycle_connected _ uniform_pos
    (i := 0) (j := 1) (by norm_num [threeCycleGenerator]) rfl

example (T : ℝ) (hT : 0 < T) :
    Tendsto (stationaryGridProduction threeCycleGenerator threeCycleStationaryLaw T) atTop atTop :=
  stationaryGridProduction_tendsto_atTop threeCycleGenerator cycle_connected _
    uniform_pos threeCycle_stationary hT (i := 0) (j := 1) (by norm_num [threeCycleGenerator]) rfl

#print axioms FEPComposed.transition_div_tendsto_rate
#print axioms FEPComposed.fluxRate_eq_loss_add_excess
#print axioms FEPComposed.sampledProduction_tendsto_fluxRate
#print axioms FEPComposed.sampledProduction_tendsto_atTop
#print axioms FEPComposed.stationaryGridProduction_tendsto
#print axioms FEPComposed.stationaryGridProduction_tendsto_atTop
"""


@pytest.mark.serial_lean
def test_sampled_production_exact_rates_and_singular_controls(tmp_path: Path) -> None:
    probe = tmp_path / "SampledProduction.lean"
    probe.write_text(_SAMPLED_PRODUCTION_PROBE, encoding="utf-8")
    result = run_lean_compile_probe(
        probe,
        cwd=ROOT / "lean",
        executable=lake_executable(missing="raise", context="sampled path limits"),
        timeout_s=300,
    )
    output = result.stdout + result.stderr
    assert result.returncode == 0, output
    assert "warning:" not in output.lower()
    assert "sorryAx" not in output
    names = re.findall(r"(?m)^#print axioms (.+)$", _SAMPLED_PRODUCTION_PROBE)
    assert len(names) == 6
    for name in names:
        match = re.search(
            rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", output
        )
        assert match is not None, output
        assert {atom.strip() for atom in match[1].split(",")} <= {
            "propext",
            "Classical.choice",
            "Quot.sound",
        }


@pytest.mark.serial_lean
def test_inhomogeneous_path_specialization(tmp_path: Path) -> None:
    probe = tmp_path / "inhomogeneous_path_specialization.lean"
    probe.write_text(
        """import FepSketches.temporal_inference
import FepSketches.path_thermodynamics

open FEP FEP.TemporalInference FEP.TemporalInference.WeightedPath FEP.PathThermodynamics

example {S : Type*} [Fintype S] (μ : FiniteLaw S) (K : FiniteKernel S S) (n : ℕ) :
    law μ (fun _ : Fin n => K) = markovPathLaw K μ n := FiniteLaw.ext_mass rfl

example (μ : FiniteLaw Bool) (K : Fin 3 → FiniteKernel Bool Bool) :
    ¬ 0 < smoothingNormalizer μ (message K (fun _ _ => 0) 0) := by
  rw [zero_terminal μ K (g := fun _ _ => 0) (by intros; exact le_rfl) (by intros; rfl)]
  exact lt_irrefl _

#print axioms FEP.TemporalInference.WeightedPath.initial_sum
#print axioms FEP.TemporalInference.WeightedPath.initial_map
#print axioms FEP.TemporalInference.WeightedPath.message_last
#print axioms FEP.TemporalInference.WeightedPath.message_step
#print axioms FEP.TemporalInference.WeightedPath.message_nonneg
#print axioms FEP.TemporalInference.WeightedPath.factor
#print axioms FEP.TemporalInference.WeightedPath.partition
#print axioms FEP.TemporalInference.WeightedPath.smooth_mass
#print axioms FEP.TemporalInference.WeightedPath.fallback_invariant
#print axioms FEP.TemporalInference.WeightedPath.row_fallback_invariant

#print axioms FEP.TemporalInference.WeightedPath.zero_terminal
#print axioms FEP.TemporalInference.WeightedPath.horizon_zero
#print axioms FEP.TemporalInference.WeightedPath.two_steps
#print axioms FEP.TemporalInference.WeightedPath.finalTrue_nonneg
#print axioms FEP.TemporalInference.WeightedPath.drawCopy_evidence
#print axioms FEP.TemporalInference.WeightedPath.drawCopy_null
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
    assert len(names) == 16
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
