"""Native contracts for reusable finite Markov dynamics."""

from __future__ import annotations

import re
from pathlib import Path

import pytest

from tests._support.lake import lake_executable
from tests._support.lean_runner import run_lean_compile_probe

PROJECT_ROOT = Path(__file__).resolve().parents[1]
LEAN_ROOT = PROJECT_ROOT / "lean"
FORMAL_SOURCE = (
    PROJECT_ROOT / "src" / "fep_formal" / "formal" / "finite_markov_dynamics.lean"
)


@pytest.mark.serial_lean
def test_finite_markov_dynamics_compiles_warning_free() -> None:
    result = run_lean_compile_probe(
        FORMAL_SOURCE,
        cwd=LEAN_ROOT,
        timeout_s=300,
        executable=lake_executable(),
    )

    assert result.returncode == 0, result.stdout + result.stderr
    assert "warning:" not in (result.stdout + result.stderr).lower()


def test_finite_markov_dynamics_exposes_deep_contracts() -> None:
    source = FORMAL_SOURCE.read_text(encoding="utf-8")
    expected = {
        "kernelPower_add",
        "isInvariant_kernelPower",
        "isReversible_kernelPower",
        "hasDobrushinBound_comp",
        "totalVariation_kernelPower_le",
        "masterIncrement_sum_zero",
        "weightedBlockMass_eq_pushforward",
        "weightedBlockMass_forall_laws_iff_rowwise",
        "weightedBlockRow_eq_of_lumpable",
        "weightedBlockMass_evidence_and_conditional",
        "weightedBlockMass_lumpable_evidence_and_conditional",
        "bool_conditional_equal_evidence_differs",
    }

    assert all(f"theorem {name}" in source for name in expected)
    assert "sorry" not in source
    assert "axiom " not in source


_GENERATOR_CONSUMER = r"""module
import FepSketches.continuous_time_markov

open FEP FEP.ContinuousTimeMarkov

example (g : FiniteRateGenerator Bool) (p : FiniteLaw Bool) :
    g.IsStationary p ↔ ∀ t ht, (g.semigroup.kernel t ht).predictive p = p :=
  g.isStationary_iff_semigroup p

example (g : FiniteRateGenerator Bool) (p : FiniteLaw Bool) :
    g.IsDetailedBalanced p ↔ ∀ t ht, FiniteMarkovDynamics.IsReversible p
      (g.semigroup.kernel t ht) :=
  g.isDetailedBalanced_iff_semigroup p

def disconnected : FiniteRateGenerator (Fin 3) where
  rate := ![![-1, 1, 0], ![1, -1, 0], ![0, 0, 0]]
  offDiagonal_nonneg i j h := by fin_cases i <;> fin_cases j <;> simp_all
  row_sum_zero i := by fin_cases i <;> norm_num [Fin.sum_univ_succ]

example (t : ℝ) (ht : 0 < t) : disconnected.semigroup.transition t 0 2 = 0 := by
  have hNo (k : Fin 3) (h : disconnected.Reachable 0 k) : k ≠ 2 := by
    induction h with
    | refl => decide
    | @tail i j _ edge _ =>
      intro he
      subst j
      have hEdge := edge.2
      fin_cases i <;> norm_num [disconnected] at hEdge
  exact le_antisymm (le_of_not_gt fun hp =>
      hNo 2 ((disconnected.transition_pos_iff_reachable ht 0 2).mp hp) rfl)
    (disconnected.semigroup.transition_nonneg ht.le _ _)

def zeroRate : FiniteRateGenerator Bool where
  rate _ _ := 0
  offDiagonal_nonneg _ _ _ := le_rfl
  row_sum_zero _ := by simp

example : (FiniteLaw.pointMass false) true = 0 ∧
    zeroRate.semigroup.IsStationary (FiniteLaw.pointMass false) ∧
    zeroRate.semigroup.IsDetailedBalanced (FiniteLaw.pointMass false) := by
  rw [← zeroRate.isStationary_iff_semigroup, ← zeroRate.isDetailedBalanced_iff_semigroup]
  simp [FiniteLaw.pointMass, FiniteRateGenerator.IsStationary,
    FiniteRateGenerator.IsDetailedBalanced, zeroRate]

example (t : ℝ) (ht : 0 < t) :
    0 < threeCycleGenerator.semigroup.transition t 0 2 :=
  (threeCycle_semigroup_witness ht).2.2.1

#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.transition_hasDerivAt_zero
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.isStationary_iff_semigroup
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.isDetailedBalanced_iff_semigroup
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.exists_pos_power_of_reachable
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.transition_walk_lower_bound
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.transition_pos_iff_reachable
#print axioms FEP.ContinuousTimeMarkov.threeCycle_semigroup_witness
"""


_DISSIPATION_CONSUMER = r"""module
import FepSketches.continuous_time_markov

open FEP FEP.ContinuousTimeMarkov FEP.FiniteInformation

noncomputable def start : FiniteLaw (Fin 3) where
  mass := ![1/2, 1/3, 1/6]
  nonneg i := by fin_cases i <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]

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

example : derivWithin (threeCycleGenerator.entropyProfile start threeCycleStationaryLaw)
    (Set.Ici 0) 0 < 0 := by
  have hp : ∀ i, 0 < start i := by intro i; fin_cases i <;> norm_num [start]
  have hNe : start ≠ threeCycleStationaryLaw := by
    intro h
    have he := congrFun (congrArg FiniteLaw.mass h) 0
    norm_num [start, threeCycleStationaryLaw, FiniteLaw.uniform] at he
  rw [(threeCycleGenerator.entropyProfile_hasDerivWithinAt_zero _ _ hp uniform_pos
    threeCycle_stationary).derivWithin (uniqueDiffWithinAt_Ici 0)]
  exact neg_neg_of_pos (lt_of_le_of_ne
    (threeCycleGenerator.klDissipation_nonneg _ _ hp uniform_pos)
    (Ne.symm (mt (threeCycleGenerator.klDissipation_zero_iff_eq _ _ hp uniform_pos
      cycle_connected).mp hNe)))

example : derivWithin (threeCycleGenerator.entropyProfile
    threeCycleStationaryLaw threeCycleStationaryLaw) (Set.Ici 0) 0 = 0 ∧
    threeCycleGenerator.probabilityCurrent threeCycleStationaryLaw 0 1 ≠ 0 := by
  rw [(threeCycleGenerator.entropyProfile_hasDerivWithinAt_zero _ _ uniform_pos uniform_pos
    threeCycle_stationary).derivWithin (uniqueDiffWithinAt_Ici 0),
    (threeCycleGenerator.klDissipation_zero_iff_eq _ _ uniform_pos uniform_pos cycle_connected).mpr rfl,
    neg_zero]
  exact ⟨rfl, threeCycle_current_zero_one_ne_zero⟩

example (t : ℝ) (ht : 0 < t) :
    let p := FiniteLaw.pointMass (0 : Fin 3)
    (¬∀ i, 0 < p i) ∧ (∀ i, 0 < (threeCycleGenerator.semigroup.kernel t ht.le).predictive p i) ∧
      ContinuousAt (threeCycleGenerator.entropyProfile p threeCycleStationaryLaw) 0 := by
  refine ⟨?_, threeCycleGenerator.predictive_pos_of_reachable cycle_connected _ ht,
    (threeCycleGenerator.entropyProfile_continuous _ _).continuousAt⟩
  intro h
  have hz := h 1
  norm_num [FiniteLaw.pointMass] at hz

def frozen : FiniteRateGenerator (Fin 3) where
  rate _ _ := 0
  offDiagonal_nonneg _ _ _ := le_rfl
  row_sum_zero _ := by simp

example : start ≠ threeCycleStationaryLaw ∧
    (∀ t ht, (frozen.semigroup.kernel t ht).predictive start = start) ∧
    derivWithin (frozen.entropyProfile start threeCycleStationaryLaw) (Set.Ici 0) 0 = 0 := by
  have hp : ∀ i, 0 < start i := by intro i; fin_cases i <;> norm_num [start]
  have hInv (p : FiniteLaw (Fin 3)) : frozen.IsStationary p := by
    simp [FiniteRateGenerator.IsStationary, frozen]
  refine ⟨?_, (frozen.isStationary_iff_semigroup _).mp (hInv start), ?_⟩
  · intro h
    have he := congrFun (congrArg FiniteLaw.mass h) 0
    norm_num [start, threeCycleStationaryLaw, FiniteLaw.uniform] at he
  · rw [(frozen.entropyProfile_hasDerivWithinAt_zero _ _ hp uniform_pos
      (hInv _)).derivWithin (uniqueDiffWithinAt_Ici 0)]
    simp [FiniteRateGenerator.klDissipation, frozen]

example (t : ℝ) (ht : 0 < t) (p : FiniteLaw (Fin 3))
    (hEnd : (threeCycleGenerator.semigroup.kernel t ht.le).predictive p ≠ threeCycleStationaryLaw) :
    finiteKL ((threeCycleGenerator.semigroup.kernel t ht.le).predictive p) threeCycleStationaryLaw <
      finiteKL p threeCycleStationaryLaw := by
  rw [← threeCycleGenerator.entropyProfile_eq p _ ht.le,
    ← threeCycleGenerator.entropyProfile_zero p _]
  exact threeCycleGenerator.entropyProfile_strictAntiOn p _ uniform_pos threeCycle_stationary
    cycle_connected le_rfl ht hEnd ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht

#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.klDissipation_nonneg
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.klDissipation_zero_iff
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.klDissipation_zero_iff_eq
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.klDissipation_of_detailedBalance
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.neg_klDissipation_eq_sum
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.evolvedMass_eq
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.evolvedMass_hasDerivAt
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.entropyProfile_eq
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.entropyProfile_zero
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.entropyProfile_continuous
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.entropyProfile_hasDerivAt
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.entropyProfile_hasDerivWithinAt_zero
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.predictive_pos_of_reachable
#print axioms FEP.ContinuousTimeMarkov.FiniteRateGenerator.entropyProfile_strictAntiOn
"""


@pytest.mark.serial_lean
@pytest.mark.parametrize(
    "source",
    (_GENERATOR_CONSUMER, _DISSIPATION_CONSUMER),
    ids=("generator-support", "entropy-dissipation"),
)
def test_generator_semigroup_equivalences_and_support(
    tmp_path: Path, source: str
) -> None:
    probe = tmp_path / "GeneratorSupport.lean"
    probe.write_text(source, encoding="utf-8")
    result = run_lean_compile_probe(
        probe,
        cwd=LEAN_ROOT,
        timeout_s=300,
        executable=lake_executable(missing="raise", context="generator support"),
    )
    output = result.stdout + result.stderr
    assert result.returncode == 0, output
    assert "warning:" not in output.lower()
    assert "sorryAx" not in output
    for name in re.findall(r"(?m)^#print axioms (.+)$", source):
        match = re.search(
            rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", output
        )
        assert match is not None, output
        assert {atom.strip() for atom in match[1].split(",")} <= {
            "propext",
            "Classical.choice",
            "Quot.sound",
        }
