import PreferenceCorrection

/-!
# Correcting a refinement in one step or two

Both choices preserve the posterior. Their additive constants can differ.
This module identifies the excess and the exact condition for agreement.
-/

open FEP.ActiveInference FEP.ControlledMarkov FEP.DecisionRisk FEP.FiniteInformation
  FEP.PolicyDistortion FEP.PreferenceCorrection ObservationLoss

namespace FEP.ConditionalRefinement
noncomputable section

variable {Y Z W : Type*} [Fintype Y] [Fintype Z] [Fintype W]
  (q : FiniteLaw Y) (G : FiniteKernel Y Z) (H : FiniteKernel Z W)

def penalty : ℝ := logNormalizer q G + logNormalizer (corrected q G) H -
  logNormalizer q (H.comp G)

def EntropyConstantWithinRows : Prop :=
  ∀ y, 0 < q y → ∀ z, 0 < G y z →
    entropy (H.row z) = conditionalEntropy (G.row y) H

theorem entropy_constant_iff :
    EntropyConstantWithinRows q G H ↔
      ∀ y, 0 < q y → ∀ z z', 0 < G y z → 0 < G y z' →
        entropy (H.row z) = entropy (H.row z') := by
  constructor
  · exact fun h y hy z z' hz hz' => (h y hy z hz).trans (h y hy z' hz').symm
  · intro h y hy z hz
    have cell (w : Z) :
        G y w * entropy (H.row w) = G y w * entropy (H.row z) := by
      rcases (G.nonneg y w).eq_or_lt with h0 | hw
      · rw [← h0, zero_mul, zero_mul]
      · rw [h y hy w z hw hz]
    change entropy (H.row z) = ∑ w, G y w * entropy (H.row w)
    simp_rw [cell, ← Finset.sum_mul, G.sum_one, one_mul]

variable (f : Z → Y) (g : W → Z) (hf : Decodes G f) (hg : Decodes H g)
include hf hg

theorem decodes_comp : Decodes (H.comp G) (f ∘ g) := by
  intro y w hw
  by_contra hne
  apply hw
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : G y z = 0
  · rw [hz, zero_mul]
  by_cases hw' : H z w = 0
  · rw [hw', mul_zero]
  exact (hne (by rw [Function.comp_apply, hg z w hw', hf y z hz])).elim

theorem stagewise_increase (p : FiniteLaw Y) (hp : Supports p q) :
    increase q (H.comp G) (corrected (corrected q G) H) p =
      logNormalizer q G + logNormalizer (corrected q G) H := by
  rw [← constant_increase q G f hf p hp,
    ← constant_increase (corrected q G) H g hg _ (corrected_support q G p hp)]
  simp only [increase, FiniteKernel.predictive_comp]
  ring

theorem penalty_eq :
    penalty q G H =
      finiteKL (corrected q (H.comp G)) (corrected (corrected q G) H) := by
  have hs : Supports (corrected q (H.comp G)) (corrected (corrected q G) H) := by
    apply (admissible_iff q (H.comp G) _).mpr
    intro p hp
    rw [FiniteKernel.predictive_comp]
    exact corrected_support _ H _ (corrected_support q G p hp)
  have he := lower_certificate q (H.comp G) _ (decodes_comp G H f g hf hg) _ hs
  rw [stagewise_increase q G H f g hf hg _ (tilted_support _ _)] at he
  unfold penalty
  linarith

theorem penalty_nonneg : 0 ≤ penalty q G H := by
  rw [penalty_eq q G H f g hf hg]
  exact finiteKL_nonneg _ _

theorem penalty_zero_iff :
    penalty q G H = 0 ↔ corrected q (H.comp G) = corrected (corrected q G) H := by
  rw [penalty_eq q G H f g hf hg, finiteKL_eq_zero_iff]

omit hf in
theorem entropy_comp (y : Y) :
    entropy ((H.comp G).row y) =
      entropy (G.row y) + conditionalEntropy (G.row y) H := by
  have hs : Supports (G.row y) (G.row y) :=
    fun z hz => ((G.row y).nonneg z).lt_of_ne (Ne.symm hz)
  have he := refinement_preference H g hg _ _ hs
  rw [preferenceChange_eq _ _ _ hs] at he
  have self (p : FiniteLaw Z) : crossEntropy p p = entropy p := by
    simp only [crossEntropy, entropy, Real.negMulLog_eq_neg, neg_mul]
  have self' (p : FiniteLaw W) : crossEntropy p p = entropy p := by
    simp only [crossEntropy, entropy, Real.negMulLog_eq_neg, neg_mul]
  rw [self, self'] at he
  change entropy (H.predictive (G.row y)) = _
  linarith

omit hg in
private theorem output_mass (p : FiniteLaw Y) (y : Y) (z : Z) (hz : 0 < G y z) :
    G.predictive p z = p y * G y z := by
  classical
  rw [FiniteKernel.predictive_mass, Finset.sum_eq_single y]
  · intro i _ hi
    have h : G i z = 0 := by
      by_contra hne
      exact hi ((hf i z hne).symm.trans (hf y z hz.ne'))
    rw [h, mul_zero]
  · simp

private theorem local_balance (y : Y) (hy : 0 < q y) (z : Z) (hz : 0 < G y z) :
    Real.log (tilted (corrected q G) H z) -
        Real.log (G.predictive (tilted q (H.comp G)) z) =
      entropy (H.row z) - conditionalEntropy (G.row y) H - penalty q G H := by
  have ht := (tilted_pos_iff q G y).mpr hy
  have hc : 0 < corrected q G z := by
    rw [corrected, output_mass G f hf _ y z hz]
    exact mul_pos ht hz
  rw [output_mass G f hf _ y z hz,
    Real.log_mul ((tilted_pos_iff q (H.comp G) y).mpr hy).ne' hz.ne',
    tilted, log_boltzmannPosterior _ _ _ hc]
  have ho : Real.log (corrected q G z) = Real.log (tilted q G y) + Real.log (G y z) := by
    rw [corrected, output_mass G f hf _ y z hz, Real.log_mul ht.ne' hz.ne']
  rw [ho, tilted, log_boltzmannPosterior _ _ _ hy,
    tilted, log_boltzmannPosterior _ _ _ hy, entropy_comp G H g hg y]
  unfold penalty logNormalizer
  ring

/-- Agreement requires equal second-stage entropy within each occupied
first-stage row. Distinct rows may have different entropies. -/
theorem penalty_zero_iff_entropy_constant :
    penalty q G H = 0 ↔ EntropyConstantWithinRows q G H := by
  classical
  let s := tilted (corrected q G) H
  let t := G.predictive (tilted q (H.comp G))
  constructor
  · intro he y hy z hz
    have hu := (penalty_zero_iff q G H f g hf hg).mp he
    have hv : H.predictive t = H.predictive s := by
      rw [corrected, FiniteKernel.predictive_comp] at hu
      exact hu
    have hts : t = s := by
      rw [← decoded_predictive H g hg t, hv, decoded_predictive H g hg s]
    have hb := local_balance q G H f g hf hg y hy z hz
    change Real.log (s z) - Real.log (t z) = _ at hb
    rw [hts, he] at hb
    linarith
  · intro he
    have scaled (z : Z) : s z = t z * Real.exp (-penalty q G H) := by
      by_cases h : ∃ y, 0 < q y ∧ 0 < G y z
      · obtain ⟨y, hy, hz⟩ := h
        have ht : 0 < t z := by
          unfold t
          rw [output_mass G f hf _ y z hz]
          exact mul_pos ((tilted_pos_iff _ _ _).mpr hy) hz
        have hs : 0 < s z := by
          apply (tilted_pos_iff (corrected q G) H z).mpr
          rw [corrected, output_mass G f hf _ y z hz]
          exact mul_pos ((tilted_pos_iff _ _ _).mpr hy) hz
        have hb := local_balance q G H f g hf hg y hy z hz
        change Real.log (s z) - Real.log (t z) = _ at hb
        rw [he y hy z hz, sub_self, zero_sub] at hb
        rw [← hb, Real.exp_sub, Real.exp_log hs, Real.exp_log ht,
          mul_div_cancel₀ _ ht.ne']
      · have null (p : FiniteLaw Y) (hp : Supports p q) : G.predictive p z = 0 := by
          rw [FiniteKernel.predictive_mass]
          refine Finset.sum_eq_zero fun y _ => ?_
          by_cases hy : p y = 0
          · rw [hy, zero_mul]
          have hzero : G y z = 0 :=
            le_antisymm (not_lt.mp (fun hz => h ⟨y, hp y hy, hz⟩)) (G.nonneg y z)
          rw [hzero, mul_zero]
        have ht : t z = 0 := null _ (tilted_support _ _)
        have hs : s z = 0 :=
          (boltzmannPosterior_eq_zero_iff _ _ _).mpr (null _ (tilted_support q G))
        rw [hs, ht, zero_mul]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => scaled z)
    rw [s.sum_one, ← Finset.sum_mul, t.sum_one, one_mul] at hsum
    rw [← Real.exp_zero] at hsum
    exact neg_eq_zero.mp (Real.exp_injective hsum.symm)

end
end FEP.ConditionalRefinement
