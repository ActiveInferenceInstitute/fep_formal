import PolicyDistortion
import FepSketches.controlled_markov
import FepSketches.variational_duality

/-!
# Preferences under a decodable change of observation alphabet

Tilt the original preference by the entropy of each refinement row, then
push it forward. This preserves policy odds. Among all refined preferences
it uniquely minimizes the worst increase in expected negative log preference.
-/

open FEP.ActiveInference FEP.ControlledMarkov FEP.DecisionRisk FEP.FiniteInformation
  FEP.PolicyDistortion FEP.VariationalDuality ObservationLoss

namespace FEP.PreferenceCorrection
noncomputable section

variable {A X Y Z : Type*} [Fintype A] [Fintype X] [Fintype Y] [Fintype Z]
  (q : FiniteLaw Y) (G : FiniteKernel Y Z)

/-- The forecast proportional to q(y) exp(H(G(y))). -/
def tilted : FiniteLaw Y :=
  boltzmannPosterior q (fun y => -entropy (G.row y))

def corrected : FiniteLaw Z := G.predictive (tilted q G)

def logNormalizer : ℝ :=
  Real.log (boltzmannPartition q (fun y => -entropy (G.row y)))

/-- Increase in expected negative log preference under forecast p.
The theorems below require support at both alphabets. -/
def increase (r : FiniteLaw Z) (p : FiniteLaw Y) : ℝ :=
  crossEntropy (G.predictive p) r - crossEntropy p q

theorem tilted_pos_iff (y : Y) : 0 < tilted q G y ↔ 0 < q y :=
  boltzmannPosterior_pos_iff _ _ _

theorem tilted_support : Supports (tilted q G) q :=
  fun y hy => (tilted_pos_iff q G y).mp (((tilted q G).nonneg y).lt_of_ne (Ne.symm hy))

theorem corrected_support (p : FiniteLaw Y) (hp : Supports p q) :
    Supports (G.predictive p) (corrected q G) :=
  predictive_relativeSupport p (tilted q G) G
    (fun y hy => (tilted_pos_iff q G y).mpr (hp y hy))

theorem admissible_iff (r : FiniteLaw Z) :
    Supports (corrected q G) r ↔
      ∀ p, Supports p q → Supports (G.predictive p) r := by
  constructor
  · intro h p hp z hz
    exact h z (corrected_support q G p hp z hz).ne'
  · exact fun h => h (tilted q G) (tilted_support q G)

/-- The tilt cancels the row entropy in the expected cost. -/
theorem tilted_cost (p : FiniteLaw Y) (hp : Supports p q) :
    crossEntropy p (tilted q G) =
      crossEntropy p q - conditionalEntropy p G + logNormalizer q G := by
  have cell (y : Y) :
      -p y * Real.log (tilted q G y) =
        -p y * Real.log (q y) - p y * entropy (G.row y) + p y * logNormalizer q G := by
    by_cases hz : p y = 0
    · simp [hz]
    rw [tilted, log_boltzmannPosterior _ _ _ (hp y hz), logNormalizer]
    ring
  simp_rw [crossEntropy, cell, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, p.sum_one, one_mul]
  rfl

/-- For any proposed preference, its excess evaluated at the tilted forecast
is exactly the KL divergence from the correction. -/
theorem excess (r : FiniteLaw Z) (hr : Supports (corrected q G) r) :
    increase q G r (tilted q G) - increase q G (corrected q G) (tilted q G) =
      finiteKL (corrected q G) r := by
  have hs : Supports (corrected q G) (corrected q G) :=
    fun z hz => ((corrected q G).nonneg z).lt_of_ne (Ne.symm hz)
  have he := finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ hs
  rw [finiteKL_self] at he
  rw [increase, increase, sub_sub_sub_cancel_right,
    finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ hr,
    ← sub_eq_zero.mp he.symm]
  rfl

variable (read : Z → Y) (hd : Decodes G read)
include hd

/-- All forecasts supported by q incur exactly the same increase. -/
theorem constant_increase (p : FiniteLaw Y) (hp : Supports p q) :
    increase q G (corrected q G) p = logNormalizer q G := by
  have ht : Supports p (tilted q G) :=
    fun y hy => (tilted_pos_iff q G y).mpr (hp y hy)
  have he := refinement_preference G read hd p (tilted q G) ht
  rw [preferenceChange_eq _ _ _ ht, tilted_cost q G p hp] at he
  rw [increase, corrected]
  linarith

/-- A single forecast certifies the minimax lower bound for every candidate,
even one assigning mass to outputs never emitted by G. -/
theorem lower_certificate (r : FiniteLaw Z) (hr : Supports (corrected q G) r) :
    increase q G r (tilted q G) = logNormalizer q G + finiteKL (corrected q G) r := by
  have he := excess q G r hr
  rw [constant_increase q G read hd _ (tilted_support q G)] at he
  linarith

/-- A guarantee at the optimal level holds exactly for the corrected law. -/
theorem minimax_iff (r : FiniteLaw Z) (hr : Supports (corrected q G) r) :
    (∀ p, Supports p q → increase q G r p ≤ logNormalizer q G) ↔ r = corrected q G := by
  constructor
  · intro h
    have he := h _ (tilted_support q G)
    rw [lower_certificate q G read hd r hr] at he
    exact ((finiteKL_eq_zero_iff _ _).mp (le_antisymm
      (by linarith) (finiteKL_nonneg _ _))).symm
  · rintro rfl p hp
    exact (constant_increase q G read hd p hp).le

/-- The smallest common upper guarantee over all supported forecasts is attained. -/
theorem minimax :
    IsLeast {c : ℝ | ∃ r, Supports (corrected q G) r ∧
      ∀ p, Supports p q → increase q G r p ≤ c} (logNormalizer q G) := by
  constructor
  · exact ⟨corrected q G, fun z hz => ((corrected q G).nonneg z).lt_of_ne (Ne.symm hz),
      fun p hp => (constant_increase q G read hd p hp).le⟩
  · rintro c ⟨r, hr, hc⟩
    have he := hc _ (tilted_support q G)
    rw [lower_certificate q G read hd r hr] at he
    exact (le_add_of_nonneg_right (finiteKL_nonneg _ _)).trans he

/-- If the candidate retains the splitting rows and the support of q,
flat cost across all forecasts forces the tilt even without assuming optimality. -/
theorem flat_pushforward_iff (r : FiniteLaw Y) (hr : Supports q r) (hs : Supports r q) :
    (∃ c, ∀ p, Supports p q → increase q G (G.predictive r) p = c) ↔
      r = tilted q G := by
  constructor
  · rintro ⟨c, hc⟩
    have hrt : Supports r (tilted q G) :=
      fun y hy => (tilted_pos_iff q G y).mpr (hs y hy)
    have htr : Supports (tilted q G) r :=
      fun y hy => hr y (tilted_support q G y hy).ne'
    have identity (p : FiniteLaw Y) (hp : Supports p q) :
        crossEntropy p r - crossEntropy p (tilted q G) = c - logNormalizer q G := by
      have hu : Supports p r := fun y hy => hr y (hp y hy).ne'
      have he := refinement_preference G read hd p r hu
      rw [preferenceChange_eq _ _ _ hu] at he
      have hf := hc p hp
      rw [increase] at hf
      rw [tilted_cost q G p hp]
      linarith
    have h1 := identity r hs
    have h2 := identity _ (tilted_support q G)
    have self (p : FiniteLaw Y) : crossEntropy p p = entropy p := by
      have he := finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport p p
        (fun y hy => (p.nonneg y).lt_of_ne (Ne.symm hy))
      rw [finiteKL_self] at he
      exact sub_eq_zero.mp he.symm
    rw [self r] at h1
    rw [self (tilted q G)] at h2
    apply (finiteKL_eq_zero_iff r (tilted q G)).mp
    have hnonneg := finiteKL_nonneg (tilted q G) r
    rw [finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ htr] at hnonneg
    refine le_antisymm ?_ (finiteKL_nonneg _ _)
    rw [finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ hrt]
    linarith
  · rintro rfl
    exact ⟨logNormalizer q G, fun p hp => constant_increase q G read hd p hp⟩

omit hd in
/-- Apply the actual refinement to the sensor and the corrected law to preferences. -/
def adjusted (M : GenerativeModel A X Y) : GenerativeModel A X Z :=
  { report M G with preferences := corrected M.preferences G }

variable (M : GenerativeModel A X Y)

omit hd in
theorem adjusted_fullSupport (h : FullSupport (report M G)) : FullSupport (adjusted G M) where
  state_pos := h.state_pos
  outcome_pos := h.outcome_pos
  preference_pos z :=
    corrected_support M.preferences G M.preferences
      (fun y hy => (M.preferences.nonneg y).lt_of_ne (Ne.symm hy))
      z (h.preference_pos z).ne'

theorem efe_adjusted (a : A) (hp : Supports (predictedOutcome M a) M.preferences) :
    expectedFreeEnergy (adjusted G M) a =
      expectedFreeEnergy M a + logNormalizer M.preferences G := by
  have he : epistemicValue M a = epistemicValue (adjusted G M) a :=
    sub_eq_zero.mp (refinement_information M G read hd a)
  have hc := constant_increase M.preferences G read hd _ hp
  have hpredict : predictedOutcome (adjusted G M) a = G.predictive (predictedOutcome M a) :=
    FiniteKernel.predictive_comp _ _ _
  rw [expectedFreeEnergy, expectedFreeEnergy, ← he, pragmaticCost, pragmaticCost, hpredict]
  change crossEntropy _ (corrected M.preferences G) - _ = _
  rw [increase] at hc
  linarith

/-- The additive shift cancels in the normalized posterior at any precision,
including when the prior assigns zero probability to some policies. -/
theorem posterior_adjusted (γ : ℝ) (h : FullSupport M) (k : FullSupport (adjusted G M)) :
    policyPosterior γ (adjusted G M) k = policyPosterior γ M h := by
  let c := Real.exp (-γ * logNormalizer M.preferences G)
  have weight (a : A) :
      policyWeight γ (adjusted G M) a = policyWeight γ M a * c := by
    rw [policyWeight, policyWeight, efe_adjusted G read hd M a
      (fun y _ => h.preference_pos y), mul_add, Real.exp_add, ← mul_assoc]
    rfl
  have total : policyPartition γ (adjusted G M) = policyPartition γ M * c := by
    rw [policyPartition, policyPartition, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => weight a
  apply FiniteLaw.ext_mass
  funext a
  change policyWeight γ _ a / policyPartition γ _ = policyWeight γ _ a / policyPartition γ _
  rw [weight, total, mul_div_mul_right _ _ (show c ≠ 0 from (Real.exp_pos _).ne')]

end
end FEP.PreferenceCorrection
