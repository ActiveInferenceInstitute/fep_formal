import ObservationLoss

/-!
# Observation channels and posterior policy odds

Apply the same channel to observations and preferences. A refinement with
a deterministic decoder preserves all the state information. Its row
entropies can still change the optimal policy.
-/

open FEP FEP.FiniteInformation FEP.DecisionRisk FEP.ActiveInference
  ObservationLoss

namespace FEP.PolicyDistortion
noncomputable section

variable {A X Y Z : Type*} [Fintype A] [Fintype X] [Fintype Y] [Fintype Z]

/-- Change in expected negative log preference, averaged on the coupled reports. -/
def preferenceChange (p q : FiniteLaw Y) (G : FiniteKernel Y Z) : ℝ :=
  ∑ y, ∑ z, p y * G y z * Real.log (q y / G.predictive q z)

theorem preferenceChange_eq (p q : FiniteLaw Y) (G : FiniteKernel Y Z)
    (h : Supports p q) :
    preferenceChange p q G =
      crossEntropy (G.predictive p) (G.predictive q) - crossEntropy p q := by
  have ratio (y : Y) (z : Z) : p y * G y z * Real.log (q y / G.predictive q z) =
      -(p y * G y z) * Real.log (G.predictive q z) -
        G y z * (-p y * Real.log (q y)) := by
    by_cases hp : p y = 0
    · simp [hp]
    by_cases hg : G y z = 0
    · simp [hg]
    have hz : 0 < G.predictive q z :=
      (Finset.sum_pos_iff_of_nonneg
        (fun i _ => mul_nonneg (q.nonneg i) (G.nonneg i z))).mpr
          ⟨y, Finset.mem_univ y, mul_pos (h y hp) ((G.nonneg y z).lt_of_ne (Ne.symm hg))⟩
    rw [Real.log_div (h y hp).ne' hz.ne']
    ring
  unfold preferenceChange crossEntropy
  simp_rw [ratio, Finset.sum_sub_distrib, ← Finset.sum_mul, G.sum_one, one_mul]
  rw [Finset.sum_comm]
  simp only [FiniteKernel.predictive_mass, Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]

variable (M : GenerativeModel A X Y) (G : FiniteKernel Y Z)

/-- Information about the predicted state lost in passing to the new alphabet. -/
def informationLoss (a : A) : ℝ :=
  epistemicValue M a - epistemicValue (report M G) a

theorem informationLoss_nonneg (a : A) : 0 ≤ informationLoss M G a :=
  (conditionalKL_nonneg _ _ _).trans (garbling_recovery_le_information_loss
    (predictedState M a) M.likelihood G (fun _ => predictedOutcome M a))

theorem informationLoss_zero_iff (a : A) :
    informationLoss M G a = 0 ↔
      ∃ R, RecoversExperiment (predictedState M a) M.likelihood G R := by
  rw [informationLoss, sub_eq_zero, epistemic_preserved]

def distortion (a : A) : ℝ :=
  preferenceChange (predictedOutcome M a) M.preferences G + informationLoss M G a

/-- Only outcomes reachable under the chosen policy need positive preference. -/
theorem efe_change (a : A) (h : Supports (predictedOutcome M a) M.preferences) :
    expectedFreeEnergy (report M G) a - expectedFreeEnergy M a = distortion M G a := by
  have he : predictedOutcome (report M G) a = G.predictive (predictedOutcome M a) :=
    FiniteKernel.predictive_comp _ _ _
  rw [distortion, preferenceChange_eq _ _ _ h, informationLoss, expectedFreeEnergy,
    expectedFreeEnergy, pragmaticCost, pragmaticCost, he]
  change crossEntropy _ (G.predictive M.preferences) - _ - _ = _
  ring

/-- Agreement with the risk and ambiguity decomposition on its domain. -/
theorem distortion_eq_shift (a : A) (h : FullSupport M) (k : FullSupport (report M G)) :
    distortion M G a = shift M G a := by
  rw [← efe_change M G a (fun y _ => h.preference_pos y), efe_balance M G a h k]
  ring

section Refinement

/-- Each refined output can come from just one original label.
Unused outputs impose no constraints. -/
def Decodes (read : Z → Y) : Prop := ∀ y z, G y z ≠ 0 → read z = y

variable (read : Z → Y) (hd : Decodes G read)
include hd

theorem decoded_predictive [DecidableEq Y] (p : FiniteLaw Y) :
    (FiniteKernel.deterministic read).predictive (G.predictive p) = p := by
  classical
  apply FiniteLaw.ext_mass
  funext y
  simp only [FiniteKernel.predictive_mass, FiniteKernel.deterministic, Finset.sum_mul]
  rw [Finset.sum_comm]
  have cell (i : Y) (z : Z) : p i * G i z * (if y = read z then 1 else 0) =
      if y = i then p i * G i z else 0 := by
    by_cases hz : G i z = 0
    · simp [hz]
    simp [hd i z hz]
  simp_rw [cell, ← Finset.ite_sum_zero, ← Finset.mul_sum, G.sum_one, mul_one]
  simp

theorem refinement_information (a : A) : informationLoss M G a = 0 := by
  classical
  apply (informationLoss_zero_iff M G a).mpr
  refine ⟨FiniteKernel.deterministic read, fun x _ => ?_⟩
  exact decoded_predictive G read hd (M.likelihood.row x)

theorem refinement_preference (p q : FiniteLaw Y) (h : Supports p q) :
    preferenceChange p q G = conditionalEntropy p G := by
  classical
  unfold preferenceChange conditionalEntropy
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [entropy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change _ = p y * Real.negMulLog (G y z)
  by_cases hp : p y = 0
  · simp [hp]
  by_cases hg : G y z = 0
  · simp [hg]
  have mass : G.predictive q z = q y * G y z := by
    rw [FiniteKernel.predictive_mass, Finset.sum_eq_single y]
    · intro i _ hi
      have hz : G i z = 0 := by
        by_contra hne
        exact hi ((hd i z hne).symm.trans (hd y z hg))
      rw [hz, mul_zero]
    · simp
  have hq := (h y hp).ne'
  rw [mass, Real.log_div hq (mul_ne_zero hq hg), Real.log_mul hq hg, Real.negMulLog]
  ring

/-- The change for a perfectly decodable refinement is the expected
randomness spent generating the new labels. -/
theorem refinement_distortion (a : A) (h : Supports (predictedOutcome M a) M.preferences) :
    distortion M G a = conditionalEntropy (predictedOutcome M a) G := by
  rw [distortion, refinement_information M G read hd,
    refinement_preference G read hd _ _ h, add_zero]

end Refinement

section Posterior

variable (γ : ℝ) (h : FullSupport M) (k : FullSupport (report M G))

theorem posterior_pos_iff (a : A) :
    0 < policyPosterior γ M h a ↔ 0 < M.policyPrior a := by
  change 0 < M.policyPrior a * Real.exp _ / policyPartition γ M ↔ _
  rw [lt_div_iff₀ (policyPartition_pos γ M), zero_mul, mul_pos_iff_of_pos_right (Real.exp_pos _)]

private theorem log_mass (a : A) (ha : 0 < M.policyPrior a) :
    Real.log (policyPosterior γ M h a) =
      Real.log (M.policyPrior a) - γ * expectedFreeEnergy M a - Real.log (policyPartition γ M) := by
  change Real.log (M.policyPrior a * Real.exp _ / policyPartition γ M) = _
  rw [Real.log_div (mul_ne_zero ha.ne' (Real.exp_pos _).ne') (policyPartition_pos γ M).ne',
    Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private theorem log_change (a : A) (ha : 0 < M.policyPrior a) :
    Real.log (policyPosterior γ M h a) - Real.log (policyPosterior γ (report M G) k a) =
      γ * distortion M G a + (Real.log (policyPartition γ (report M G)) -
        Real.log (policyPartition γ M)) := by
  rw [log_mass M γ h a ha, log_mass (report M G) γ k a ha,
    ← efe_change M G a (fun y _ => h.preference_pos y)]
  change _ - (Real.log (M.policyPrior a) - _ - _) = _
  ring

/-- Both policies must have positive prior mass. The precision can be zero. -/
theorem log_odds_change (a b : A) (ha : 0 < M.policyPrior a) (hb : 0 < M.policyPrior b) :
    Real.log (policyPosterior γ (report M G) k a / policyPosterior γ (report M G) k b) =
      Real.log (policyPosterior γ M h a / policyPosterior γ M h b) -
        γ * (distortion M G a - distortion M G b) := by
  rw [Real.log_div ((posterior_pos_iff _ γ k a).mpr ha).ne'
      ((posterior_pos_iff _ γ k b).mpr hb).ne',
    Real.log_div ((posterior_pos_iff _ γ h a).mpr ha).ne'
      ((posterior_pos_iff _ γ h b).mpr hb).ne']
  linarith [log_change M G γ h k a ha, log_change M G γ h k b hb]

/-- Strict ordering, with arbitrary positive prior odds and all normalizers canceled. -/
theorem reported_mode_pair_iff (a b : A) (ha : 0 < M.policyPrior a)
    (hb : 0 < M.policyPrior b) :
    policyPosterior γ (report M G) k b < policyPosterior γ (report M G) k a ↔
      γ * (distortion M G a - distortion M G b) <
        Real.log (policyPosterior γ M h a / policyPosterior γ M h b) := by
  conv_rhs => rw [← sub_pos]
  rw [← log_odds_change M G γ h k a b ha hb,
    Real.log_pos_iff (div_pos ((posterior_pos_iff _ γ k a).mpr ha)
      ((posterior_pos_iff _ γ k b).mpr hb)).le,
    one_lt_div ((posterior_pos_iff _ γ k b).mpr hb)]

private theorem tilt_balance (r : FiniteLaw A) (hr : Supports r M.policyPrior) :
    finiteKL r (policyPosterior γ (report M G) k) - finiteKL r (policyPosterior γ M h) =
      γ * (∑ a, r a * distortion M G a) + (Real.log (policyPartition γ (report M G)) -
        Real.log (policyPartition γ M)) := by
  let p := policyPosterior γ M h
  let q := policyPosterior γ (report M G) k
  let c := Real.log (policyPartition γ (report M G)) - Real.log (policyPartition γ M)
  have cell (a : A) :
      q a * InformationTheory.klFun (r a / q a) - p a * InformationTheory.klFun (r a / p a) =
        γ * (r a * distortion M G a) + r a * c + (q a - p a) := by
    by_cases hz : r a = 0
    · simp [hz, InformationTheory.klFun_zero]
    have hp : 0 < p a := (posterior_pos_iff M γ h a).mpr (hr a hz)
    have hq : 0 < q a := (posterior_pos_iff _ γ k a).mpr (hr a hz)
    have ht : Real.log (p a) - Real.log (q a) = γ * distortion M G a + c :=
      log_change M G γ h k a (hr a hz)
    rw [weighted_klFun_eq_log_score hq, weighted_klFun_eq_log_score hp]
    linear_combination r a * ht
  change finiteKL r q - finiteKL r p = _ + c
  rw [finiteKL, finiteKL, ← Finset.sum_sub_distrib]
  simp_rw [cell, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_sub_distrib, p.sum_one, q.sum_one, r.sum_one, sub_self, one_mul, add_zero]

/-- Update the original posterior by trading KL against mean distortion.
Minimization is restricted to laws supported on the policy prior. -/
def objective (r : FiniteLaw A) : ℝ :=
  finiteKL r (policyPosterior γ M h) + γ * ∑ a, r a * distortion M G a

/-- The excess over the reported posterior's objective is exactly a KL. -/
theorem objective_regret (r : FiniteLaw A) (hr : Supports r M.policyPrior) :
    objective M G γ h r - objective M G γ h (policyPosterior γ (report M G) k) =
      finiteKL r (policyPosterior γ (report M G) k) := by
  have hq : Supports (policyPosterior γ (report M G) k) M.policyPrior :=
    fun a ha => (posterior_pos_iff _ γ k a).mp
      (((policyPosterior γ _ k).nonneg a).lt_of_ne (Ne.symm ha))
  have he := tilt_balance M G γ h k _ hq
  rw [finiteKL_self] at he
  unfold objective
  linarith [tilt_balance M G γ h k r hr]

/-- Among admissible laws, only the new posterior can attain or beat its score. -/
theorem objective_minimum_iff (r : FiniteLaw A) (hr : Supports r M.policyPrior) :
    objective M G γ h r ≤ objective M G γ h (policyPosterior γ (report M G) k) ↔
      r = policyPosterior γ (report M G) k := by
  rw [← sub_nonpos, objective_regret M G γ h k r hr, ← finiteKL_eq_zero_iff]
  exact ⟨fun hle => le_antisymm hle (finiteKL_nonneg _ _), fun he => he.le⟩

/-- The symmetric policy divergence equals the drop in mean distortion
under the change of posterior, times precision. Zero prior masses are allowed. -/
theorem posterior_divergence :
    let p := policyPosterior γ M h
    let q := policyPosterior γ (report M G) k
    finiteKL p q + finiteKL q p = γ * ∑ a, (p a - q a) * distortion M G a := by
  have hp : Supports (policyPosterior γ M h) M.policyPrior :=
    fun a ha => (posterior_pos_iff M γ h a).mp
      (((policyPosterior γ M h).nonneg a).lt_of_ne (Ne.symm ha))
  have he := objective_regret M G γ h k _ hp
  rw [objective, objective, finiteKL_self] at he
  dsimp only
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
  linarith

/-- Equality is equivalent to constant scaled distortion on the prior support.
At zero precision this condition is automatic. -/
theorem posterior_eq_iff :
    policyPosterior γ M h = policyPosterior γ (report M G) k ↔
      ∃ c, ∀ a, 0 < M.policyPrior a → γ * distortion M G a = c := by
  let p := policyPosterior γ M h
  let q := policyPosterior γ (report M G) k
  constructor
  · intro he
    refine ⟨Real.log (policyPartition γ M) - Real.log (policyPartition γ (report M G)), ?_⟩
    intro a ha
    have ht := log_change M G γ h k a ha
    rw [he] at ht
    linarith
  · rintro ⟨c, hc⟩
    have cell (a : A) : γ * ((p a - q a) * distortion M G a) = (p a - q a) * c := by
      rcases (M.policyPrior.nonneg a).eq_or_lt with hz | hp
      · have hp : 0 = p a := (p.nonneg a).eq_or_lt.resolve_right
          (mt (posterior_pos_iff M γ h a).mp (not_lt.mpr hz.ge))
        have hq : 0 = q a := (q.nonneg a).eq_or_lt.resolve_right
          (mt (posterior_pos_iff (report M G) γ k a).mp (not_lt.mpr hz.ge))
        simp [← hp, ← hq]
      rw [← hc a hp]
      ring
    have he : finiteKL p q + finiteKL q p = 0 := by
      calc
        _ = γ * ∑ a, (p a - q a) * distortion M G a := posterior_divergence M G γ h k
        _ = 0 := by
          rw [Finset.mul_sum]
          simp_rw [cell, ← Finset.sum_mul, Finset.sum_sub_distrib, p.sum_one, q.sum_one,
            sub_self, zero_mul]
    exact (finiteKL_eq_zero_iff p q).mp
      ((add_eq_zero_iff_of_nonneg (finiteKL_nonneg p q) (finiteKL_nonneg q p)).mp he).1

end Posterior
end
end FEP.PolicyDistortion
