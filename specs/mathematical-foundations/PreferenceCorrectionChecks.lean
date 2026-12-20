import ConditionalRefinement
import UniversalCorrection

/-! Two-stage refinement, an asymmetric split, and an unsupported label. -/

open FEP FEP.ActiveInference FEP.FiniteInformation FEP.ControlledMarkov
  FEP.PreferenceCorrection FEP.PolicyDistortion FEP.ConditionalRefinement ObservationLoss

namespace PreferenceCorrectionChecks
noncomputable section

/-- A single outcome is given one of two fair labels. -/
def first : FiniteKernel Unit Bool where
  mass _ _ := 1 / 2
  nonneg _ _ := by norm_num
  sum_one _ := by norm_num

/-- Only one of the intermediate labels is split again. -/
def second : FiniteKernel Bool (Fin 3) where
  mass y z := if y then (if z = 0 then 0 else 1 / 2) else (if z = 0 then 1 else 0)
  nonneg y z := by cases y <;> fin_cases z <;> norm_num
  sum_one y := by cases y <;> norm_num [Fin.sum_univ_three]

def original : FiniteLaw Unit := FiniteLaw.pointMass ()

def readBit (z : Fin 3) : Bool := decide (z ≠ 0)

private theorem decodeFirst : Decodes first (fun _ => ()) := by
  intro y _ _
  exact Subsingleton.elim _ _

private theorem decodeSecond : Decodes second readBit := by
  intro y z
  cases y <;> fin_cases z <;> norm_num [second, readBit]

private theorem firstEntropy : entropy (first.row ()) = Real.log 2 := by
  norm_num [entropy, first, FiniteKernel.row, Real.negMulLog_eq_neg, Real.log_div]
  ring

private theorem secondEntropy (b : Bool) :
    entropy (second.row b) = if b then Real.log 2 else 0 := by
  cases b <;> norm_num [entropy, Fin.sum_univ_three, second, FiniteKernel.row,
    Real.negMulLog_eq_neg, Real.log_div]
  ring

private theorem single (K : FiniteKernel Unit (Fin 3)) :
    logNormalizer original K = entropy (K.row ()) := by
  simp [logNormalizer, boltzmannPartition, boltzmannWeight, original, FiniteLaw.pointMass]

private theorem middle : corrected original first = fairBoolLaw := by
  apply FiniteLaw.ext_mass
  funext z
  simp [corrected, tilted, boltzmannPosterior, boltzmannWeight, boltzmannPartition,
    original, FiniteLaw.pointMass, first, fairBoolLaw, FiniteKernel.row]

/-- The second correction turns the old fair preference into three equal masses. -/
theorem corrected_uniform : corrected fairBoolLaw second = FiniteLaw.uniform := by
  apply FiniteLaw.ext_mass
  funext z
  have e (b : Bool) : Real.exp (- -entropy (second.row b)) = if b then 2 else 1 := by
    cases b <;> simp [secondEntropy, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  simp only [corrected, FiniteKernel.predictive_mass, tilted, boltzmannPosterior,
    boltzmannPartition, boltzmannWeight, Fintype.sum_bool, e]
  fin_cases z <;> norm_num [FiniteLaw.uniform, fairBoolLaw, second]

/-- One correction and two corrections give strictly different laws. -/
theorem strict_penalty : 0 < penalty original first second := by
  apply (penalty_nonneg original first second _ _ decodeFirst decodeSecond).lt_of_ne
  intro he
  have hu := (penalty_zero_iff_entropy_constant original first second _ _ decodeFirst decodeSecond).mp he.symm
  have h0 := hu () (by norm_num [original, FiniteLaw.pointMass]) false (by norm_num [first])
  have h1 := hu () (by norm_num [original, FiniteLaw.pointMass]) true (by norm_num [first])
  rw [secondEntropy] at h0 h1
  norm_num at h0 h1
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

theorem exact_penalty :
    penalty original first second = Real.log (9 / 8) / 2 := by
  have ha : logNormalizer original first = Real.log 2 := by
    simp [logNormalizer, boltzmannPartition, boltzmannWeight, original,
      FiniteLaw.pointMass, firstEntropy]
  have hb : logNormalizer fairBoolLaw second = Real.log (3 / 2) := by
    norm_num [logNormalizer, boltzmannPartition, boltzmannWeight, secondEntropy,
      fairBoolLaw, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hc : logNormalizer original (second.comp first) = 3 * Real.log 2 / 2 := by
    rw [single, entropy_comp first second readBit decodeSecond, firstEntropy]
    simp only [conditionalEntropy, Fintype.sum_bool, secondEntropy]
    norm_num [FiniteKernel.row, first]
    ring
  rw [penalty, ha, middle, hb, hc]
  have identity : (9 / 8 : ℝ) = (3 / 2) ^ 2 / 2 := by norm_num
  rw [identity, Real.log_div (by norm_num : ((3 / 2 : ℝ) ^ 2) ≠ 0) (by norm_num), Real.log_pow]
  push_cast
  ring

/-- A hard preference against a report that cannot arise is admissible. -/
example : corrected (FiniteLaw.pointMass false) second = FiniteLaw.pointMass 0 := by
  apply FiniteLaw.ext_mass
  funext z
  fin_cases z <;> simp [corrected, tilted, boltzmannPosterior, boltzmannPartition,
    boltzmannWeight, FiniteLaw.pointMass, second, FiniteKernel.row]

/-- Erasing both labels defeats every choice of admissible reported preference. -/
theorem erasure (r : FiniteLaw Bool)
    (hr : Supports (DecisionRisk.eraseBit.predictive fairBoolLaw) r) :
    let M := UniversalCorrection.witness fairBoolLaw
    UniversalCorrection.contrast M true false <
      UniversalCorrection.contrast (UniversalCorrection.replace DecisionRisk.eraseBit r M)
        true false := by
  have hne : ¬ ∃ read, Decodes DecisionRisk.eraseBit read := by
    rintro ⟨read, hd⟩
    have h0 := hd false false (by norm_num [DecisionRisk.eraseBit, FiniteKernel.deterministic])
    have h1 := hd true false (by norm_num [DecisionRisk.eraseBit, FiniteKernel.deterministic])
    exact Bool.false_ne_true (h0.symm.trans h1)
  have he := mt (UniversalCorrection.witness_exact_iff fairBoolLaw DecisionRisk.eraseBit
    (by intro y; norm_num [fairBoolLaw]) r hr).mp hne
  have hb := (UniversalCorrection.witness_error fairBoolLaw DecisionRisk.eraseBit r hr).2
  exact lt_of_le_of_ne (sub_nonneg.mp (hb.symm ▸ informationLoss_nonneg _ _ _)) (Ne.symm he)

end
end PreferenceCorrectionChecks

#print axioms FEP.PreferenceCorrection.tilted_pos_iff
#print axioms FEP.PreferenceCorrection.tilted_support
#print axioms FEP.PreferenceCorrection.corrected_support
#print axioms FEP.PreferenceCorrection.admissible_iff
#print axioms FEP.PreferenceCorrection.tilted_cost
#print axioms FEP.PreferenceCorrection.excess
#print axioms FEP.PreferenceCorrection.constant_increase
#print axioms FEP.PreferenceCorrection.lower_certificate
#print axioms FEP.PreferenceCorrection.minimax_iff
#print axioms FEP.PreferenceCorrection.minimax
#print axioms FEP.PreferenceCorrection.flat_pushforward_iff
#print axioms FEP.PreferenceCorrection.adjusted_fullSupport
#print axioms FEP.PreferenceCorrection.efe_adjusted
#print axioms FEP.PreferenceCorrection.posterior_adjusted

#print axioms FEP.ConditionalRefinement.entropy_constant_iff
#print axioms FEP.ConditionalRefinement.decodes_comp
#print axioms FEP.ConditionalRefinement.stagewise_increase
#print axioms FEP.ConditionalRefinement.penalty_eq
#print axioms FEP.ConditionalRefinement.penalty_nonneg
#print axioms FEP.ConditionalRefinement.penalty_zero_iff
#print axioms FEP.ConditionalRefinement.entropy_comp
#print axioms FEP.ConditionalRefinement.penalty_zero_iff_entropy_constant

#print axioms FEP.UniversalCorrection.preserves_contrasts
#print axioms FEP.UniversalCorrection.matched_outcomes
#print axioms FEP.UniversalCorrection.witness_error
#print axioms FEP.UniversalCorrection.witness_exact_iff
#print axioms FEP.UniversalCorrection.universal_iff

#print axioms PreferenceCorrectionChecks.corrected_uniform
#print axioms PreferenceCorrectionChecks.strict_penalty
#print axioms PreferenceCorrectionChecks.exact_penalty
#print axioms PreferenceCorrectionChecks.erasure
