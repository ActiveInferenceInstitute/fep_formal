import PolicyDistortion

/-! A lossless change of observation alphabet can reverse the posterior mode. -/

open FEP FEP.ActiveInference FEP.PolicyDistortion FEP.FiniteInformation ObservationLoss

namespace PolicyDistortionChecks
noncomputable section

def model : GenerativeModel Bool Bool Bool where
  initialState := fairBoolLaw
  transition a :=
    { mass := fun _ x => if x = a then 3 / 4 else 1 / 4
      nonneg := by intro _ x; split <;> norm_num
      sum_one := by intro _; cases a <;> norm_num }
  likelihood := FiniteKernel.identity
  preferences := fairBoolLaw
  policyPrior :=
    { mass := fun a => if a then 4 / 7 else 3 / 7
      nonneg := by intro a; cases a <;> norm_num
      sum_one := by norm_num }

/-- Keep the false label and randomly subdivide the true label. -/
def splitLabel : FiniteKernel Bool (Fin 3) where
  mass y z := if y then (if z = 0 then 0 else 1 / 2) else (if z = 0 then 1 else 0)
  nonneg y z := by cases y <;> fin_cases z <;> norm_num
  sum_one y := by cases y <;> norm_num [Fin.sum_univ_three]

def decode (z : Fin 3) : Bool := decide (z ≠ 0)

private theorem decodable : Decodes splitLabel decode := by
  intro y z
  cases y <;> fin_cases z <;> norm_num [splitLabel, decode]

private theorem state (a x : Bool) :
    predictedState model a x = if x = a then 3 / 4 else 1 / 4 := by
  cases a <;> cases x <;> norm_num [predictedState, model, fairBoolLaw]

private theorem outcome (a : Bool) : predictedOutcome model a = predictedState model a :=
  FiniteKernel.predictive_identity _

private theorem support : FullSupport model where
  state_pos a x := by rw [state]; split <;> norm_num
  outcome_pos a y := by rw [outcome, state]; split <;> norm_num
  preference_pos y := by norm_num [model, fairBoolLaw]

private theorem reported_support : FullSupport (report model splitLabel) where
  state_pos := support.state_pos
  outcome_pos a z := by
    have he : predictedOutcome (report model splitLabel) a =
        splitLabel.predictive (predictedOutcome model a) :=
      FiniteKernel.predictive_comp _ _ _
    rw [he, outcome]
    cases a <;> fin_cases z <;> norm_num [state, splitLabel]
  preference_pos z := by
    fin_cases z <;> norm_num [report, model, fairBoolLaw, splitLabel]

example (a : Bool) : informationLoss model splitLabel a = 0 :=
  refinement_information model splitLabel decode decodable a

private theorem distortion_value (a : Bool) :
    distortion model splitLabel a = (if a then 3 / 4 else 1 / 4) * Real.log 2 := by
  rw [refinement_distortion model splitLabel decode decodable a
    (fun y _ => support.preference_pos y), outcome]
  cases a <;> norm_num [conditionalEntropy, state, entropy, FiniteKernel.row, splitLabel,
    Fin.sum_univ_three, Real.negMulLog_eq_neg, Real.log_div] <;> ring

private theorem equal_efe : expectedFreeEnergy model true = expectedFreeEnergy model false := by
  rw [expectedFreeEnergy_eq_risk_add_ambiguity _ _ support,
    expectedFreeEnergy_eq_risk_add_ambiguity _ _ support,
    risk_eq_crossEntropy_sub_entropy _ _ support,
    risk_eq_crossEntropy_sub_entropy _ _ support]
  simp only [pragmaticCost, outcome, ambiguity, conditionalEntropy, crossEntropy, entropy,
    Fintype.sum_bool, state]
  norm_num [model, fairBoolLaw, FiniteKernel.row, FiniteKernel.identity,
    FiniteKernel.deterministic, Real.negMulLog_eq_neg]
  ring

private theorem old_odds (γ : ℝ) :
    policyPosterior γ model support true / policyPosterior γ model support false = 4 / 3 := by
  change (policyWeight γ model true / policyPartition γ model) /
    (policyWeight γ model false / policyPartition γ model) = _
  rw [div_div_div_cancel_right₀ (policyPartition_pos γ model).ne', policyWeight,
    policyWeight, equal_efe, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  norm_num [model]

theorem new_log_odds (γ : ℝ) :
    Real.log (policyPosterior γ (report model splitLabel) reported_support true /
      policyPosterior γ (report model splitLabel) reported_support false) =
        Real.log (4 / 3) - γ * Real.log 2 / 2 := by
  rw [log_odds_change model splitLabel γ support reported_support true false
    (by norm_num [model]) (by norm_num [model]), old_odds, distortion_value, distortion_value]
  simp
  ring

theorem mode_reversal :
    policyPosterior 1 model support false < policyPosterior 1 model support true ∧
    policyPosterior 1 (report model splitLabel) reported_support true <
      policyPosterior 1 (report model splitLabel) reported_support false := by
  constructor
  · rw [← one_lt_div ((posterior_pos_iff _ _ support false).mpr (by norm_num [model])),
      old_odds]
    norm_num
  · have ha := (posterior_pos_iff _ 1 reported_support true).mpr
      (by norm_num [report, model])
    have hb := (posterior_pos_iff _ 1 reported_support false).mpr
      (by norm_num [report, model])
    rw [← div_lt_one hb, ← Real.log_neg_iff (div_pos ha hb), new_log_odds]
    have hs : Real.log ((4 / 3 : ℝ) ^ 2) < Real.log 2 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hs
    norm_num at hs
    linarith

end
end PolicyDistortionChecks


#print axioms preferenceChange_eq
#print axioms informationLoss_nonneg
#print axioms informationLoss_zero_iff
#print axioms efe_change
#print axioms distortion_eq_shift
#print axioms decoded_predictive
#print axioms refinement_information
#print axioms refinement_preference
#print axioms refinement_distortion
#print axioms posterior_pos_iff
#print axioms log_odds_change
#print axioms reported_mode_pair_iff
#print axioms objective_regret
#print axioms objective_minimum_iff
#print axioms posterior_divergence
#print axioms posterior_eq_iff
#print axioms PolicyDistortionChecks.new_log_odds
#print axioms PolicyDistortionChecks.mode_reversal
