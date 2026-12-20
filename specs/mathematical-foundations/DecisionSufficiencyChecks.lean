import DecisionPolicy

/-! Saturation at erasure and the role of zero prior mass. -/

open FEP FEP.DecisionRisk FEP.DecisionSufficiency
namespace DecisionSufficiencyChecks
noncomputable section

def mismatch (x a : Bool) : ℝ := if x = a then 0 else 1

private theorem fair_price (x : Bool) :
    price boolFairLaw FiniteKernel.identity eraseBit x false = 1 / 2 := by
  have h := bayesReverse_joint boolFairLaw (eraseBit.comp FiniteKernel.identity)
    (fun _ => boolFairLaw) false x
  rw [← price] at h
  simpa [FiniteKernel.comp_identity_right, boolFairLaw, eraseBit,
    FiniteKernel.deterministic] using h

/-- The single active output gives a sharp bound, even with a null output. -/
example :
    FiniteActions.value mismatch boolFairLaw FiniteKernel.identity -
        FiniteActions.value mismatch boolFairLaw (eraseBit.comp FiniteKernel.identity) =
      (∑ x, (1 - 0 : ℝ) * ∑ z, localLoss boolFairLaw FiniteKernel.identity eraseBit x z) ∧
    (∑ x, ∑ z, localLoss boolFairLaw FiniteKernel.identity eraseBit x z) = 1 / 2 := by
  have active (x : Bool) :
      localLoss boolFairLaw FiniteKernel.identity eraseBit x false = 1 / 4 := by
    unfold localLoss DecisionSufficiency.residual
    rw [fair_price]
    cases x <;> norm_num [JointRiskMargins.opposed, ticket_gap, boolFairLaw, eraseBit,
      FiniteKernel.identity, FiniteKernel.deterministic, max_def, min_def]
  have unused (x : Bool) :
      localLoss boolFairLaw FiniteKernel.identity eraseBit x true = 0 := by
    simp [localLoss, DecisionSufficiency.residual, eraseBit, FiniteKernel.deterministic, JointRiskMargins.opposed]
  rw [FiniteKernel.comp_identity_right]
  simp only [Fintype.sum_bool, active, unused]
  norm_num [FiniteActions.binary_value_eq,
    JointRiskMargins.value_eq, JointRiskMargins.opposed, JointRiskMargins.gap_eq, mismatch,
    boolFairLaw, eraseBit, FiniteKernel.identity, FiniteKernel.deterministic, max_def, min_def]

/-- Erasing a known bit loses nothing even though the channel has no global inverse. -/
example : ∀ x z, testLoss (FiniteLaw.pointMass false) FiniteKernel.identity eraseBit x z = 0 := by
  rw [tests_iff_recovery]
  refine ⟨FiniteKernel.identity, ?_⟩
  intro x hx
  cases x
  · rw [FiniteKernel.predictive_identity, FiniteKernel.comp_identity_right]
    rfl
  · simp [FiniteLaw.pointMass] at hx

end
end DecisionSufficiencyChecks
#print axioms FEP.DecisionSufficiency.price_mem
#print axioms FEP.DecisionSufficiency.ticket_gap
#print axioms FEP.DecisionSufficiency.residual_eq
#print axioms FEP.DecisionSufficiency.residual_centered
#print axioms FEP.DecisionSufficiency.localLoss_le
#print axioms FEP.DecisionSufficiency.deviation_eq
#print axioms FEP.DecisionSufficiency.reconstruction_error
#print axioms FEP.DecisionSufficiency.row_bound
#print axioms FEP.DecisionSufficiency.recovery_of_tests
#print axioms FEP.DecisionSufficiency.tests_iff_recovery
#print axioms FEP.DecisionSufficiency.tests_iff_information
#print axioms FEP.DecisionSufficiency.tests_iff_decisions
#print axioms FEP.DecisionSufficiency.strict_loss_iff
#print axioms FEP.DecisionSufficiency.value_bound
#print axioms FEP.DecisionSufficiency.test_bound
#print axioms FEP.DecisionPolicy.passes_iff
#print axioms FEP.DecisionPolicy.efe_correction_iff
#print axioms FEP.DecisionPolicy.posterior_criterion
