import PolicyDistortion
import FepSketches.controlled_markov

/-!
# Lossless finite reporting preserves policy selection

A finite report that keeps full support, preserves every policy's predicted
outcome law and the preference law, and leaves each policy's state experiment
recoverable, preserves expected free energy policy by policy. Consequently the
Boltzmann policy posterior is unchanged at every precision, every pairwise
comparison of expected free energy agrees, and the selected finite minimizer
remains a minimizer after reporting.
-/

open FEP FEP.FiniteInformation FEP.DecisionRisk FEP.ActiveInference
  FEP.PolicyDistortion FEP.ControlledMarkov ObservationLoss

namespace FEP.ReportSelection
noncomputable section

variable {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]

/-- A report is lossless for a model when the original model has full support,
the report preserves every policy's predicted outcome law and the preference
law, and every policy's predicted state experiment remains recoverable. -/
structure LosslessReport (M : GenerativeModel A X Y) (G : FiniteKernel Y Y) : Prop where
  support : FullSupport M
  outcome_preserved :
    ∀ a : A, G.predictive (predictedOutcome M a) = predictedOutcome M a
  preference_preserved : G.predictive M.preferences = M.preferences
  recovers :
    ∀ a : A, ∃ R, RecoversExperiment (predictedState M a) M.likelihood G R

variable (M : GenerativeModel A X Y) (G : FiniteKernel Y Y)

private theorem predictedState_report (a : A) :
    predictedState (report M G) a = predictedState M a := rfl

private theorem predictedOutcome_report (a : A) :
    predictedOutcome (report M G) a = G.predictive (predictedOutcome M a) :=
  FiniteKernel.predictive_comp _ _ _

private theorem preferences_report :
    (report M G).preferences = G.predictive M.preferences := rfl

private theorem distortion_eq_zero (h : LosslessReport M G) (a : A) :
    distortion M G a = 0 := by
  have hsupp : Supports (predictedOutcome M a) M.preferences :=
    fun y _ => h.support.preference_pos y
  have hpref : preferenceChange (predictedOutcome M a) M.preferences G = 0 := by
    rw [preferenceChange_eq (predictedOutcome M a) M.preferences G hsupp,
      h.outcome_preserved a, h.preference_preserved]
    exact sub_self _
  have hinfo : informationLoss M G a = 0 :=
    (informationLoss_zero_iff M G a).mpr (h.recovers a)
  unfold distortion
  rw [hpref, hinfo]
  ring

/-- A lossless report inherits the model's full support on the reported
outcome law. -/
theorem fullSupport_report_of_lossless (h : LosslessReport M G) :
    FullSupport (report M G) where
  state_pos a x := by
    rw [predictedState_report M G a]
    exact h.support.state_pos a x
  outcome_pos a z := by
    rw [predictedOutcome_report M G a, h.outcome_preserved a]
    exact h.support.outcome_pos a z
  preference_pos z := by
    rw [preferences_report M G, h.preference_preserved]
    exact h.support.preference_pos z

/-- A lossless report preserves expected free energy for every policy. -/
theorem efe_report_eq (h : LosslessReport M G) (a : A) :
    expectedFreeEnergy (report M G) a = expectedFreeEnergy M a := by
  have hsupp : Supports (predictedOutcome M a) M.preferences :=
    fun y _ => h.support.preference_pos y
  have hd : expectedFreeEnergy (report M G) a - expectedFreeEnergy M a = 0 := by
    rw [efe_change M G a hsupp]
    exact distortion_eq_zero M G h a
  exact sub_eq_zero.mp hd

/-- A lossless report preserves every pairwise order comparison of expected
free energy. -/
theorem report_preserves_efe_order (h : LosslessReport M G) (a b : A) :
    expectedFreeEnergy (report M G) a ≤ expectedFreeEnergy (report M G) b ↔
      expectedFreeEnergy M a ≤ expectedFreeEnergy M b := by
  constructor
  · intro hle
    rw [efe_report_eq M G h a, efe_report_eq M G h b] at hle
    exact hle
  · intro hle
    rw [efe_report_eq M G h a, efe_report_eq M G h b]
    exact hle

/-- A lossless report leaves the Boltzmann policy posterior unchanged at every
precision. -/
theorem report_preserves_policy_posterior (h : LosslessReport M G) (γ : ℝ) :
    policyPosterior γ M h.support =
      policyPosterior γ (report M G) (fullSupport_report_of_lossless M G h) := by
  rw [posterior_eq_iff M G γ h.support (fullSupport_report_of_lossless M G h)]
  refine ⟨0, fun a _ => ?_⟩
  exact mul_eq_zero.mpr (Or.inr (distortion_eq_zero M G h a))

/-- The original finite expected-free-energy minimizer is still a minimizer
after a lossless report, and every pairwise comparison agrees. -/
theorem report_preserves_selected_policy [Nonempty A] (h : LosslessReport M G) :
    (∀ b : A, expectedFreeEnergy (report M G)
        (finiteArgmin (expectedFreeEnergy M)) ≤ expectedFreeEnergy (report M G) b) ∧
      (∀ a b : A, expectedFreeEnergy (report M G) a ≤
          expectedFreeEnergy (report M G) b ↔
        expectedFreeEnergy M a ≤ expectedFreeEnergy M b) := by
  constructor
  · intro b
    rw [efe_report_eq M G h (finiteArgmin (expectedFreeEnergy M)),
      efe_report_eq M G h b]
    exact finiteArgmin_le (expectedFreeEnergy M) b
  · intro a b
    exact report_preserves_efe_order M G h a b

end
end FEP.ReportSelection
