import FepSketches.decision_risk
import FepSketches.policy_tree
import FepSketches.perception_action_loop
import FepSketches.efe_policy_selection

/-! Imported uses of the feedback results, including boundary cases.
Run with warnings as errors from the pinned Lean project. -/

namespace Feedback.Sensing

open FEP FEP.ActiveInference FEP.ControlledMarkov FEP.PolicyTrees FEP.FiniteInformation

section
variable {X A Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
  (T : A → FiniteKernel X X) (L : A → FiniteKernel X Y)
  (f g : List Y → FiniteLaw X) (t : PolicyTree A Y n) (h : List Y) (p : FiniteLaw X)

example :
    filterSum T L f (sensingInformation T L) n t h p =
      entropy p - terminalEntropy T L f n t h p +
        filterSum T L f (fun _ q a => entropy ((T a).predictive q) - entropy q) n t h p :=
  filter_information_telescope T L f t h p

example :
    filterSum T L f (sensingInformation T L) n t h p + terminalEntropy T L f n t h p +
        filterSum T L f (fun _ q a => forgottenEntropy q (T a)) n t h p =
      entropy p + filterSum T L f (fun _ q a => conditionalEntropy q (T a)) n t h p :=
  filter_information_balance T L f t h p

example :
    filterSum T L f (sensingInformation T L) n t h p ≤
      entropy p + filterSum T L f (fun _ q a => conditionalEntropy q (T a)) n t h p :=
  (filter_information_bounds T L f t h p).2

example : terminalEntropy T L f n t h p = terminalEntropy T L g n t h p :=
  filterValue_fallback_independent T L f g _ _ t h p

example [DecidableEq X] (d : A → X → X) :
    filterSum (fun a => FiniteKernel.deterministic (d a)) L f
      (sensingInformation (fun a => FiniteKernel.deterministic (d a)) L) n t h p ≤ entropy p :=
  filter_information_deterministic_le_entropy L f d t h p

example [DecidableEq X] :
    filterSum (fun _ => FiniteKernel.identity) L f
        (sensingInformation (fun _ => FiniteKernel.identity) L) n t h p =
      historySum L f (fun _ q K => mutualInformation (K.joint q)) n t h p :=
  filter_information_static L f t h p
end

example :
    let L := fun _ : Bool => (FiniteKernel.identity : FiniteKernel Bool Bool)
    let I := filterSum resetOnTrue L (fun _ => fairBoolLaw)
      (sensingInformation resetOnTrue L) 2 boolFeedbackTree [] fairBoolLaw
    entropy fairBoolLaw = Real.log 2 ∧ I = 3 * Real.log 2 / 2 ∧ entropy fairBoolLaw < I :=
  resetOnTrue_information

example :
    let L := fun _ : Bool => freshBitKernel
    let I := filterSum boolActionTransition L (fun _ => fairBoolLaw)
      (sensingInformation boolActionTransition L) 2 boolFeedbackTree [] fairBoolLaw
    let J := twoStepPathJoint boolActionTransition L boolFeedbackTree fairBoolLaw
    I = 0 ∧ mutualInformation J = Real.log 2 ∧ I < mutualInformation J :=
  feedback_path_information

end Feedback.Sensing

namespace Feedback.Observers

open FEP FEP.FiniteInformation FEP.PolicyTrees FEP.PerceptionActionLoop.Forecast
variable {X A Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
  (M N : Observer X A Y) (t : PolicyTree A Y n) (p q : FiniteLaw X)
  (hpq : ∀ x, p x ≠ 0 → 0 < q x) (h : Supported M N n t p)
include hpq h

-- This direction requires containment only on actual reports.
example (w : Fin n → Y) (hw : M.reports n t p w ≠ 0) :
    0 < N.reports n t q w ∧
      ∀ x, M.finalBelief n t p w x ≠ 0 → 0 < N.finalBelief n t q w x :=
  ⟨reports_support M N t p q hpq h w hw, finalBelief_support M N t p q hpq h w hw⟩

-- A positive loss somewhere strictly improves the weak bound.
example (hl : ¬ Lossless M N n t p q) :
    finiteKL (M.reports n t p) (N.reports n t q) + total M N 0 finiteKL n t p q <
      finiteKL p q + total M N (mismatch M N) 0 n t p q :=
  lt_of_le_of_ne (transcript_KL_le M N t p q hpq h)
    (mt (transcript_KL_eq_iff M N t p q hpq h).mp hl)

-- A terminal recognition score with a distributional lower bound.
example :
    entropy (M.reports n t p) ≤
      ∑ w, M.reports n t p w * N.transcriptVFE t q w (M.finalBelief n t p w) := by
  rw [← sub_nonneg, mean_transcriptVFE_gap M N t p q hpq h, total_terminal_eq_mean]
  exact add_nonneg (finiteKL_nonneg _ _) (Finset.sum_nonneg fun w _ =>
    mul_nonneg ((M.reports n t p).nonneg w) (finiteKL_nonneg _ _))

omit hpq h in
example : 0 < predictionLoss resetObserver resetObserver
    (FiniteLaw.pointMass false) FiniteLaw.uniform () := by
  rw [resetObserver_loss]
  exact Real.log_pos (by norm_num)

-- A single path divergence can be computed from a mean terminal VFE
-- and the expected information discarded between successive states.
example :
    finiteKL (M.pathLaw t p) (N.pathLaw t q) =
      (∑ w, M.reports n t p w * N.transcriptVFE t q w (M.finalBelief n t p w)) -
        entropy (M.reports n t p) + total M N (predictionLoss M N) 0 n t p q := by
  rw [pathLaw_KL_balance M N t p q hpq h, mean_transcriptVFE_gap M N t p q hpq h]

end Feedback.Observers

namespace Feedback.Decisions

open FEP FEP.FiniteInformation FEP.NativeBlanket FEP.DecisionRisk
open scoped ENNReal

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

-- Any report's excess expected posterior surprise, evaluated on the original joint.
example (p : FiniteLaw X) (K : FiniteKernel X Y)
    (D : FiniteKernel Y X) (hD : DecoderSupport p K D) (f : Y → FiniteLaw X) :
    posteriorLogLoss p K D =
      entropy p - mutualInformation (K.joint p) +
        conditionalKL (K.predictive p) (bayesReverse p K f) D := by
  rw [← posteriorLogLoss_bayesReverse p K f, ← posteriorLogLoss_regret p K D hD f,
    add_sub_cancel]

-- The excess log loss bounds the price of reconstructing the original experiment.
example (p : FiniteLaw X) (K : FiniteKernel X Y) (G : FiniteKernel Y Z) (D : FiniteKernel Z X)
    (hD : DecoderSupport p (G.comp K) D) (f : Y → FiniteLaw X) (g : Z → FiniteLaw Y) :
    conditionalKL p K ((bayesReverse (K.predictive p) G g).comp (G.comp K)) ≤
      posteriorLogLoss p (G.comp K) D - posteriorLogLoss p K (bayesReverse p K f) := by
  rw [garbledLogLoss_gap p K G D hD f (fun _ => p)]
  exact (garbling_recovery_le_information_loss p K G g).trans
    (le_add_of_nonneg_right (conditionalKL_nonneg _ _ _))

-- Under a positive prior, equal extended loss requires recovery for every state.
example (p : FiniteLaw X) (hp : ∀ x, 0 < p x) (K : FiniteKernel X Y) (G : FiniteKernel Y Z)
    (D : FiniteKernel Z X) (f : Y → FiniteLaw X)
    (he : extendedPosteriorLogLoss p (G.comp K) D =
      extendedPosteriorLogLoss p K (bayesReverse p K f)) :
    ∃ R : FiniteKernel Z Y, R.comp (G.comp K) = K := by
  obtain ⟨⟨R, hr⟩, _⟩ := (extendedGarbledLogLoss_eq_iff p K G D f (fun _ => p)).mp he
  refine ⟨R, FiniteKernel.ext_mass ?_⟩
  funext x y
  exact congrFun (congrArg FiniteLaw.mass (hr x (hp x))) y

-- A point prior makes the erasure recoverable on occupied experiment rows only.
example : RecoversExperiment (FiniteLaw.pointMass false) FiniteKernel.identity eraseBit eraseBit ∧
    ¬ RecoversExperiment boolFairLaw FiniteKernel.identity eraseBit eraseBit := by
  constructor
  · intro x hx
    rw [FiniteKernel.comp_identity_right]
    cases x
    · apply FiniteLaw.ext_mass
      funext y
      cases y <;> norm_num [eraseBit, FiniteKernel.identity, FiniteKernel.deterministic,
        FiniteKernel.predictive_mass, FiniteKernel.row, Fintype.sum_bool]
    · norm_num [FiniteLaw.pointMass] at hx
  · intro h
    exact erasedBit_information_loss.2.2.2 ⟨_, h⟩

-- Native KL of the two observation-state pairs diverges for the forbidden decoder.
example :
    let A := bayesReverse boolFairLaw eraseBit (fun _ => boolFairLaw)
    let q := eraseBit.predictive boolFairLaw
    InformationTheory.klDiv (embeddedLaw (A.joint q)) (embeddedLaw (eraseBit.joint q)) = ∞ := by
  intro A q
  have h := erasedBit_forbidden_report.2.2.2
  rw [extendedPosteriorLogLoss_decomposition _ _ _ (fun _ => boolFairLaw),
    ENNReal.add_eq_top] at h
  exact h.resolve_left ENNReal.ofReal_ne_top

end Feedback.Decisions

namespace Feedback.Preferences

open FEP FEP.ActiveInference FEP.EFEPolicy FEP.ControlledMarkov FEP.FiniteInformation
  MeasureTheory Filter Topology
open scoped ENNReal MeasureTheory

variable {P X Y : Type*} [Fintype P] [Fintype X] [Fintype Y]
  [MeasurableSpace P] [DiscreteMeasurableSpace P]
  [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

example (M : GenerativeModel P X Y) (γ : ℝ) (hγ : 0 < γ) :
    0 < hardPolicyPartition M γ ↔ ∃ Q, extendedControlObjective M γ Q ≠ ∞ :=
  (hardPolicyPartition_pos_iff M γ).trans (policyFeasible_iff_finite M γ hγ)

example (M : GenerativeModel P X Y) (γ : ℝ) (hγ : 0 < γ)
    (h : policyFeasible M) (Q : FiniteLaw P) :
    let opt := hardPolicyPosterior M γ h
    extendedControlObjective M γ Q =
      extendedControlObjective M γ opt +
        ENNReal.ofReal γ⁻¹ * InformationTheory.klDiv
          (finiteWeightMeasure Q) (finiteWeightMeasure opt) := by
  dsimp only
  rw [(hardPolicyPosterior_minimizes M γ hγ h).1, extendedControlObjective_gap M γ hγ h Q]

example (M : GenerativeModel P X Y) (γ : ℝ) (hγ : 0 < γ)
    (h : policyFeasible M) (Q : FiniteLaw P) (hne : Q ≠ hardPolicyPosterior M γ h) :
    extendedControlObjective M γ (hardPolicyPosterior M γ h) <
      extendedControlObjective M γ Q := by
  obtain ⟨hle, he⟩ := (hardPolicyPosterior_minimizes M γ hγ h).2 Q
  exact lt_of_le_of_ne hle fun hc => hne (he.mp hc.symm)

example (M : GenerativeModel P X Y) (γ : ℝ) (hγ : 0 < γ)
    (h : policyFeasible M) (a : P) :
    Tendsto (fun t => controlPosterior M.policyPrior γ (penalizedEFE M t) a)
      atTop (𝓝 (controlPosterior (hardPolicyPosterior M 0 h) γ (expectedFreeEnergy M) a)) := by
  rw [← (hardPolicyPosterior_masked_prior M γ h).2]
  exact tendsto_hardPolicyPosterior M γ hγ h a

example : let M := resetOrReveal fairBoolLaw
    controlPosterior M.policyPrior 1 (expectedFreeEnergy M) true = 2 / 3 ∧
      extendedControlObjective M 1 (FiniteLaw.pointMass false) =
        ENNReal.ofReal (Real.log 2) := by
  exact ⟨resetOrReveal_optimum.1, resetOrReveal_optimum.2.2.choose_spec.2⟩

example : let M := resetOrReveal (FiniteLaw.pointMass true)
    (∀ Q, extendedControlObjective M 1 Q = ∞) ∧
      ∀ t, controlPosterior M.policyPrior 1 (penalizedEFE M t) = M.policyPrior :=
  ⟨resetOrReveal_infeasible.2.2, fun t =>
    penalizedPolicy_of_infeasible _ resetOrReveal_infeasible.1 1 t⟩

end Feedback.Preferences

-- decision_risk.lean
#print axioms FEP.DecisionRisk.bayesReverse_decoderSupport
#print axioms FEP.DecisionRisk.conditionalKL_zero_iff_on_support
#print axioms FEP.DecisionRisk.erasedBit_forbidden_report
#print axioms FEP.DecisionRisk.erasedBit_information_loss
#print axioms FEP.DecisionRisk.erasedBit_unused_row
#print axioms FEP.DecisionRisk.extendedGarbledLogLoss_decomposition
#print axioms FEP.DecisionRisk.extendedGarbledLogLoss_eq_iff
#print axioms FEP.DecisionRisk.extendedPosteriorLogLoss_decomposition
#print axioms FEP.DecisionRisk.extendedPosteriorLogLoss_eq_of_support
#print axioms FEP.DecisionRisk.extendedPosteriorLogLoss_eq_top_iff
#print axioms FEP.DecisionRisk.extendedPosteriorLogLoss_minimum
#print axioms FEP.DecisionRisk.finiteKL_kernel_balance
#print axioms FEP.DecisionRisk.garbledLogLoss_eq_iff
#print axioms FEP.DecisionRisk.garbledLogLoss_gap
#print axioms FEP.DecisionRisk.garbling_recovery_le_information_loss
#print axioms FEP.DecisionRisk.mutualInformation_eq_iff_recovery
#print axioms FEP.DecisionRisk.mutualInformation_eq_mean_row_KL
#print axioms FEP.DecisionRisk.mutualInformation_garbling_gap
#print axioms FEP.DecisionRisk.posteriorLogLoss_bayesReverse
#print axioms FEP.DecisionRisk.posteriorLogLoss_eq_conditionalCrossEntropy
#print axioms FEP.DecisionRisk.posteriorLogLoss_eq_conditionalEntropy
#print axioms FEP.DecisionRisk.posteriorLogLoss_eq_minimum_iff
#print axioms FEP.DecisionRisk.posteriorLogLoss_minimum
#print axioms FEP.DecisionRisk.posteriorLogLoss_regret
#print axioms FEP.DecisionRisk.predictive_support_pair
#print axioms FEP.DecisionRisk.revealingBit_decoder_regret
#print axioms FEP.DecisionRisk.reverse_support_pair

-- efe_policy_selection.lean
#print axioms FEP.EFEPolicy.extendedControlObjective_eq_of_supported
#print axioms FEP.EFEPolicy.extendedControlObjective_gap
#print axioms FEP.EFEPolicy.extendedControlObjective_ne_top_iff
#print axioms FEP.EFEPolicy.hardPolicyObjective_eq
#print axioms FEP.EFEPolicy.hardPolicyObjective_value
#print axioms FEP.EFEPolicy.hardPolicyPartition_pos_iff
#print axioms FEP.EFEPolicy.hardPolicyPartition_zero
#print axioms FEP.EFEPolicy.hardPolicyPosterior_eq_of_fullSupport
#print axioms FEP.EFEPolicy.hardPolicyPosterior_masked_prior
#print axioms FEP.EFEPolicy.hardPolicyPosterior_minimizes
#print axioms FEP.EFEPolicy.hardPolicyPosterior_pos_iff
#print axioms FEP.EFEPolicy.hardPolicyPosterior_supported
#print axioms FEP.EFEPolicy.hardPolicyWeight_nonneg
#print axioms FEP.EFEPolicy.hardPolicyWeight_pos_iff
#print axioms FEP.EFEPolicy.hardPolicy_infeasible
#print axioms FEP.EFEPolicy.penalizedPolicy_of_infeasible
#print axioms FEP.EFEPolicy.policyAllowed_iff_ne_top
#print axioms FEP.EFEPolicy.policyFeasible_iff_finite
#print axioms FEP.EFEPolicy.resetOrReveal_allowed
#print axioms FEP.EFEPolicy.resetOrReveal_infeasible
#print axioms FEP.EFEPolicy.resetOrReveal_optimum
#print axioms FEP.EFEPolicy.resetOrReveal_scores
#print axioms FEP.EFEPolicy.tendsto_hardPolicyPosterior
#print axioms FEP.EFEPolicy.tendsto_penalizedPartition

-- policy_tree.lean
#print axioms FEP.PolicyTrees.feedback_path_information
#print axioms FEP.PolicyTrees.filterSum_sub
#print axioms FEP.PolicyTrees.filterValue_fallback_independent
#print axioms FEP.PolicyTrees.filterValue_nonneg
#print axioms FEP.PolicyTrees.filter_information_balance
#print axioms FEP.PolicyTrees.filter_information_bounds
#print axioms FEP.PolicyTrees.filter_information_deterministic_le_entropy
#print axioms FEP.PolicyTrees.filter_information_static
#print axioms FEP.PolicyTrees.filter_information_telescope
#print axioms FEP.PolicyTrees.information_eq_entropy_sub_sensed_mean
#print axioms FEP.PolicyTrees.predictive_entropy_change
#print axioms FEP.PolicyTrees.resetOnTrue_information

-- perception_action_loop.lean
#print axioms FEP.PerceptionActionLoop.Forecast.finalBelief_support
#print axioms FEP.PerceptionActionLoop.Forecast.forecast_support
#print axioms FEP.PerceptionActionLoop.Forecast.mean_transcriptVFE_balance
#print axioms FEP.PerceptionActionLoop.Forecast.mean_transcriptVFE_eq_iff
#print axioms FEP.PerceptionActionLoop.Forecast.mean_transcriptVFE_gap
#print axioms FEP.PerceptionActionLoop.Forecast.pathKernel_support
#print axioms FEP.PerceptionActionLoop.Forecast.pathLaw_KL
#print axioms FEP.PerceptionActionLoop.Forecast.pathLaw_KL_balance
#print axioms FEP.PerceptionActionLoop.Forecast.predictionLoss_of_reset
#print axioms FEP.PerceptionActionLoop.Forecast.predictionLoss_total_nonneg
#print axioms FEP.PerceptionActionLoop.Forecast.predictionLoss_total_zero_iff
#print axioms FEP.PerceptionActionLoop.Forecast.reports_KL_step
#print axioms FEP.PerceptionActionLoop.Forecast.reports_support
#print axioms FEP.PerceptionActionLoop.Forecast.resetObserver_loss
#print axioms FEP.PerceptionActionLoop.Forecast.step_balance
#print axioms FEP.PerceptionActionLoop.Forecast.total_terminal_eq_mean
#print axioms FEP.PerceptionActionLoop.Forecast.transcript_KL_balance
#print axioms FEP.PerceptionActionLoop.Forecast.transcript_KL_eq_iff
#print axioms FEP.PerceptionActionLoop.Forecast.transcript_KL_le
#print axioms FEP.PerceptionActionLoop.Forecast.transcript_logScore_balance
#print axioms FEP.PerceptionActionLoop.Forecast.update_support
