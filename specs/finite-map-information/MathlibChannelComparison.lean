import MathlibTicketKernel
import FepSketches.decision_risk
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Native Bayes risk under a finite ticket postprocessor

The weighted-Dirac embedding sends the normalized ticket kernels to
Mathlib Markov kernels. A supplied ticket postprocessor identifies the
target with a native composite and gives the corresponding risk order.
-/

namespace FEP.TicketExperiment

open FEP.FiniteMAP FEP.NativeBlanket MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

noncomputable section

variable {n m k : ℕ}

/-- Use the packaged weighted-Dirac embedding on each normalized row. -/
abbrev nativeKernel (c : Channel n m) : Kernel (Fin n) (Fin m) := embeddedKernel (finiteKernel c)

theorem nativeKernel_compose (first : Channel n m) (post : Channel m k) :
    nativeKernel (FiniteChannel.compose first post) = nativeKernel post ∘ₖ nativeKernel first := by
  change embeddedKernel (finiteKernel (FiniteChannel.compose first post)) = _
  rw [finiteKernel_compose, embeddedKernel_comp]

theorem equivalent_nativeKernel {a b : Channel n m}
    (equiv : FiniteChannel.ProbabilityEquivalent a b) : nativeKernel a = nativeKernel b :=
  congrArg (fun kernel => embeddedKernel kernel) (equivalent_finiteKernel equiv)

/-- A stochastic simulation witness on tickets orders Mathlib Bayes risk
for every native prior, measurable action space, and extended nonnegative loss. -/
theorem bayesRisk_le_of_postprocessing {source : Channel n m} {target : Channel n k}
    (witness : FiniteChannel.IsPostprocessing source target)
    {Action : Type*} [MeasurableSpace Action] (loss : Fin n → Action → ℝ≥0∞)
    (prior : Measure (Fin n)) :
    bayesRisk loss (nativeKernel source) prior ≤ bayesRisk loss (nativeKernel target) prior := by
  obtain ⟨post, equiv⟩ := witness
  rw [← equivalent_nativeKernel equiv, nativeKernel_compose]
  exact FEP.DecisionRisk.bayesRisk_mono_under_observationGarbling loss (nativeKernel source) prior (nativeKernel post)

#print axioms nativeKernel_compose
#print axioms equivalent_nativeKernel
#print axioms bayesRisk_le_of_postprocessing

end

end FEP.TicketExperiment
