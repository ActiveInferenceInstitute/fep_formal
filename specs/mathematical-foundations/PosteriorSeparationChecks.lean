import PosteriorSeparation

/-! Decodable and erased binary channels, strict separation and a failed tie. -/

open FEP FEP.DecisionRisk FEP.DecisionSufficiency FEP.JointRiskMargins
  FEP.PosteriorSeparation
namespace PosteriorSeparationChecks
noncomputable section

private def reveal : FiniteKernel Bool Bool := FiniteKernel.identity

/-- A midpoint ticket separates the only pair and detects every loss of
information, for any finite output type. -/
example {Z : Type*} [Fintype Z] (G : FiniteKernel Bool Z) :
    value (ticket true (1/2)) boolFairLaw reveal =
      value (ticket true (1/2)) boolFairLaw (G.comp reveal) ↔
    ∃ R, RecoversExperiment boolFairLaw reveal G R := by
  let L := fun _ : Unit => ticket true (1/2)
  have hs : Separates boolFairLaw reveal L := by
    intro y u hd
    have hn : y ≠ u := fun he => hd.2.2 (congrArg _ he)
    refine ⟨(), ?_⟩
    cases y <;> cases u <;>
      norm_num [Opposite, L, ticket_gap, reveal, boolFairLaw, FiniteKernel.identity,
        FiniteKernel.deterministic] at *
  simpa [Preserved, L] using preserved_iff_recovery boolFairLaw reveal G L hs

/-- At erasure both the overlap estimate and the value loss equal one quarter. -/
example :
    min |gap (ticket true (1/2)) boolFairLaw reveal false|
        |gap (ticket true (1/2)) boolFairLaw reveal true| * overlap eraseBit false true = 1/4 ∧
    value (ticket true (1/2)) boolFairLaw reveal -
      value (ticket true (1/2)) boolFairLaw (eraseBit.comp reveal) = 1/4 := by
  norm_num [value_eq, opposed, ticket_gap, overlap, boolFairLaw, reveal, eraseBit,
    FiniteKernel.identity, FiniteKernel.deterministic, FiniteKernel.comp, max_def, min_def]

/-- A ticket at an endpoint ties on one report. It misses complete erasure. -/
example :
    value (ticket true 0) boolFairLaw reveal =
      value (ticket true 0) boolFairLaw (eraseBit.comp reveal) ∧
    ¬ ∃ R, RecoversExperiment boolFairLaw reveal eraseBit R := by
  refine ⟨?_, erasedBit_information_loss.2.2.2⟩
  norm_num [value_eq, opposed, ticket_gap, boolFairLaw, reveal, eraseBit,
    FiniteKernel.identity, FiniteKernel.deterministic, FiniteKernel.comp, max_def, min_def]

end
end PosteriorSeparationChecks

#print axioms FEP.PosteriorSeparation.preserves_iff
#print axioms FEP.PosteriorSeparation.distinct_of_opposite
#print axioms FEP.PosteriorSeparation.separating_ticket
#print axioms FEP.PosteriorSeparation.recovery_iff
#print axioms FEP.PosteriorSeparation.preserved_iff_recovery
#print axioms FEP.PosteriorSeparation.preserved_iff_information
#print axioms FEP.PosteriorSeparation.merge_preserves_iff
#print axioms FEP.PosteriorSeparation.separates_iff_merges
#print axioms FEP.PosteriorSeparation.separates_iff
#print axioms FEP.PosteriorSeparation.routed_overlap_le
#print axioms FEP.PosteriorSeparation.overlap_le
