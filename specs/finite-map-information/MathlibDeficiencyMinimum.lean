import MathlibDeficiencyCertificate
import Mathlib.Topology.Order.Compact

/-!
# Attainment of the directed channel deficiency

A finite stochastic postprocessor is a matrix with entries in the unit
interval and row sums one. This is a closed subset of a compact box. The
worst-row total variation is a finite maximum of continuous functions of
the entries, so it takes a minimum even when a certificate has a strict gap.
-/

namespace FEP.DeficiencyCertificate

open scoped BigOperators

noncomputable section

variable {n m k : ℕ}

private def stochasticMatrices (m k : ℕ) : Set (Fin m → Fin k → ℝ) :=
  Set.Icc (fun _ _ => 0) (fun _ _ => 1) ∩ ⋂ x : Fin m, {p | ∑ y, p x y = 1}

/-- Coordinate bounds follow from nonnegativity and the row sum. -/
private theorem mass_mem_stochasticMatrices (post : FiniteKernel (Fin m) (Fin k)) :
    post.mass ∈ stochasticMatrices m k := by
  refine ⟨⟨post.nonneg, fun x y => ?_⟩, Set.mem_iInter.mpr post.sum_one⟩
  exact (Finset.single_le_sum (fun j _ => post.nonneg x j) (Finset.mem_univ y)).trans_eq (post.sum_one x)

private theorem isCompact_stochasticMatrices (m k : ℕ) : IsCompact (stochasticMatrices m k) := by
  apply isCompact_Icc.inter_right
  apply isClosed_iInter
  intro x
  exact isClosed_eq (by fun_prop) continuous_const

private def matrixError [NeZero n] (source : TicketRows n m) (target : TicketRows n k)
    (p : Fin m → Fin k → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    (1 / 2 : ℝ) * ∑ y, |(∑ x, source.kernel i x * p x y) - target.kernel i y|

private theorem matrixError_continuous [NeZero n] (source : TicketRows n m) (target : TicketRows n k) :
    Continuous (matrixError source target) := by
  unfold matrixError
  fun_prop

/-- The directed deficiency is attained over all real stochastic
postprocessors. The input and target-report rosters are nonempty. -/
theorem exists_optimal_postprocessor [NeZero n] [NeZero k]
    (source : TicketRows n m) (target : TicketRows n k) :
    ∃ post : FiniteKernel (Fin m) (Fin k),
      IsLeast (errorSet source target) (worstRowError source target post) := by
  let constant : FiniteKernel (Fin m) (Fin k) := FiniteKernel.deterministic (fun _ => 0)
  obtain ⟨p, hp, least⟩ := (isCompact_stochasticMatrices m k).exists_isMinOn
    ⟨constant.mass, mass_mem_stochasticMatrices constant⟩
    (matrixError_continuous source target).continuousOn
  let post : FiniteKernel (Fin m) (Fin k) :=
    ⟨p, hp.1.1, fun x => Set.mem_iInter.mp hp.2 x⟩
  refine ⟨post, ⟨post, rfl⟩, ?_⟩
  rintro _ ⟨other, rfl⟩
  exact isMinOn_iff.mp least other.mass (mass_mem_stochasticMatrices other)

/-- An interval certificate contains the error of an actual optimal
postprocessor. The matrix carrying the upper certificate can have larger error. -/
theorem interval_contains_attained_minimum [NeZero n] [NeZero k]
    (source : TicketRows n m) (target : TicketRows n k) (post : TicketRows m k)
    (reward : Fin n → Fin k → ℕ) (lower upper : ℚ)
    (h : checkInterval source target post reward lower upper = true) :
    ∃ optimizer : FiniteKernel (Fin m) (Fin k),
      IsLeast (errorSet source target) (worstRowError source target optimizer) ∧
      worstRowError source target optimizer ∈ Set.Icc (lower : ℝ) (upper : ℝ) := by
  obtain ⟨optimizer, least⟩ := exists_optimal_postprocessor source target
  refine ⟨optimizer, least, ?_⟩
  rw [← least.csInf_eq]
  exact interval_of_certificate source target post reward lower upper h

#print axioms exists_optimal_postprocessor
#print axioms interval_contains_attained_minimum

end

end FEP.DeficiencyCertificate
