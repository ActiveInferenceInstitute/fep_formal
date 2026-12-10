import ChannelComparison
import FepSketches.decision_risk
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# From finite ticket postprocessors to native Bayes-risk comparisons

Use each input and output slot exactly once. Dividing a channel row by its
positive ticket denominator then gives a real finite Markov kernel, including
for rows containing zero entries. Composing tickets and embedding the result
agrees with composing the native kernels in observation order.
-/

namespace FEP.TicketExperiment

open FEP.FiniteMAP FEP.NativeBlanket MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

noncomputable section

/-- Ticket channels on complete, duplicate-free input and output rosters. -/
abbrev Channel (n m : ℕ) := FiniteChannel (List.finRange n) (List.finRange m)

variable {n m k : ℕ}

private theorem total_eq_sum_map {α : Type} (f : α → ℕ) (xs : List α) :
    total f xs = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

private theorem cast_total (f : Fin m → ℕ) :
    (total f (List.finRange m) : ℝ) = ∑ y, (f y : ℝ) := by
  rw [← Nat.cast_sum, Fin.sum_univ_def, total_eq_sum_map]

private theorem denominator_ne_zero (c : Channel n m) : (c.denominator : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt c.denominator_pos)

/-- The probability of an output is its ticket count divided by the row total. -/
def finiteKernel (c : Channel n m) : FiniteKernel (Fin n) (Fin m) where
  mass x y := (c.multiplicity x y : ℝ) / c.denominator
  nonneg x y := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  sum_one x := by
    rw [← Finset.sum_div, ← cast_total, c.row_sum x (List.mem_finRange x)]
    exact div_self (denominator_ne_zero c)

theorem finiteKernel_apply (c : Channel n m) (x : Fin n) (y : Fin m) :
    finiteKernel c x y = (c.multiplicity x y : ℝ) / c.denominator := rfl

/-- Equivalent ticket representations yield the same normalized kernel,
including when the channel denominators differ. -/
theorem equivalent_finiteKernel {a b : Channel n m}
    (equiv : FiniteChannel.ProbabilityEquivalent a b) : finiteKernel a = finiteKernel b := by
  apply FiniteKernel.ext_mass
  funext x y
  change (a.multiplicity x y : ℝ) / a.denominator = (b.multiplicity x y : ℝ) / b.denominator
  apply (div_eq_div_iff (denominator_ne_zero a) (denominator_ne_zero b)).2
  exact_mod_cast equiv x (List.mem_finRange x) y (List.mem_finRange y)

/-- Normalize a composed ticket table or normalize the factors before
composing. The product denominator gives the same output probabilities. -/
theorem finiteKernel_compose (first : Channel n m) (post : Channel m k) :
    finiteKernel (FiniteChannel.compose first post) = FiniteKernel.comp (finiteKernel post) (finiteKernel first) := by
  apply FiniteKernel.ext_mass
  funext x z
  change (total (fun y => first.multiplicity x y * post.multiplicity y z) (List.finRange m) : ℝ) /
      ((first.denominator * post.denominator : ℕ) : ℝ) =
    ∑ y, ((first.multiplicity x y : ℝ) / first.denominator) * ((post.multiplicity y z : ℝ) / post.denominator)
  simp only [cast_total, Nat.cast_mul, Finset.sum_div, div_mul_div_comm]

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

#print axioms finiteKernel_apply
#print axioms equivalent_finiteKernel
#print axioms finiteKernel_compose
#print axioms nativeKernel_compose
#print axioms equivalent_nativeKernel
#print axioms bayesRisk_le_of_postprocessing

end

end FEP.TicketExperiment
