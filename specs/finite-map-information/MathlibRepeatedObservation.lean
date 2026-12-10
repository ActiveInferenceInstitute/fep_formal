import MathlibClassConditional

/-!
# Repeating a measurement at the same hidden truth

The product kernel draws two observations independently conditional on one
truth. Projection recovers either experiment. Copying a realized reading
preserves the information available from that reading.
-/

namespace FEP.RepeatedObservation

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

noncomputable section

variable {Θ X Y A : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace A]

/-- Forgetting the other reading is a deterministic postprocessor of a
conditional product experiment. -/
theorem forget_pair (P : Kernel Θ X) (Q : Kernel Θ Y) [IsMarkovKernel P] [IsMarkovKernel Q] :
    Kernel.deterministic Prod.fst measurable_fst ∘ₖ (P ×ₖ Q) = P ∧
      Kernel.deterministic Prod.snd measurable_snd ∘ₖ (P ×ₖ Q) = Q := by
  simp only [Kernel.deterministic_comp_eq_map, ← Kernel.fst_eq, ← Kernel.snd_eq,
    Kernel.fst_prod, Kernel.snd_prod, and_self]

/-- A rule can ignore either reading, for any prior and extended nonnegative loss. -/
theorem bayesRisk_pair_le (P : Kernel Θ X) (Q : Kernel Θ Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (loss : Θ → A → ℝ≥0∞) (π : Measure Θ) :
    bayesRisk loss (P ×ₖ Q) π ≤ bayesRisk loss P π ∧
      bayesRisk loss (P ×ₖ Q) π ≤ bayesRisk loss Q π := by
  constructor
  · calc _ ≤ _ := bayesRisk_le_bayesRisk_comp loss (P ×ₖ Q) π (Kernel.deterministic Prod.fst measurable_fst)
         _ = _ := by rw [(forget_pair P Q).1]
  · calc _ ≤ _ := bayesRisk_le_bayesRisk_comp loss (P ×ₖ Q) π (Kernel.deterministic Prod.snd measurable_snd)
         _ = _ := by rw [(forget_pair P Q).2]

/-- Sending a second copy of the same realized reading cannot improve a decision. -/
theorem bayesRisk_copy_eq (P : Kernel Θ X) (loss : Θ → A → ℝ≥0∞) (π : Measure Θ) :
    bayesRisk loss (Kernel.copy X ∘ₖ P) π = bayesRisk loss P π := by
  apply le_antisymm _ (bayesRisk_le_bayesRisk_comp _ _ _ _)
  calc _ ≤ _ := bayesRisk_le_bayesRisk_comp loss (Kernel.copy X ∘ₖ P) π
          (Kernel.deterministic Prod.fst measurable_fst)
       _ = _ := by
           rw [← Kernel.comp_assoc, Kernel.copy, Kernel.deterministic_comp_deterministic]
           change bayesRisk loss (Kernel.id ∘ₖ P) π = _
           rw [Kernel.id_comp]

/-- If the experiment is deterministic, independent repeats give precisely copies. -/
theorem bayesRisk_repeat_deterministic (f : Θ → X) (hf : Measurable f)
    (loss : Θ → A → ℝ≥0∞) (π : Measure Θ) :
    bayesRisk loss (Kernel.deterministic f hf ×ₖ Kernel.deterministic f hf) π =
      bayesRisk loss (Kernel.deterministic f hf) π := by
  rw [← bayesRisk_copy_eq (Kernel.deterministic f hf) loss π, Kernel.copy,
    Kernel.deterministic_comp_deterministic, Kernel.deterministic_prod_deterministic]
  rfl

section Finite

variable [Fintype Θ] [Fintype X] [Fintype A]
  [MeasurableSingletonClass Θ] [MeasurableSingletonClass X] [MeasurableSingletonClass A]

/-- Unnormalized loss of a report at a reading, weighted by the joint atom masses. -/
def atomCost (P : Kernel Θ X) (π : Measure Θ) (loss : Θ → A → ℝ≥0∞) (x : X) (a : A) :=
  ∑ t, loss t a * P t {x} * π {t}

private theorem avgRisk_atoms (P : Kernel Θ X) [IsMarkovKernel P] (π : Measure Θ)
    (loss : Θ → A → ℝ≥0∞) (κ : Kernel X A) [IsMarkovKernel κ] :
    avgRisk loss P κ π = ∑ x, ∫⁻ a, atomCost P π loss x a ∂(κ x) := by
  classical
  rw [avgRisk, lintegral_fintype]
  simp_rw [Kernel.lintegral_comp _ _ _ (measurable_of_countable _), lintegral_fintype,
    atomCost, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro t _
  ac_rfl

/-- A rowwise minimizer gives the native Bayes risk for arbitrary finite Markov
experiments. The formula sums joint losses directly and so includes null rows. -/
theorem bayesRisk_of_rowwise (P : Kernel Θ X) [IsMarkovKernel P] (π : Measure Θ)
    (loss : Θ → A → ℝ≥0∞) (rule : X → A)
    (hmin : ∀ x a, atomCost P π loss x (rule x) ≤ atomCost P π loss x a) :
    bayesRisk loss P π = ∑ x, atomCost P π loss x (rule x) := by
  classical
  apply le_antisymm
  · refine (bayesRisk_le_avgRisk loss P (Kernel.deterministic rule (measurable_of_countable _)) π).trans_eq ?_
    rw [avgRisk_atoms]
    simp only [Kernel.lintegral_deterministic]
  · unfold bayesRisk
    refine le_iInf₂ fun κ hκ => ?_
    let : IsMarkovKernel κ := hκ
    rw [avgRisk_atoms]
    apply Finset.sum_le_sum
    intro x _
    calc _ = ∫⁻ _ : A, atomCost P π loss x (rule x) ∂(κ x) := by simp
         _ ≤ _ := lintegral_mono (hmin x)

end Finite
namespace HalfErasure

open FEP FEP.EmpiricalRisk FEP.EmpiricalDecision FEP.NativeBlanket

/-- Truths 0 and 1 have equal prior mass, and truth 2 is impossible. Report 2
means erasure. At either possible truth, reveal and erasure each occur once. -/
def table : Joint 3 3 where
  counts x t := if t.val < 2 ∧ (x.val = t.val ∨ x.val = 2) then 1 else 0
  positive := by decide

private theorem mass_four : mass table.counts = 4 := by decide

private theorem column_prior (t : Fin 3) :
    truthMarginal table t = if t.val = 2 then 0 else 1 / 2 := by
  change (∑ x : Fin 3, jointLaw table (x, t)) = _
  simp only [jointLaw_apply, atomWeight, mass_four]
  fin_cases t <;> norm_num [Fin.sum_univ_succ, table]

/-- The native experiment accepts any completion of its null truth column. -/
abbrev sensor (fallback : Fin 3 → FiniteLaw (Fin 3)) :=
  embeddedKernel (classConditional table fallback)

/-- The empirical prior has masses one half, one half and zero. -/
abbrev prior := embeddedLaw (truthMarginal table)

/-- Unit loss for guessing the wrong binary truth. -/
def loss (t : Fin 3) (a : Bool) : ℝ≥0∞ := FourByThree.loss t a

private theorem possible_atom (fallback : Fin 3 → FiniteLaw (Fin 3)) (t x : Fin 3) (ht : t.val < 2) :
    sensor fallback t {x} = if x.val = t.val ∨ x.val = 2 then 1 / 2 else 0 := by
  have hp : truthMarginal table t = 1 / 2 := by simp [column_prior, show t.val ≠ 2 by omega]
  rw [sensor, embeddedKernel_apply_singleton, classConditional_of_pos _ _ t (by rw [hp]; norm_num), hp,
    jointLaw_apply]
  simp only [atomWeight, mass_four]
  by_cases hx : x.val = t.val ∨ x.val = 2 <;>
    simp only [table, ht, hx, and_self, and_false, ite_true, ite_false] <;>
    norm_num [ENNReal.ofReal_div_of_pos]

private theorem binary_cost {Z : Type*} [MeasurableSpace Z] (P : Kernel (Fin 3) Z) (z : Z) (a : Bool) :
    atomCost P prior loss z a = P (if a then 0 else 1) {z} * (1 / 2) := by
  cases a <;> norm_num [atomCost, Fin.sum_univ_succ, loss, FourByThree.loss, prior,
    embeddedLaw_apply_singleton, column_prior, ENNReal.ofReal_div_of_pos]

/-- With two equally likely truths and one potentially ambiguous reading,
a correct classifier recognizes every other reading. At the shared reading
it sacrifices the smaller of the two class masses. This includes dependent
erasure masks and different erasure probabilities at the two truths. -/
theorem risk_of_single_ambiguous_reading {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (P : Kernel (Fin 3) Z) [IsMarkovKernel P] (erased : Z)
    (h : ∀ z, z ≠ erased → P 0 {z} = 0 ∨ P 1 {z} = 0) :
    bayesRisk loss P prior = min (P 0 {erased}) (P 1 {erased}) * (1 / 2) := by
  classical
  let choose (z : Z) := decide (P 0 {z} ≤ P 1 {z})
  have best (z : Z) :
      atomCost P prior loss z (choose z) = min (P 0 {z}) (P 1 {z}) * (1 / 2) := by
    rw [binary_cost]
    by_cases hz : P 0 {z} ≤ P 1 {z}
    · simp [choose, hz]
    · simp [choose, hz, min_eq_right (le_of_not_ge hz)]
  rw [bayesRisk_of_rowwise _ _ _ choose]
  · simp_rw [best]
    apply Finset.sum_eq_single erased
    · intro z _ hz
      rcases h z hz with hzero | hzero <;> simp [hzero]
    · simp
  · intro z a
    rw [best, binary_cost]
    cases a
    · exact mul_le_mul_left (min_le_right _ _) _
    · exact mul_le_mul_left (min_le_left _ _) _

/-- Native Bayes risk of guessing the fair bit after one half-erasing reading. -/
theorem one_risk (fallback : Fin 3 → FiniteLaw (Fin 3)) :
    bayesRisk loss (sensor fallback) prior = 1 / 4 := by
  rw [sensor, prior, classConditional_bayesRisk _ _ _ (fun _ => measurable_of_countable _)]
  change bayesRisk (nativeLoss FourByThree.loss) observation (EmpiricalDecision.prior table) = _
  rw [bayesRisk_eq_countRisk table FourByThree.loss false [true] (fun a => by cases a <;> decide)]
  have misses : FiniteMAP.observedLoss (costs table FourByThree.loss) false [true] (List.finRange 3) = 1 := by decide
  rw [misses, mass_four]
  norm_num [ENNReal.ofReal_div_of_pos]

private theorem pair_atom (P : Kernel (Fin 3) (Fin 3)) [IsMarkovKernel P] (t x y : Fin 3) :
    (P ×ₖ P) t {(x, y)} = P t {x} * P t {y} := by
  rw [show ({(x, y)} : Set (Fin 3 × Fin 3)) = {x} ×ˢ {y} by ext; simp,
    Kernel.prod_apply_prod]

private theorem pair_cost (fallback : Fin 3 → FiniteLaw (Fin 3)) (p : Fin 3 × Fin 3) (a : Bool) :
    atomCost (sensor fallback ×ₖ sensor fallback) prior loss p a =
      (if p.1.val = (if a then 0 else 1) ∨ p.1.val = 2 then 1 / 2 else 0) *
      (if p.2.val = (if a then 0 else 1) ∨ p.2.val = 2 then 1 / 2 else 0) * (1 / 2) := by
  rcases p with ⟨x, y⟩
  rw [binary_cost, pair_atom]
  cases a <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · rw [possible_atom _ 1 x (by decide), possible_atom _ 1 y (by decide)]
    rfl
  · rw [possible_atom _ 0 x (by decide), possible_atom _ 0 y (by decide)]
    rfl

private def report (p : Fin 3 × Fin 3) : Bool := decide (p.1.val = 1 ∨ p.2.val = 1)

/-- After two independent readings an optimal rule can err only if both
erase. On that event either decision has conditional error one half.
The calculation permits an arbitrary null column. -/
theorem two_risk (fallback : Fin 3 → FiniteLaw (Fin 3)) :
    bayesRisk loss (sensor fallback ×ₖ sensor fallback) prior = 1 / 8 := by
  rw [bayesRisk_of_rowwise _ _ _ report]
  · norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, report, pair_cost]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  · rintro ⟨x, y⟩ a
    fin_cases x <;> fin_cases y <;> cases a <;>
      norm_num [report, pair_cost]

end HalfErasure

#print axioms forget_pair
#print axioms bayesRisk_pair_le
#print axioms bayesRisk_copy_eq
#print axioms bayesRisk_repeat_deterministic
#print axioms bayesRisk_of_rowwise
#print axioms HalfErasure.risk_of_single_ambiguous_reading
#print axioms HalfErasure.one_risk
#print axioms HalfErasure.two_risk

end

end FEP.RepeatedObservation
