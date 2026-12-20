import JointRiskMargins

/-!
# Calibrating a fixed collection of binary tests

Use at one output, with p the conditional law of the fine report, b the
state posteriors there and d the conditional binary loss differences.
All weights and tests can be chosen before the reporting channel is known.
-/

namespace FEP.AuditBudget
open JointRiskMargins
noncomputable section

variable {I T X : Type*} [Fintype I] [Fintype T] [Fintype X]

def distance (u v : X → ℝ) : ℝ := (∑ x, |u x - v x|) / 2

def margin (a b : ℝ) : ℝ := min (max 0 a) (max 0 (-b))

def pairs (p : FiniteLaw I) (h : I → I → ℝ) : ℝ := ∑ i, ∑ j, p i * p j * h i j

theorem pairs_mono (p : FiniteLaw I) (f g : I → I → ℝ)
    (h : ∀ i j, f i j ≤ g i j) : pairs p f ≤ pairs p g :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (p.nonneg i) (p.nonneg j))

theorem pairs_swap (p : FiniteLaw I) (f : I → I → ℝ) :
    pairs p (fun i j => f j i) = pairs p f := by
  unfold pairs
  rw [Finset.sum_comm]
  simp_rw [mul_comm (p _) (p _)]

theorem pairs_left (p : FiniteLaw I) (f : I → ℝ) :
    pairs p (fun i _ => f i) = ∑ i, p i * f i := by
  simp only [pairs, ← Finset.sum_mul, ← Finset.mul_sum, p.sum_one, mul_one]

theorem margin_bound (p : FiniteLaw I) (d : I → ℝ) :
    pairs p (fun i j => margin (d i) (d j)) ≤ opposed (fun i => p i * d i) := by
  unfold opposed
  refine le_min ?_ ?_
  · refine (pairs_mono p _ (fun i _ => max 0 (d i)) (fun _ _ => min_le_left _ _)).trans ?_
    rw [pairs_left]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_max_of_nonneg _ _ (p.nonneg i), mul_zero]
  · refine (pairs_mono p _ (fun _ j => max 0 (- d j)) (fun _ _ => min_le_right _ _)).trans ?_
    rw [← pairs_swap, pairs_left]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_max_of_nonneg _ _ (p.nonneg i), mul_zero, mul_neg]

/-- Integrating against an independent copy bounds the mean absolute deviation. -/
theorem dispersion (p : FiniteLaw I) (b : I → X → ℝ) :
    (∑ i, p i * distance (b i) (fun x => ∑ j, p j * b j x)) ≤
      pairs p (fun i j => distance (b i) (b j)) := by
  apply Finset.sum_le_sum
  intro i _
  simp only [distance, mul_assoc, ← Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ (p.nonneg i)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j x => p j * |b i x - b j x|)]
  apply Finset.sum_le_sum
  intro x _
  have h : b i x - ∑ j, p j * b j x = ∑ j, p j * (b i x - b j x) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (p.nonneg j)]

theorem calibrated (p : FiniteLaw I) (b : I → X → ℝ) (d : T → I → ℝ) (w : T → ℝ)
    (hw : ∀ t, 0 ≤ w t)
    (cover : ∀ i j, distance (b i) (b j) ≤ ∑ t, w t *
      (margin (d t i) (d t j) + margin (d t j) (d t i))) :
    (∑ i, p i * distance (b i) (fun x => ∑ j, p j * b j x)) ≤
      2 * ∑ t, w t * opposed (fun i => p i * d t i) := by
  refine (dispersion p b).trans ((pairs_mono p _ _ cover).trans ?_)
  let F := fun t i j => margin (d t i) (d t j)
  have move (g : T → I → I → ℝ) :
      pairs p (fun i j => ∑ t, w t * g t i j) =
        ∑ t, w t * pairs p (g t) := by
    simp only [pairs, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := I))
      (f := fun t i => ∑ j, w t * (p i * p j * g t i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intros
    ring
  rw [move (fun t i j => F t i j + F t j i), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have h : pairs p (fun i j => F t i j + F t j i) =
      pairs p (F t) + pairs p (fun i j => F t j i) := by
    simp only [pairs, mul_add, Finset.sum_add_distrib]
  rw [h, pairs_swap p (F t), ← two_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (margin_bound p (d t)) (hw t)) (by norm_num)

end
end FEP.AuditBudget
