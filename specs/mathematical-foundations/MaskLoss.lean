import RobustThreshold

/-!
# What can be lost when a sampling flag is erased?

The exact power gap splits into unused size and errors on strict likelihood
comparisons. Merging a single pair on opposite sides of the threshold forces
a positive loss even when tests can randomize.
-/
namespace FEP.MaskLoss
open FEP.FeedbackTesting FEP.VariationalDuality Finset

noncomputable section
variable {D Z : Type*} [Fintype D] (p q : FiniteLaw D) (u v : D → ℝ) (c : ℝ)

def penalty (x : D) : ℝ := (p x - c * q x) * (u x - v x)

theorem gap :
    expectation p u - expectation p v =
      c * (expectation q u - expectation q v) + ∑ x, penalty p q u v c x := by
  simp only [expectation, mul_sub, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intros
  unfold penalty
  ring

theorem nonneg (ht : Threshold p q u c) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) (x : D) :
    0 ≤ penalty p q u v c x := by
  unfold penalty
  rcases lt_trichotomy (c*q x) (p x) with h|h|h
  · rw [(ht x).1 h]
    exact mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (hv x).2)
  · rw [h, sub_self, zero_mul]
  · rw [(ht x).2 h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) (sub_nonpos.mpr (hv x).1)

/-- Exact equality allows arbitrary choices on ties, subject to the size constraint.
At threshold zero, unspent size costs nothing. -/
theorem lossless (ht : Threshold p q u c) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (hc : 0 ≤ c) (hs : expectation q v ≤ expectation q u) :
    expectation p v = expectation p u ↔
      (c = 0 ∨ expectation q v = expectation q u) ∧ Threshold p q v c := by
  have hg := gap p q u v c
  have hn := nonneg p q u v c ht hv
  constructor
  · intro e
    have ha := mul_nonneg hc (sub_nonneg.mpr hs)
    have hb := sum_nonneg (s := univ) (fun x _ => hn x)
    have h0 : c * (expectation q u - expectation q v) = 0 := by linarith
    have h1 : ∑ x, penalty p q u v c x = 0 := by linarith
    constructor
    · exact (mul_eq_zero.mp h0).imp_right (fun he => (sub_eq_zero.mp he).symm)
    · intro x
      have hx := (sum_eq_zero_iff_of_nonneg (fun y _ => hn y)).mp h1 x (mem_univ x)
      unfold penalty at hx
      constructor
      · intro h
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left
          (sub_ne_zero.mpr h.ne'))).symm.trans ((ht x).1 h)
      · intro h
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left
          (sub_ne_zero.mpr h.ne))).symm.trans ((ht x).2 h)
  · rintro ⟨he, hv'⟩
    have hz : ∑ x, penalty p q u v c x = 0 := by
      apply sum_eq_zero
      intro x _
      unfold penalty
      rcases lt_trichotomy (c*q x) (p x) with h|h|h
      · rw [(ht x).1 h, (hv' x).1 h, sub_self, mul_zero]
      · rw [h, sub_self, zero_mul]
      · rw [(ht x).2 h, (hv' x).2 h, sub_self, mul_zero]
    rw [hz] at hg
    rcases he with h|h <;> rw [h] at hg <;> linarith

/-- One conflicting fiber forces a quantitative gap for every randomized
decision based on the coarsened record. No domination assumption is needed. -/
theorem crossing (ht : Threshold p q u c) (hc : 0 ≤ c)
    (f : D → Z) (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (hs : expectation q (w ∘ f) ≤ expectation q u)
    (x y : D) (he : f x = f y) (hx : c*q x < p x) (hy : p y < c*q y) :
    min (p x-c*q x) (c*q y-p y) ≤ expectation p u - expectation p (w ∘ f) := by
  classical
  have hne : x ≠ y := by rintro rfl; exact hx.not_ge hy.le
  rw [gap]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hc (sub_nonneg.mpr hs)))
  have hn := nonneg p q u (w ∘ f) c ht (fun z => hw (f z))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ({x,y} : Finset D))
    (fun i _ _ => hn i))
  rw [sum_pair hne]
  simp only [penalty, Function.comp_apply, he, (ht x).1 hx, (ht y).2 hy]
  have a := mul_le_mul_of_nonneg_right (min_le_left (p x-c*q x) (c*q y-p y))
    (sub_nonneg.mpr (hw (f y)).2)
  have b := mul_le_mul_of_nonneg_right (min_le_right (p x-c*q x) (c*q y-p y)) (hw (f y)).1
  linarith

/-- Report word zero,zero,zero,one. All three refresh flags versus only
the last refresh, at the marked experiment's size 1/10 cutoff. -/
theorem retry_pair :
    let c : ℝ := 8/5
    let px : ℝ := (1/5)^3*(1/20)/8
    let qx : ℝ := (1/8)^4/8
    let py : ℝ := (1/5)*(1/20)/8
    let qy : ℝ := (1/8)^2/8
    c*qx < px ∧ py < c*qy ∧ min (px-c*qx) (c*qy-py) = 3/2560000 := by
  norm_num

end
end FEP.MaskLoss
