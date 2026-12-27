import Regeneration
import FepSketches.finite_markov_dynamics

/-!
# Selecting a finite likelihood threshold and transporting its guarantees

The score may be computed on a smaller alphabet. It must reproduce the raw
likelihood ratio, including the multiplication identity at common zeros.
All perturbations are in the laws of the observed record.
-/
namespace FEP.RobustThreshold
open FEP.FeedbackTesting FEP.FeedbackDependence FEP.FiniteMarkovDynamics
  FEP.VariationalDuality FEP.AdaptiveValue.Dynamic Finset

noncomputable section
variable {D Z : Type*} [Fintype D]


def strict (s : D → ℝ) (c : ℝ) (x : D) : ℝ := if c < s x then 1 else 0

def weak (s : D → ℝ) (c : ℝ) (x : D) : ℝ := if c ≤ s x then 1 else 0

def rule (s : D → ℝ) (c u : ℝ) (x : D) : ℝ :=
  (1-u) * strict s c x + u * weak s c x

/-- The largest observed score whose inclusive upper tail covers the budget. -/
theorem bracket (q : FiniteLaw D) (s : D → ℝ) (α : ℝ) (ha : 0 ≤ α ∧ α ≤ 1) :
    ∃ x, expectation q (strict s (s x)) ≤ α ∧ α ≤ expectation q (weak s (s x)) := by
  classical
  have ne : (univ : Finset D).Nonempty := by
    by_contra hn
    have hz := q.sum_one
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hz
    exact zero_ne_one hz
  obtain ⟨l, _, hl⟩ := exists_min_image univ s ne
  have hw : weak s (s l) = fun _ => 1 := by
    funext x; simp [weak, hl x (mem_univ x)]
  let C := univ.filter (fun x => α ≤ expectation q (weak s (s x)))
  have nh : C.Nonempty := ⟨l, mem_filter.mpr ⟨mem_univ _, by rw [hw, mean_const]; exact ha.2⟩⟩
  obtain ⟨x, hx, top⟩ := exists_max_image C s nh
  refine ⟨x, ?_⟩
  refine ⟨?_, (mem_filter.mp hx).2⟩
  let above := univ.filter (fun y => s x < s y)
  by_cases H : above.Nonempty
  · obtain ⟨y, hy, miny⟩ := exists_min_image above s H
    have gt := (mem_filter.mp hy).2
    have eq : strict s (s x) = weak s (s y) := by
      funext z
      have e : s x < s z ↔ s y ≤ s z :=
        ⟨fun hz => miny z (mem_filter.mpr ⟨mem_univ _, hz⟩), lt_of_lt_of_le gt⟩
      simp [strict, weak, e]
    rw [eq]
    exact le_of_not_gt (fun lt => gt.not_ge (top y (mem_filter.mpr ⟨mem_univ _, lt.le⟩)))
  · have e : strict s (s x) = fun _ => 0 := by
      funext z
      have hz : ¬ s x < s z := fun g => H ⟨z, mem_filter.mpr ⟨mem_univ _, g⟩⟩
      simp [strict, hz]
    rw [e, mean_const]; exact ha.1

theorem coin (a b α : ℝ) (lo : a ≤ α) (hi : α ≤ b) :
    ∃ u : ℝ, (0 ≤ u ∧ u ≤ 1) ∧ (1-u)*a + u*b = α := by
  rcases (lo.trans hi).eq_or_lt with e|e
  · exact ⟨0, by norm_num, by linarith⟩
  have hp := sub_pos.mpr e
  refine ⟨(α-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr lo) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right hi _)⟩, ?_⟩
  field_simp
  ring

theorem calibrate (q : FiniteLaw D) (s : D → ℝ) (α : ℝ) (ha : 0 ≤ α ∧ α ≤ 1) :
    ∃ (x : D) (u : ℝ), (0 ≤ u ∧ u ≤ 1) ∧ expectation q (rule s (s x) u) = α := by
  obtain ⟨x, h⟩ := bracket q s α ha
  · obtain ⟨u, hu, he⟩ := coin _ _ _ h.1 h.2
    refine ⟨x, u, hu, ?_⟩
    rw [← he]
    simp only [expectation, rule, mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring

omit [Fintype D] in
theorem rule_unit (s : D → ℝ) (c u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (x : D) :
    0 ≤ rule s c u x ∧ rule s c u x ≤ 1 := by
  unfold rule strict weak
  split_ifs <;> constructor <;> linarith

theorem threshold (p q : FiniteLaw D) (s : D → ℝ) (c u : ℝ)
    (h : ∀ x, p x = s x * q x) : Threshold p q (rule s c u) c := by
  intro x
  rw [h]
  constructor
  · intro hx
    have gt := lt_of_mul_lt_mul_right hx (q.nonneg x)
    simp [rule, strict, weak, gt, gt.le]
  · intro hx
    have lt := lt_of_mul_lt_mul_right hx (q.nonneg x)
    simp [rule, strict, weak, lt.not_ge, lt.not_gt]

/-- The competitors see every raw atom. A sufficient statistic attains
the entire optimal power curve, including randomization on tied atoms. -/
theorem compression (p q : FiniteLaw D) (stat : D → Z) (score : Z → ℝ)
    (hn : ∀ z, 0 ≤ score z) (h : ∀ x, p x = score (stat x) * q x)
    (α : ℝ) (ha : 0 ≤ α ∧ α ≤ 1) :
    ∃ c u : ℝ, (0 ≤ u ∧ u ≤ 1) ∧ expectation q (rule (score ∘ stat) c u) = α ∧
      ∀ β, Single p q α β ↔ β ≤ expectation p (rule (score ∘ stat) c u) := by
  obtain ⟨x, u, hu, he⟩ := calibrate q (score ∘ stat) α ha
  exact ⟨score (stat x), u, hu, he, threshold_certificate p q _ _ α (hn _)
    (rule_unit _ _ _ hu) (threshold p q _ _ _ h) he⟩

theorem drift (p q : FiniteLaw D) (v : D → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    expectation p v - expectation q v ≤ totalVariation p q := by
  have localBound (x : D) : 2 * (p x * v x - q x * v x) ≤
      |p x - q x| + p x - q x := by
    rcases le_total (p x) (q x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (hv x).1]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hv x).2)]
  have H := sum_le_sum (s := univ) (fun x _ => localBound x)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, p.sum_one, q.sum_one] at H
  unfold expectation totalVariation
  linarith

/-- Conservative transport of the *same* randomized decision. -/
theorem transport (p q p' q' : FiniteLaw D) (α β e d : ℝ)
    (hp : totalVariation p p' ≤ e) (hq : totalVariation q' q ≤ d)
    (h : Single p q α β) : Single p' q' (α+d) (β-e) := by
  obtain ⟨v, hv, ha, hb⟩ := h
  exact ⟨v, hv, by linarith [drift q' q v hv], by linarith [drift p p' v hv]⟩

/-- A most distinguishing test can be chosen without randomization. -/
theorem advantage (p q : FiniteLaw D) :
    ∃ v : D → ℝ, (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
      expectation p v - expectation q v = totalVariation p q := by
  let v (x : D) : ℝ := if q x ≤ p x then 1 else 0
  refine ⟨v, by intro x; unfold v; split <;> norm_num, ?_⟩
  have e (x : D) : 2 * (p x * v x - q x * v x) = |p x - q x| + p x - q x := by
    unfold v
    split
    · rename_i h; rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rename_i h; rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]; ring
  have H := sum_congr (s₁ := univ) rfl fun x _ => e x
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, p.sum_one, q.sum_one] at H
  unfold expectation totalVariation
  linarith

theorem indistinguishable (p q : FiniteLaw D) :
    (∀ v : D → ℝ, (∀ x, 0 ≤ v x ∧ v x ≤ 1) → expectation p v ≤ expectation q v) ↔ p = q := by
  constructor
  · intro h
    obtain ⟨v, hv, e⟩ := advantage p q
    have hz : (∑ x, |p x - q x|) = 0 := by
      unfold totalVariation at e
      linarith [h v hv, show 0 ≤ ∑ x, |p x - q x| by positivity]
    apply FiniteLaw.ext_mass
    funext x
    exact sub_eq_zero.mp (abs_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hz x (mem_univ _)))
  · rintro rfl _ _
    exact le_rfl

open FEP.FeedbackPaths

/-- A single episode error accumulates over the number of independent
draws. Each conditional test on the remaining observations stays bounded. -/
theorem sample_drift (p q : FiniteLaw D) (k : ℕ) (v : Tape D k → ℝ)
    (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    expectation (sample p k) v - expectation (sample q k) v ≤ k * totalVariation p q := by
  induction k with
  | zero => simp [sample]
  | succ k ih =>
    let a (x : D) := expectation (sample p k) (fun t => v (x,t))
    let b (x : D) := expectation (sample q k) (fun t => v (x,t))
    have hb (x : D) : 0 ≤ b x ∧ b x ≤ 1 := by
      constructor
      · rw [← mean_const (sample q k) 0]
        exact mean_mono _ (fun t => (hv (x,t)).1)
      · rw [← mean_const (sample q k) 1]
        exact mean_mono _ (fun t => (hv (x,t)).2)
    have hlocal (x : D) : a x - b x ≤ k * totalVariation p q :=
      ih (fun t => v (x,t)) (fun t => hv (x,t))
    have hl := mean_mono p hlocal
    rw [mean_const] at hl
    have hd := drift p q b hb
    rw [Regeneration.sample_cons, Regeneration.sample_cons, Nat.cast_succ]
    change expectation p a - expectation q b ≤ _
    have e : expectation p (fun x => a x - b x) = expectation p a - expectation p b := by
      simp only [expectation, mul_sub, sum_sub_distrib]
    linarith

theorem approximate (p q p' q' : FiniteLaw D) (k : ℕ) (α β : ℝ)
    (h : Possible p q k α β) :
    Possible p' q' k (α+k*totalVariation q' q) (β-k*totalVariation p p') := by
  obtain ⟨v, hv, ha, hb⟩ := h
  exact ⟨v, hv, by linarith [sample_drift q' q k v hv],
    by linarith [sample_drift p p' k v hv]⟩

/-- Unknown within-block dependence costs no extra robustness penalty.
The uniform guard bands scale with fresh blocks. -/
theorem approximate_blocks (p q p' q' : FiniteLaw D) (n k : ℕ) (α β : ℝ)
    (h : Regeneration.Reliable p q n k α β) :
    Regeneration.Reliable p' q' n k (α+k*totalVariation q' q) (β-k*totalVariation p p') := by
  rw [Regeneration.reliable_iff] at h ⊢
  exact approximate p q p' q' k α β h

end
end FEP.RobustThreshold
