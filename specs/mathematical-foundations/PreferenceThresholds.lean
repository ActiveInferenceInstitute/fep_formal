import PreferenceBounds

/-!
# When can the minimum cross zero?

The relevant deviation is 1 - 1/u. The free product decreases as one minus
twice its square until u = 3. The fixed product is the square of one minus
its square. These exact formulas give two different thresholds.
-/

namespace PreferenceBounds
noncomputable section

private def radius : Margins → ℝ
  | .free => Real.sqrt (11 / 54)
  | .fixed => Real.sqrt (1 - 4 / Real.sqrt 27)

/-- First box parameter for which a tie is feasible. -/
def cutoff (m : Margins) : ℝ := 1 / (1 - radius m)

variable {u : ℝ} {m : Margins}

private theorem ratio_sq : (4 / Real.sqrt 27)^2 = 16 / 27 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem ratio_lt_one : 4 / Real.sqrt 27 < 1 := by
  nlinarith [ratio_sq, show 0 < 4 / Real.sqrt 27 by positivity]

private theorem radius_mem (m : Margins) : 0 ≤ radius m ∧ radius m < 1 := by
  cases m with
  | free =>
    exact ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by norm_num)⟩
  | fixed =>
    refine ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr ?_⟩
    linarith [show 0 < 4 / Real.sqrt 27 by positivity]

theorem cutoff_ge_one (m : Margins) : 1 ≤ cutoff m := by
  unfold cutoff
  exact (le_div_iff₀ (sub_pos.mpr (radius_mem m).2)).mpr (by linarith [(radius_mem m).1])

theorem free_cutoff : cutoff .free = (54 + 3 * Real.sqrt 66) / 43 := by
  have hr : radius .free ^ 2 = 11 / 54 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 66 = 18 * radius .free := by
    rw [← Real.sqrt_sq (show 0 ≤ 18 * radius .free from
      mul_nonneg (by norm_num) (radius_mem _).1)]
    congr 1
    nlinarith
  rw [cutoff, hs, div_eq_div_iff (sub_pos.mpr (radius_mem .free).2).ne' (by norm_num)]
  nlinarith

theorem fixed_cutoff : cutoff .fixed = 1 / (1 - Real.sqrt (1 - 4 / Real.sqrt 27)) := rfl

private theorem deviations (m : Margins) (hu : 1 ≤ u) :
    (radius m ^ 2 ≤ (1 - 1/u)^2 ↔ cutoff m ≤ u) ∧
    (radius m ^ 2 < (1 - 1/u)^2 ↔ cutoff m < u) := by
  have pu : 0 < u := by linarith
  have hd := sub_nonneg.mpr (box_one hu).1
  have hp := sub_pos.mpr (radius_mem m).2
  rw [sq_le_sq₀ (radius_mem m).1 hd, sq_lt_sq₀ (radius_mem m).1 hd]
  unfold cutoff
  rw [div_le_iff₀ hp, div_lt_iff₀ hp]
  have hmul : (1 / u) * u = 1 := one_div_mul_cancel pu.ne'
  constructor
  · rw [← mul_le_mul_iff_left₀ pu]
    constructor <;> intro h <;> linarith
  · rw [← mul_lt_mul_iff_left₀ pu]
    constructor <;> intro h <;> linarith

/-- These equivalences distinguish the first possible equality from strict reversal. -/
theorem product_thresholds (m : Margins) (hu : 1 ≤ u) :
    (leastProduct m u ≤ 16/27 ↔ cutoff m ≤ u) ∧
    (leastProduct m u < 16/27 ↔ cutoff m < u) := by
  have pu : 0 < u := by linarith
  have ⟨h₁,h₂⟩ := deviations m hu
  rw [← h₁, ← h₂]
  cases m with
  | free =>
    have hr : radius .free ^ 2 = 11 / 54 := Real.sq_sqrt (by norm_num)
    rw [hr]
    by_cases h : u ≤ 3
    · have he : leastProduct .free u = 1 - 2 * (1 - 1/u)^2 := by
        simp only [leastProduct, ite_eq_left h]
        field_simp
        ring
      rw [he]
      constructor <;> constructor <;> intro hh <;> linarith
    · have h₃ : (3:ℝ) < u := lt_of_not_ge h
      have hv : 1/u ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) h₃.le
      have h₄ : 11/54 < (1-1/u)^2 := by
        nlinarith [sq_nonneg (1/u - 1/3)]
      have h₅ : leastProduct .free u < 16/27 := by
        simp only [leastProduct, ite_eq_right h]
        apply (div_lt_iff₀ (by positivity : 0 < u^3)).mpr
        linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) h₃.le 3,
          show 0 < 3/u by positivity]
      exact ⟨iff_of_true h₅.le h₄.le, iff_of_true h₅ h₄⟩
  | fixed =>
    have hr : radius .fixed ^ 2 = 1 - 4 / Real.sqrt 27 :=
      Real.sq_sqrt (sub_nonneg.mpr ratio_lt_one.le)
    have he : (2-1/u)/u = 1 - (1-1/u)^2 := by ring
    have hv : 0 ≤ (2-1/u)/u := div_nonneg (by linarith [(box_one hu).1]) pu.le
    have hw : 0 ≤ 4 / Real.sqrt 27 := by positivity
    simp only [leastProduct, ← ratio_sq, hr, sq_le_sq₀ hv hw, sq_lt_sq₀ hv hw]
    constructor <;> constructor <;> intro hh <;> linarith

theorem gap_thresholds (m : Margins) (hu : 1 ≤ u) :
    (leastGap m u ≤ 0 ↔ cutoff m ≤ u) ∧ (leastGap m u < 0 ↔ cutoff m < u) := by
  have hp := leastProduct_pos m hu
  have hq : 0 < 27/16 * leastProduct m u := by positivity
  obtain ⟨h₁,h₂⟩ := product_thresholds m hu
  have hlo := Real.log_le_log_iff hq zero_lt_one
  have hlt := Real.log_lt_log_iff hq zero_lt_one
  rw [Real.log_one] at hlo hlt
  unfold leastGap
  rw [← h₁, ← h₂, div_le_iff₀ (by norm_num : (0:ℝ) < 4), div_lt_iff₀ (by norm_num : (0:ℝ) < 4),
    zero_mul, hlo, hlt]
  constructor <;> constructor <;> intro h <;> linarith

theorem threshold_separation : cutoff .free < 19/10 ∧ 19/10 < cutoff .fixed := by
  constructor
  · apply (product_thresholds .free (by norm_num : (1:ℝ) ≤ 19/10)).2.mp
    norm_num [leastProduct]
  · apply lt_of_not_ge
    rw [← (product_thresholds .fixed (by norm_num : (1:ℝ) ≤ 19/10)).1]
    norm_num [leastProduct]

end
end PreferenceBounds

#print axioms PreferenceBounds.cutoff_ge_one
#print axioms PreferenceBounds.free_cutoff
#print axioms PreferenceBounds.fixed_cutoff
#print axioms PreferenceBounds.product_thresholds
#print axioms PreferenceBounds.gap_thresholds
#print axioms PreferenceBounds.threshold_separation
