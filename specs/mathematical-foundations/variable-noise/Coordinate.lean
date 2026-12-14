import RatioCore

/-!
# The coordinate used to compare decision intervals matters

The ratio V/U and upper-bound span V-U are largest only at deterministic
flips. The inverse-coordinate length 1/U-1/V instead peaks at an interior
pair of reflected flip probabilities, as proved in NoisePeak.
-/
namespace Coordinate
open PreferenceBounds RangeCore NoiseRange NoiseWidth NoisePeak NoiseOrder RatioCore
noncomputable section

variable {e a b : ℝ}
  (he : e ∈ Set.Icc (0:ℝ) 1)
  (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)

def relative := firstTie he .fixed / firstTie he .free

def span := firstTie he .fixed - firstTie he .free

theorem radius_order {u v : ℝ} (hu : 1 ≤ u) (h : u < v) : radius u < radius v :=
  sub_lt_sub_left (one_div_lt_one_div_of_lt (by linarith) h) 1

theorem tie_order : firstTie he .free ≤ firstTie he .fixed := by
  by_cases h : e = 1/2
  · rw [(threshold_one_iff he .free).mpr h,(threshold_one_iff he .fixed).mpr h]
  exact (strict_separation he h).le

theorem realizes : Pair (radius (firstTie he .free)) (radius (firstTie he .fixed)) := by
  let u := firstTie he .free
  let v := firstTie he .fixed
  have hu : 1 ≤ u := (firstTie_spec he .free).1
  have hv : 1 ≤ v := (firstTie_spec he .fixed).1
  have pu : 0 < u := by linarith
  have pv : 0 < v := by linarith
  have h0 : 0 ≤ radius u := sub_nonneg.mpr (box_one hu).1
  have h1 : radius v < 1 := sub_lt_self _ (by positivity)
  have pair : radius u ≤ radius v ∧ (0 < radius v → radius u < radius v) := by
    by_cases h : e = 1/2
    · unfold u v
      rw [(threshold_one_iff he .free).mpr h,(threshold_one_iff he .fixed).mpr h]
      norm_num [radius]
    have hxy : radius u < radius v := radius_order hu (strict_separation he h)
    exact ⟨hxy.le,fun _ => hxy⟩
  have hp : leastProduct .free u = (1-(radius v)^2)^2 := by
    rw [show leastProduct .free u = leastProduct .fixed v from matching_products he]
    unfold leastProduct radius
    field_simp
    ring
  change Pair (radius u) (radius v)
  refine ⟨h0,pair.1,pair.2,h1,?_,?_⟩
  · intro h
    have hu3 : u ≤ 3 := by unfold radius at h; field_simp at h; linarith
    rw [← hp]
    unfold leastProduct radius
    rw [ite_eq_left hu3]
    field_simp
    ring
  intro h
  have hu3 : 3 ≤ u := by unfold radius at h; field_simp at h; linarith
  rw [← hp]
  rcases hu3.eq_or_lt with h3|h3
  · rw [← h3]
    norm_num [leastProduct,radius]
  unfold leastProduct radius
  rw [ite_eq_right h3.not_ge]
  field_simp
  ring

theorem gain_eq :
    gain (radius (firstTie he .free)) (radius (firstTie he .fixed)) = relative he := by
  have h1 := (firstTie_spec he .free).1
  have h2 := (firstTie_spec he .fixed).1
  have hu : 0 < firstTie he .free := by linarith
  have hv : 0 < firstTie he .fixed := by linarith
  unfold gain radius relative
  field_simp
  ring

theorem width_identity : span he = (relative he - 1)*firstTie he .free := by
  have h1 := (firstTie_spec he .free).1
  have hu : 0 < firstTie he .free := by linarith
  unfold span relative
  field_simp

theorem strict (h : a < b) (hhalf : b ≤ 1/2) :
    relative hb < relative ha ∧ span hb < span ha := by
  have h1 := threshold_strict ha hb .free h hhalf
  have h2 := threshold_strict ha hb .fixed h hhalf
  have h3 := (firstTie_spec hb .free).1
  have h4 := (firstTie_spec hb .fixed).1
  have hp : 0 < firstTie hb .free := by linarith
  have ratio : relative hb < relative ha := by
    rw [← gain_eq, ← gain_eq]
    exact gain_increasing (realizes hb) (realizes ha) (radius_order h3 h1) (radius_order h4 h2)
  have hr : 1 ≤ relative hb := (one_le_div hp).mpr (tie_order hb)
  refine ⟨ratio, ?_⟩
  rw [width_identity,width_identity]
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_right ratio 1) hp).trans
    (mul_lt_mul_of_pos_left h1 (sub_pos.mpr (hr.trans_lt ratio)))

theorem reflected (h : b = 1-a) :
    relative hb = relative ha ∧ span hb = span ha := by
  unfold relative span
  rw [threshold_flip ha hb .free h,threshold_flip ha hb .fixed h]
  simp

theorem deterministic_maxima (hz : (0:ℝ) ∈ Set.Icc (0:ℝ) 1) :
    ((e = 0 ∨ e = 1) ∧ relative he = relative hz ∧ span he = span hz) ∨
    (0 < e ∧ e < 1 ∧ relative he < relative hz ∧ span he < span hz) := by
  rcases he.1.eq_or_lt with h|h
  · subst e
    simp
  rcases he.2.eq_or_lt with h1|h1
  · exact Or.inl ⟨Or.inr h1,reflected hz he (by linarith)⟩
  refine Or.inr ⟨h,h1,?_⟩
  by_cases hh : e ≤ 1/2
  · exact strict hz he h hh
  have hr : 1-e ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [← (reflected he hr rfl).1,← (reflected he hr rfl).2]
  exact strict hz hr (by linarith) (by linarith)

/-- The fair channel is the unique minimizer for both measurements. -/
theorem fair_minima :
    (e = 1/2 ∧ relative he = 1 ∧ span he = 0) ∨
    (e ≠ 1/2 ∧ 1 < relative he ∧ 0 < span he) := by
  by_cases h : e = 1/2
  · left
    unfold relative span
    rw [(threshold_one_iff he .free).mpr h,(threshold_one_iff he .fixed).mpr h]
    exact ⟨h,div_one _,sub_self _⟩
  have hp : 0 < firstTie he .free := lt_of_lt_of_le zero_lt_one (firstTie_spec he .free).1
  have hs := strict_separation he h
  exact Or.inr ⟨h,(one_lt_div hp).mpr hs,sub_pos.mpr hs⟩

/-- At either interior inverse-width maximum, c = sqrt (2/3).
The upper span is 3c and the relative change is 1+c. -/
theorem at_switch (h : firstTie he .free = 3) :
    relative he = 1+c ∧ span he = 3*c ∧ width he = c-2/3 := by
  have hw := (sharp he).2.mpr h
  obtain ⟨_,hc,hc2⟩ := c_spec
  have h3 : radius 3 = 2/3 := by norm_num [radius]
  have hy : radius (firstTie he .fixed) = c := by
    unfold width at hw
    rw [h,h3] at hw
    linarith only [hw]
  have ht : relative he = 1+c := by
    rw [← gain_eq he,h,h3,hy,gain,div_eq_iff (sub_pos.mpr hc).ne']
    linarith only [hc2]
  refine ⟨ht,?_,hw⟩
  rw [width_identity,ht,h]
  ring

end
end Coordinate
