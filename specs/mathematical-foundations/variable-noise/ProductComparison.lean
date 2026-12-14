import PreferenceBounds

/-!
# Comparing sharp product bounds with free or fixed margins

A box of width parameter one contains only the uniform table. Every wider
box has a strictly higher minimum product when both margins remain uniform.
The comparison concerns the normalized four-entry model of PreferenceBounds.
-/

namespace ProductComparison

open PreferenceBounds

variable {u v x y t : ℝ}

theorem leastProduct_one (m : Margins) : leastProduct m 1 = 1 := by
  cases m <;> norm_num [leastProduct]

/-- The separation is fourth order near the singleton. The two formulas
agree at the change of extremizer, where the parameter equals three. -/
private theorem product_difference (hu : 1 ≤ u) :
    leastProduct .fixed u - leastProduct .free u =
      if u ≤ 3 then (u - 1)^4 / u^4 else 4 * (u - 1)^2 / u^4 := by
  have hp : 0 < u := by linarith
  simp only [leastProduct]
  split <;> field_simp <;> ring

theorem free_lt_fixed (hu : 1 < u) :
    leastProduct .free u < leastProduct .fixed u := by
  have hp : 0 < u := by linarith
  have hd : 0 < u - 1 := sub_pos.mpr hu
  rw [← sub_pos, product_difference hu.le]
  split <;> positivity

/-- The tail formula in the inverse width is strictly increasing
for positive arguments up to one. This includes comparisons across the junction. -/
private theorem tail_lt (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    x^3 * (4 - 3*x) < y^3 * (4 - 3*y) := by
  have h₁ : 0 ≤ 1 - y := sub_nonneg.mpr hy
  have h₂ : 0 < 1 - x := sub_pos.mpr (hxy.trans_le hy)
  have h₃ : 0 < y - x := sub_pos.mpr hxy
  have h₄ : 0 < y := hx.trans hxy
  rw [← sub_pos, show y^3 * (4 - 3*y) - x^3 * (4 - 3*x) =
    (y-x) * (3*(1-y)*(x^2+x*y+y^2) + 3*x^2*(1-x) + (y-x)*(y+2*x)) by ring]
  positivity

/-- Enlarging the box strictly decreases the sharp lower bound in either family. -/
theorem leastProduct_strictAntiOn (m : Margins) :
    StrictAntiOn (leastProduct m) (Set.Ici 1) := by
  intro u hu v hv huv
  change 1 ≤ u at hu
  change 1 ≤ v at hv
  have pu : 0 < u := by linarith
  have pv : 0 < v := by linarith
  have hi : 1/v < 1/u := one_div_lt_one_div_of_lt pu huv
  have hy : 1/u ≤ 1 := (box_one hu).1
  have hx : 0 < 1/v := by positivity
  have hd : (1 - 1/u)^2 < (1 - 1/v)^2 :=
    (sq_lt_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  cases m with
  | free =>
    obtain ⟨a, b, c, d, h, r⟩ := minimum_exists .free hu
    have lb := free_inequalities hu h
    rw [r] at lb
    -- Use the active branch at v. Both candidate lower bounds hold at u,
    -- even if that branch is inactive there.
    change (if v ≤ 3 then (4 - v - 2 / v) / v else (4 - 3 / v) / v ^ 3) <
      leastProduct .free u
    split
    · refine lt_of_lt_of_le ?_ lb.1
      rw [show (4-v-2/v)/v = 1 - 2*(1-1/v)^2 by field_simp; ring,
          show (4-u-2/u)/u = 1 - 2*(1-1/u)^2 by field_simp; ring]
      linarith
    · refine lt_of_lt_of_le ?_ lb.2
      convert tail_lt hx hi hy using 1 <;> ring
  | fixed =>
    simp only [leastProduct]
    apply (sq_lt_sq₀ (div_nonneg (by linarith) pv.le) (div_nonneg (by linarith) pu.le)).mpr
    rw [show (2-1/v)/v = 1 - (1-1/v)^2 by field_simp; ring,
        show (2-1/u)/u = 1 - (1-1/u)^2 by field_simp; ring]
    linarith

end ProductComparison
