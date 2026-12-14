import NoiseOrder

/-!
# How narrow can the decision band become?

Write U,V for the free and fixed first ties, x=1-1/U and y=1-1/V.
On the first product branch, the normalized width (V-U)/(UV) differs
from y³/4 by strictly between y⁵/32 and y⁵/18 when the signal is nonzero.
The comparison is finite and requires no asymptotic approximation.
-/

namespace NoiseWidth
open VariableChannel PreferenceBounds RangeCore NoiseRange
noncomputable section

def radius (u : ℝ) := 1 - 1/u

theorem remainder {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1)
    (identity : 1 - 2*x^2 = (1-y^2)^2) :
    y^5 / 32 < (y-x) - y^3 / 4 ∧ (y-x) - y^3 / 4 < y^5 / 18 := by
  have py : 0 < y := hx.trans_lt hxy
  have ps : 0 < y+x := by linarith
  have pd : 0 < y-x := by linarith
  have eq : 2 * (y-x) * (y+x) = y^4 := by linarith only [identity]
  have narrow : y < 2*x := by
    have h1 : 0 < y^2 * (1-y^2) := by
      have : 0 < 1-y^2 := by nlinarith
      positivity
    have h2 : y^2 < (2*x)^2 := by nlinarith only [identity,h1,sq_nonneg y]
    exact (sq_lt_sq₀ py.le (by linarith)).mp h2
  have lb : y^3/4 < y-x := by
    apply lt_of_mul_lt_mul_right _ ps.le
    linarith only [eq,mul_pos (pow_pos py 3) pd]
  have ub : y-x < y^3/3 := by
    apply lt_of_mul_lt_mul_right _ ps.le
    linarith only [eq,mul_pos (pow_pos py 3) (sub_pos.mpr narrow)]
  constructor
  · apply lt_of_mul_lt_mul_right _ ps.le
    linarith only [eq,mul_lt_mul_of_pos_left lb (pow_pos py 3),mul_pos (pow_pos py 5) pd]
  · apply lt_of_mul_lt_mul_right _ ps.le
    linarith only [eq,mul_lt_mul_of_pos_left ub (pow_pos py 3),
      mul_pos (pow_pos py 5) (sub_pos.mpr narrow)]

variable {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) 1)

theorem first_branch :
    firstTie he .free ≤ 3 ↔ signal e ≤ Real.log 9 / 4 := by
  obtain ⟨hU,hzero⟩ := firstTie_spec he .free
  have h3 : lower .free (signal e) 3 = signal e - Real.log 9 / 4 := by
    rw [lower,show leastProduct .free 3 = (9:ℝ)⁻¹ by norm_num [leastProduct],
      Real.log_inv]
    ring
  constructor
  · intro h
    have hle := (lower_strict .free (signal e)).antitoneOn hU (by norm_num) h
    linarith
  intro h
  by_contra! hn
  have hlt := lower_strict .free (signal e) (show (3:ℝ) ∈ Set.Ici 1 by norm_num) hU hn
  linarith

theorem matching_products :
    leastProduct .free (firstTie he .free) = leastProduct .fixed (firstTie he .fixed) := by
  obtain ⟨hu,h1⟩ := firstTie_spec he .free
  obtain ⟨hv,h2⟩ := firstTie_spec he .fixed
  unfold lower at h1 h2
  rw [← Real.exp_log (leastProduct_pos .free hu),← Real.exp_log (leastProduct_pos .fixed hv)]
  congr 1
  linarith

theorem cubic_width (hne : e ≠ 1/2) (hsmall : signal e ≤ Real.log 9 / 4) :
    let u := firstTie he .free
    let v := firstTie he .fixed
    let y := radius v
    y^5 / 32 < (v-u)/(v*u) - y^3 / 4 ∧ (v-u)/(v*u) - y^3 / 4 < y^5 / 18 := by
  intro u v y
  have h3 : u ≤ 3 := (first_branch he).mpr hsmall
  have hu : 1 ≤ u := (firstTie_spec he .free).1
  have huv : u < v := strict_separation he hne
  have pu : 0 < u := by linarith
  have pv : 0 < v := by linarith
  have h0 : 0 ≤ radius u := sub_nonneg.mpr (box_one hu).1
  have hxy : radius u < radius v := sub_lt_sub_left (one_div_lt_one_div_of_lt pu huv) 1
  have hy : radius v < 1 := sub_lt_self _ (by positivity)
  have hp : leastProduct .free u = leastProduct .fixed v := matching_products he
  rw [show leastProduct .free u = 1 - 2*(radius u)^2 by
        unfold leastProduct radius
        rw [ite_eq_left h3]
        field_simp
        ring,
      show leastProduct .fixed v = (1-(radius v)^2)^2 by
        unfold leastProduct radius
        field_simp
        ring] at hp
  rw [show (v-u)/(v*u) = radius v - radius u by unfold radius; field_simp; ring]
  exact remainder h0 hxy hy hp

end
end NoiseWidth
