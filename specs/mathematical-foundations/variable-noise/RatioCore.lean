import NoiseBoundary

/-!
# Ordering the threshold ratio

This comparison concerns the shape of the two product equations. It
covers both branches and pairs on opposite sides of the switch.
-/
namespace RatioCore
open NoisePeak
noncomputable section

def gain (x y : ℝ) := (1-x)/(1-y)

structure Pair (x y : ℝ) : Prop where
  nonneg : 0 ≤ x
  below : x ≤ y
  strict : 0 < y → x < y
  high : y < 1
  left : x ≤ 2/3 → 1 - 2*x^2 = (1-y^2)^2
  right : 2/3 ≤ x → (1-x)^3 * (1+3*x) = (1-y^2)^2

variable {x y u v : ℝ}

theorem junction : Pair (2/3) c := by
  obtain ⟨hc,hc1,hc2⟩ := c_spec
  refine ⟨by norm_num, hc.le, fun _ => hc, hc1, ?_, ?_⟩ <;>
    intro _ <;> rw [hc2] <;> norm_num

theorem early (p : Pair x y) (q : Pair u v) (hy : y < v)
    (h1 : x ≤ 2/3) (h2 : u ≤ 2/3) : gain x y < gain u v := by
  have ny := p.nonneg.trans p.below
  have hv := ny.trans_lt hy
  have gu : 0 < v-u := sub_pos.mpr (q.strict hv)
  have slope : u*y ≤ x*v := by
    apply (sq_le_sq₀ (mul_nonneg q.nonneg ny) (mul_nonneg p.nonneg hv.le)).mp
    have he : 2*(x*v)^2 - 2*(u*y)^2 = (y*v)^2 * (v^2-y^2) := by
      linarith only [congrArg (fun a : ℝ => a * v^2) (p.left h1),
         congrArg (fun a : ℝ => a * y^2) (q.left h2)]
    have hs := (sq_lt_sq₀ ny hv.le).mpr hy
    linarith only [he,mul_nonneg (sq_nonneg (y*v)) (sub_nonneg.mpr hs.le)]
  have hg : y-x < v-u := by
    apply lt_of_mul_lt_mul_right _ hv.le
    linarith only [slope,mul_pos gu (sub_pos.mpr hy)]
  rw [gain,gain,div_lt_div_iff₀ (sub_pos.mpr p.high) (sub_pos.mpr q.high)]
  linarith only [mul_pos gu (sub_pos.mpr hy),
    mul_pos (sub_pos.mpr hg) (sub_pos.mpr q.high)]

def denominator (x : ℝ) := (1-x)*(1+3*x)

theorem denominator_pos (p : Pair x y) : 0 < denominator x :=
  mul_pos (sub_pos.mpr (p.below.trans_lt p.high)) (by linarith [p.nonneg])

theorem denominator_order (h : 2/3 ≤ x) (hu : x < u) : denominator u < denominator x := by
  unfold denominator
  linarith only [mul_pos (sub_pos.mpr hu) (show 0 < 3*(x+u)-2 by linarith)]

theorem late_identity (p : Pair x y) (hx : 2/3 ≤ x) :
    gain x y ^ 2 = (1+y)^2 / denominator x := by
  have h1 := sub_pos.mpr p.high
  rw [gain,div_pow,div_eq_div_iff (by positivity) (denominator_pos p).ne']
  unfold denominator
  linarith only [p.right hx]

theorem late (p : Pair x y) (q : Pair u v) (hx : x < u) (hy : y < v)
    (h : 2/3 ≤ x) : gain x y < gain u v := by
  have ny := p.nonneg.trans p.below
  have hv := ny.trans_lt hy
  have gx : 0 ≤ gain x y :=
    div_nonneg (sub_nonneg.mpr (p.below.trans p.high.le)) (sub_nonneg.mpr p.high.le)
  have gu : 0 ≤ gain u v :=
    div_nonneg (sub_nonneg.mpr (q.below.trans q.high.le)) (sub_nonneg.mpr q.high.le)
  apply (sq_lt_sq₀ gx gu).mp
  rw [late_identity p h, late_identity q (h.trans hx.le),
    div_lt_div_iff₀ (denominator_pos p) (denominator_pos q)]
  have hn : (1+y)^2 < (1+v)^2 := by nlinarith
  exact (mul_lt_mul_of_pos_right hn (denominator_pos q)).trans
    (mul_lt_mul_of_pos_left (denominator_order h hx) (by positivity))

theorem later_than_peak (p : Pair x y) (hx : 2/3 < x) : c < y := by
  obtain ⟨hc,_,hc2⟩ := c_spec
  have h1 : 0 < 1-x := sub_pos.mpr (p.below.trans_lt p.high)
  have ny := p.nonneg.trans p.below
  have hd : denominator x < 1 := by
    have hh := denominator_order (le_refl (2/3)) hx
    norm_num [denominator] at hh ⊢
    exact hh
  have hl : (1-y^2)^2 < (1/3:ℝ)^2 := by
    have hs : (1-x)^2 < (1/3:ℝ)^2 := (sq_lt_sq₀ h1.le (by norm_num)).mpr (by linarith)
    have hk := mul_lt_mul_of_pos_right hd (pow_pos h1 2)
    unfold denominator at hk
    linarith only [hk,hs,p.right hx.le]
  have ht := (sq_lt_sq₀ (by nlinarith [p.high]) (by norm_num)).mp hl
  exact (sq_lt_sq₀ (by linarith) ny).mp (by linarith)

theorem gain_increasing (p : Pair x y) (q : Pair u v) (hx : x < u) (hy : y < v) :
    gain x y < gain u v := by
  by_cases hl : u ≤ 2/3
  · exact early p q hy (hx.le.trans hl) hl
  by_cases hr : 2/3 ≤ x
  · exact late p q hx hy hr
  have hi := below p.nonneg (p.nonneg.trans p.below) p.high (lt_of_not_ge hr) (p.left (by linarith))
  exact (early p junction (by linarith) (by linarith) le_rfl).trans
    (late junction q (lt_of_not_ge hl) (later_than_peak q (lt_of_not_ge hl)) le_rfl)

end
end RatioCore
