import Optimizer
import ThresholdParameters

/-! Construction of the posterior targets and existence of an interior root. -/

namespace PricedOptimizer
noncomputable section
open InformationPrice SensorCutoff Real

def width (t : ℝ) : ℝ := log (cosh (h/t))
def err (t u : ℝ) : ℝ := (exp u - exp (-(h/t))) / (exp (h/t) - exp (-(h/t)))

variable {t u v : ℝ}

theorem width_bounds (ht : 0 < t) : 0 < width t ∧ width t < h / t := by
  obtain ⟨a,b⟩ := k_bounds ht
  rw [k_eq ht, ← width] at a b
  exact ⟨pos_of_mul_pos_right a ht.le, (lt_div_iff₀ ht).mpr (by linarith)⟩

theorem denom (ht : 0 < t) : 0 < exp (h/t) - exp (-(h/t)) :=
  sub_pos.mpr (exp_lt_exp.mpr (neg_lt_self (div_pos h_bounds.1 ht)))

theorem err_hi (ht : 0 < t) : err t (width t) = 1/2 := by
  rw [err, width, exp_log (cosh_pos _), cosh_eq, div_eq_iff (denom ht).ne']
  ring

theorem err_strict (ht : 0 < t) : StrictMono (err t) := by
  intro x y hxy
  exact div_lt_div_of_pos_right (sub_lt_sub_right (exp_lt_exp.mpr hxy) _) (denom ht)

theorem err_range (ht : 0 < t) (ha : -width t ≤ u) (hb : u ≤ width t) :
    0 < err t u ∧ err t u ≤ 1/2 := by
  refine ⟨div_pos (sub_pos.mpr (exp_lt_exp.mpr ?_)) (denom ht), ?_⟩
  · linarith only [ha,(width_bounds ht).2]
  · exact ((err_strict ht).monotone hb).trans_eq (err_hi ht)

/-- These two exponential relations produce the log equations in the certificate. -/
theorem err_ratio (ht : 0 < t) (u : ℝ) :
    1 - err t u = exp (u + h/t) * err t (-u) := by
  have hp : exp (u + h/t) * exp (-u) = exp (h/t) := by
    rw [← exp_add]; ring_nf
  have hq : exp (u + h/t) * exp (-(h/t)) = exp u := by
    rw [← exp_add]; ring_nf
  rw [err, err, ← mul_div_assoc, mul_sub, hp, hq]
  field_simp [(denom ht).ne']
  ring

theorem tilt_of_bracket (ht : 0 < t) (ha : -width t ≤ u) (hb : u ≤ width t) :
    Tilt t u (err t (-u)) (err t u) := by
  obtain ⟨a,b⟩ := err_range ht ha hb
  obtain ⟨c,d⟩ := err_range ht (neg_le_neg hb) (neg_le.mp ha)
  refine ⟨ht,c,by linarith,a,by linarith,?_,?_⟩
  · rw [err_ratio ht, log_mul (exp_pos _).ne' c.ne', log_exp]
    field_simp
    ring
  · rw [err_ratio ht, neg_neg, log_mul (exp_pos _).ne' a.ne', log_exp]
    field_simp
    ring

def mass (t v u : ℝ) : ℝ := 3/2 - 2 * preference (v + 2*t*u)
def balance (t v u : ℝ) : ℝ :=
  (1-mass t v u)*(1-2*err t (-u)) - mass t v u*(1-2*err t u)

theorem balance_cont (t v : ℝ) : Continuous (balance t v) := by
  have hc : Continuous (err t) :=
    (continuous_exp.sub continuous_const).div_const _
  have he : Continuous preference := by
    exact continuous_exp.div (continuous_const.add continuous_exp) (fun x => by
      change (1:ℝ) + exp x ≠ 0
      positivity)
  have hm : Continuous (mass t v) :=
    continuous_const.sub (continuous_const.mul (he.comp (continuous_const.add
      (continuous_const.mul continuous_id))))
  exact ((continuous_const.sub hm).mul (continuous_const.sub
    (continuous_const.mul (hc.comp continuous_id.neg)))).sub
      (hm.mul (continuous_const.sub (continuous_const.mul hc)))

theorem balance_ends (ht : 0 < t) (hv : -cut t < v) (hv' : v < cut t) :
    balance t v (-width t) < 0 ∧ 0 < balance t v (width t) := by
  rw [cut, k_eq ht, ← width] at hv hv'
  have h1 : 0 < mass t v (-width t) := by
    have he : exp (v + 2*t*(-width t)) < 3 := by
      rw [← exp_log (by norm_num : (0:ℝ)<3), exp_lt_exp, ← j]
      linarith
    rw [mass, preference]
    simp only [mul_neg] at he
    field_simp
    linarith
  have h2 : mass t v (width t) < 1 := by
    have he := exp_lt_exp.mpr (show -j < v+2*t*width t by linarith)
    rw [j, exp_neg, exp_log (by norm_num)] at he
    rw [mass, preference]
    field_simp
    linarith
  have hs := err_strict ht (neg_lt_self (width_bounds ht).1)
  rw [err_hi ht] at hs
  have hp : 0 < 1 - 2*err t (-width t) := by linarith
  rw [balance, balance, neg_neg, err_hi ht]
  constructor
  · linarith only [mul_pos h1 hp]
  · linarith only [mul_pos (sub_pos.mpr h2) hp]

theorem interior_root (ht : 0 < t) (hv : -cut t < v) (hv' : v < cut t) :
    ∃ u : ℝ, -width t < u ∧ u < width t ∧ balance t v u = 0 := by
  obtain ⟨a,b⟩ := balance_ends ht hv hv'
  obtain ⟨u,⟨l,r⟩,he⟩ := intermediate_value_Icc
    (neg_le_self (width_bounds ht).1.le) (balance_cont t v).continuousOn
    (show (0:ℝ) ∈ Set.Icc (balance t v (-width t)) (balance t v (width t)) from ⟨a.le,b.le⟩)
  exact ⟨u,l.lt_of_ne (by rintro rfl; exact a.ne he),
    r.lt_of_ne (by rintro rfl; exact b.ne' he),he⟩

end
end PricedOptimizer
