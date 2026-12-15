import AllPrices

/-! Relate the exponential formulas in the scalar solver to Lean's root. -/

namespace PricedOptimizer
noncomputable section
open InformationPrice SensorCutoff Real

def factor (t u : ℝ) : ℝ := 1 - exp (u - width t)

def policy (t u : ℝ) : ℝ :=
  factor t (-u) / (factor t (-u) + factor t u)

variable {t u v : ℝ}

theorem posterior_formula (t : ℝ) (u : ℝ) :
    err t u =
      (exp (u - h/t) - exp (-2*(h/t))) / (1 - exp (-2*(h/t))) := by
  have hh : exp (-(h/t)) * exp (-(h/t)) = exp (-2*(h/t)) := by
    rw [← exp_add]; ring_nf
  have hj : exp (h/t) * exp (-(h/t)) = 1 := by
    rw [← exp_add,add_neg_cancel,exp_zero]
  rw [err, ← mul_div_mul_right _ _ (exp_pos (-(h/t))).ne',
    sub_mul,sub_mul,hh,hj,← exp_add,sub_eq_add_neg u]

theorem balance_factor (ht : 0 < t) (u : ℝ) :
    1 - 2*err t u = (exp (h/t) + exp (-(h/t))) /
      (exp (h/t) - exp (-(h/t))) * factor t u := by
  rw [err, factor,width, exp_sub,exp_log (cosh_pos _),cosh_eq]
  have hd := denom ht
  have hh : 0 < exp (h/t) + exp (-(h/t)) := by positivity
  field_simp
  ring

theorem root_formula (ht : 0 < t) (ha : -width t < u) (hb : u < width t) :
    balance t v u = 0 ↔ policy t u = mass t v u := by
  have hf : 0 < factor t u :=
    sub_pos.mpr (exp_lt_one_iff.mpr (sub_neg.mpr hb))
  have hg : 0 < factor t (-u) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (sub_neg.mpr (neg_lt.mp ha)))
  have hp : 0 < (exp (h/t) + exp (-(h/t))) / (exp (h/t) - exp (-(h/t))) :=
    div_pos (by positivity) (denom ht)
  rw [balance, balance_factor ht,balance_factor ht,policy,div_eq_iff (add_pos hg hf).ne']
  constructor
  · intro eq
    apply mul_left_cancel₀ hp.ne'
    linarith only [eq]
  · intro eq
    have hm := congrArg (fun y : ℝ => (exp (h/t) + exp (-(h/t))) /
      (exp (h/t) - exp (-(h/t))) * y) eq
    linarith only [hm]

theorem unique_scalar (ht : 0 < t) (hv : -cut t < v) (hv' : v < cut t) :
    ∃! u : ℝ, -width t < u ∧ u < width t ∧ policy t u = mass t v u := by
  obtain ⟨x,⟨a,b,c⟩,f⟩ := unique_root ht hv hv'
  exact ⟨x,⟨a,b,(root_formula ht a b).mp c⟩,
    fun y ⟨d,e,g⟩ => f y ⟨d,e,(root_formula ht d e).mpr g⟩⟩

end
end PricedOptimizer
