module
public import FepSketches.controlled_markov
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

/-!
# Moving the origin of a derivative jet

A polynomial stores factorial-scaled coefficients. The external interface
uses raw derivatives, exactly as in the rational transport probe. Smooth
non-polynomial paths require a remainder bound. No stochastic regularity
or exact interpolation between separate control events is assumed.
-/
namespace FEP.JetTransport

open Polynomial Finset Set

noncomputable section

def coord (p : ℝ[X]) (i : ℕ) : ℝ := (i.factorial : ℝ) * p.coeff i

def advance (p : ℝ[X]) (t : ℝ) : ℝ[X] := Polynomial.taylor t p

/-- Truncate after the term with exponent n. -/
def series (v : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range (n+1), v j * t^j / (j.factorial : ℝ)

theorem advance_add (p : ℝ[X]) (s t : ℝ) :
    advance (advance p s) t = advance p (s+t) := by
  rw [advance, advance, Polynomial.taylor_taylor, add_comm, advance]

theorem rewind (p : ℝ[X]) (t : ℝ) : advance (advance p t) (-t) = p := by
  rw [advance_add, add_neg_cancel, advance, Polynomial.taylor_zero]

theorem advance_preserves_order (p : ℝ[X]) (t : ℝ) :
    (advance p t).natDegree = p.natDegree := Polynomial.natDegree_taylor p t

theorem raw_coeff (p : ℝ[X]) (i j : ℕ) :
    ((⇑derivative)^[i] p).coeff j * (j.factorial : ℝ) = coord p (i+j) := by
  have h : j.factorial * (j+i).descFactorial i = (j+i).factorial := by
    simpa using (Nat.factorial_mul_descFactorial (Nat.le_add_left i j))
  rw [coeff_iterate_derivative, nsmul_eq_mul, coord, add_comm i j, ← h, Nat.cast_mul]
  ring

theorem coord_eq_derivative (p : ℝ[X]) (i : ℕ) :
    coord p i = ((⇑derivative)^[i] p).eval 0 := by
  simpa [coeff_zero_eq_eval_zero] using (raw_coeff p i 0).symm

theorem advance_derivative (p : ℝ[X]) (i : ℕ) (t : ℝ) :
    (⇑derivative)^[i] (advance p t) = advance ((⇑derivative)^[i] p) t := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact (Polynomial.taylor_derivative _ _).symm

/-- Equal to the executable transport sum, for every derivative order.
An upper bound n on degree permits trailing zero coordinates. -/
theorem transport_formula (p : ℝ[X]) (n i : ℕ) (hn : p.natDegree ≤ n) (t : ℝ) :
    coord (advance p t) i = series (fun j => coord p (i+j)) (n-i) t := by
  rw [coord_eq_derivative, advance_derivative, advance, taylor_eval, zero_add,
    eval_eq_sum_range' (Nat.lt_succ_of_le
      ((natDegree_iterate_derivative p i).trans (Nat.sub_le_sub_right hn i))), series]
  apply sum_congr rfl
  intro j _
  rw [← raw_coeff]
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- On a nondegenerate time interval, the same sum controls smooth signals
in either direction. Apply to any smooth derivative of the trajectory. -/
theorem truncation_bound (f : ℝ → ℝ) (n : ℕ) (a b C : ℝ) (hab : a ≠ b)
    (hf : ContDiff ℝ (n+1) f)
    (hb : ∀ x ∈ uIoo a b, |iteratedDeriv (n+1) f x| ≤ C) :
    |f b - series (fun j => iteratedDeriv j f a) n (b-a)| ≤
      C * |b-a|^(n+1) / ((n+1).factorial : ℝ) := by
  have he : series (fun j => iteratedDeriv j f a) n (b-a) =
      taylorWithinEval f n (uIcc a b) a b := by
    rw [series, taylor_within_apply]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ n+1 := (mem_range.mp hj).le
    have hd : ContDiff ℝ j f := hf.of_le (by exact_mod_cast hj')
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hab) hd.contDiffAt
      left_mem_uIcc, smul_eq_mul]
    ring
  obtain ⟨x, hx, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := n) hab hf.contDiffOn
  rw [he, h, abs_div, abs_mul, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ ((n+1).factorial:ℝ) by positivity)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hb x hx) (by positivity)) (by positivity)

end

end FEP.JetTransport
