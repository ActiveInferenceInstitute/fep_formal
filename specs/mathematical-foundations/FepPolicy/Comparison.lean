import FepPolicy.ChannelGate
import FepPolicy.BinaryFEP

/-! Exact comparison of Bernoulli KL risks. The two probabilities share a
denominator m. The tolerance is log(u/v). All executable arithmetic is on
natural numbers, including the 0^0 = 1 endpoint convention. -/

namespace FEP.BinaryComparison
open BinaryMixture

def within (j k m a b u v : ℕ) : Bool :=
  decide (top j m b * bot k m a b * v^m ≤ top k m b * bot j m a b * u^m)

private theorem self_pos (j : ℕ) {b : ℕ} (hb : 0 < b) : 0 < (j*b)^j := by
  cases j with
  | zero => simp
  | succ j => exact pow_pos (Nat.mul_pos (Nat.succ_pos j) hb) _

private theorem atom (j : ℕ) {m a b : ℕ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    Real.log (((j*b)^j : ℕ) : ℝ) - Real.log (((m*a)^j : ℕ) : ℝ) =
    (j : ℝ) * Real.log (((j : ℝ) / m) / ((a : ℝ) / b)) := by
  by_cases hj : j = 0
  · simp [hj]
  have eq : ((j : ℝ) / m) / ((a : ℝ) / b) = (j*b : ℝ)/(m*a) := by
    field_simp
  rw [eq, Real.log_div (by positivity) (by positivity)]
  push_cast
  rw [Real.log_pow, Real.log_pow, mul_sub]

theorem scaled (j m a b : ℕ) (hj : j ≤ m) (hm : 0 < m) (ha : 0 < a) (hab : a < b) :
    (m : ℝ) * risk ((j : ℝ)/m) ((a : ℝ)/b) =
      Real.log (top j m b) - Real.log (bot j m a b) := by
  have hb : 0 < b := by omega
  have hc : 0 < b-a := by omega
  have hj' := atom j hm ha hb
  have hk' := atom (m-j) hm hc hb
  have r : 1 - (j : ℝ)/m = ((m-j : ℕ) : ℝ)/m := by
    rw [Nat.cast_sub hj]; field_simp
  have s : 1 - (a : ℝ)/b = ((b-a : ℕ) : ℝ)/b := by
    rw [Nat.cast_sub (le_of_lt hab)]; field_simp
  have x := self_pos j hb
  have y := self_pos (m-j) hb
  unfold top bot risk
  rw [r, s, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  rw [mul_add, ← mul_assoc, ← mul_assoc (m : ℝ), mul_div_cancel₀ _ (by positivity),
      mul_div_cancel₀ _ (by positivity)]
  linarith only [hj',hk']

theorem within_iff (j k m a b u v : ℕ) (hj : j ≤ m) (hk : k ≤ m) (hm : 0 < m)
    (ha : 0 < a) (hab : a < b) (hu : 0 < u) (hv : 0 < v) :
    within j k m a b u v = true ↔
      risk ((j : ℝ)/m) ((a : ℝ)/b) ≤ risk ((k : ℝ)/m) ((a : ℝ)/b) + Real.log ((u : ℝ)/v) := by
  have hb : 0 < b := by omega
  have hc : 0 < b-a := by omega
  have ht (i : ℕ) : 0 < top i m b := Nat.mul_pos (self_pos _ hb) (self_pos _ hb)
  have hd (i : ℕ) : 0 < bot i m a b := by unfold bot; positivity
  have h1 := ht j
  have h2 := ht k
  have h3 := hd j
  have h4 := hd k
  rw [within, decide_eq_true_eq, ← Nat.cast_le (α := ℝ),
      ← Real.log_le_log_iff (by positivity) (by positivity)]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_div (by positivity) (by positivity)]
  have hm' : (0:ℝ) < m := by positivity
  conv_rhs =>
    rw [← mul_le_mul_iff_right₀ hm', mul_add, scaled _ _ _ _ hj hm ha hab, scaled _ _ _ _ hk hm ha hab]
  constructor <;> intro h <;> linarith

end FEP.BinaryComparison
