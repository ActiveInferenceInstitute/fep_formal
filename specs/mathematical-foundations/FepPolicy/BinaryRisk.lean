import FepPolicy.BinaryMixture
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real-valued risk of a Bernoulli mixture. Handles zero probabilities
by the continuous 0 log 0 convention. The integer kernel is imported
unchanged. No floating-point log or random draw enters this proof. -/

namespace FEP.BinaryMixture

noncomputable def risk (p t : ℝ) :=
  p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t))

private theorem log_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact sub_nonpos.mpr hy.le
  calc
    x - y = x * (1 - (x/y)⁻¹) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (div_pos h hy)) hx

private theorem log_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (x / y) ≤ x * (x / y - 1) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h hy)) hx

theorem risk_nonneg {p t : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ risk p t := by
  unfold risk
  have h := log_lower hp.1 ht.1
  have k := log_lower (sub_nonneg.mpr hp.2) (sub_pos.mpr ht.2)
  linarith

theorem risk_upper {p t : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    risk p t ≤ (p - t)^2 / (t * (1-t)) := by
  have h := ht.1
  have k := sub_pos.mpr ht.2
  apply le_trans (add_le_add (log_upper hp.1 h) (log_upper (sub_nonneg.mpr hp.2) k))
  apply le_of_eq
  field_simp
  ring

theorem prediction_mem {a b w : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    a + w * (b-a) ∈ Set.Icc (0:ℝ) 1 := by
  have h := sub_nonneg.mpr hw.2
  constructor
  · nlinarith [mul_nonneg ha.1 h, mul_nonneg hw.1 hb.1]
  · nlinarith [mul_le_mul_of_nonneg_right ha.2 h, mul_le_mul_of_nonneg_left hb.2 hw.1]

private theorem gap_cast (p q i n : ℕ) :
    (((p*n-q*i)+(q*i-p*n) : ℕ) : ℝ)^2 =
      ((q:ℝ) * i - (p:ℝ) * n)^2 := by
  rcases le_total (p*n) (q*i) with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, Nat.cast_mul, Nat.cast_mul]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, Nat.cast_mul, Nat.cast_mul]
    ring

/-- The exact same natural-number kernel as in the executable.
    p/q represents a calibrated continuous lottery, and H/K is the
    exact ratio of squared slope to four times variance times tolerance. -/
theorem solve_risk {a b t ε : ℝ} {p q H K : ℕ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (he : 0 < ε)
    (hq : 0 < q) (hp : p ≤ q) (hk : 0 < K)
    (cal : a + (p:ℝ)/q * (b-a) = t)
    (scale : (b-a)^2 * K = 4 * (t*(1-t)) * ε * H) :
    let (i,n) := solve p q H K
    ∀ w ∈ Set.Icc (0:ℝ) 1,
      risk (a + (i:ℝ)/n * (b-a)) t ≤ risk (a + w*(b-a)) t + ε := by
  obtain ⟨i, n, eq⟩ : ∃ i n, solve p q H K = (i,n) := ⟨_, _, rfl⟩
  have s := solve_spec p q H K hq hp hk
  rw [eq] at s ⊢
  obtain ⟨hn, hi, _, _, g⟩ := s
  have nq : 0 < (q:ℝ) := by exact_mod_cast hq
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have nk : 0 < (K:ℝ) := by exact_mod_cast hk
  have variance := mul_pos ht.1 (sub_pos.mpr ht.2)
  have lottery : (i:ℝ)/n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one nn).mpr (by exact_mod_cast hi)⟩
  have g' : (2 * (((p*n-q*i)+(q*i-p*n) : ℕ) : ℝ))^2 * H ≤
      (q:ℝ)^2 * ((K:ℝ)*n*n) := by exact_mod_cast g
  rw [mul_pow, gap_cast] at g'
  intro w hw
  apply le_trans (risk_upper (prediction_mem ha hb lottery) ht)
  apply le_trans _ (le_add_of_nonneg_left (risk_nonneg (prediction_mem ha hb hw) ht))
  apply (div_le_iff₀ variance).mpr
  have err : a + (i:ℝ)/n * (b-a) - t =
      ((q:ℝ)*i - (p:ℝ)*n) * (b-a) / (q*n:ℝ) := by
    rw [← cal]
    field_simp
    ring
  rw [err, div_pow, mul_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ nk
  rw [mul_assoc _ ((b-a)^2), scale]
  convert mul_le_mul_of_nonneg_left g' (mul_pos he variance).le using 1 <;> ring

end FEP.BinaryMixture
