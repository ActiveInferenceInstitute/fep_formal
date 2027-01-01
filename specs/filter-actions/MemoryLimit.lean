import PersistentSignal
import Mathlib.Analysis.PSeries

/-!
# Memory along a run of hits

The noise ratio may now be below, equal to or above the retention probability.
The recursion comes from the normalized finite filter, including the mass
that was already at reset before the new transition.
-/

namespace FilterActions.PersistentSignal

open FEP FEP.FiniteMarkovDynamics FEP.TemporalInference Finset Filter Topology

variable (m : Model)

def active (p : FiniteLaw (Fin 3)) : ℝ := p 0 + p 1

theorem active_nonneg (p : FiniteLaw (Fin 3)) : 0 ≤ active p :=
  add_nonneg (p.nonneg 0) (p.nonneg 1)

theorem evidence_formula (p : FiniteLaw (Fin 3)) :
    (hit m).evidence p = (m.e + (1 - m.e) * m.d * active p) / 2 := by
  have h := p.sum_one
  rw [Fin.sum_univ_three] at h
  change (sensor m).predictive ((reset m).predictive p) true = _
  rw [FiniteKernel.predictive_mass, Fin.sum_univ_three]
  simp_rw [predicted]
  norm_num [sensor, active]
  rw [show p 2 = 1 - (p 0 + p 1) by linarith]
  ring

variable (he : 0 < m.e)

include he in
theorem possible (p : FiniteLaw (Fin 3)) : 0 < (hit m).evidence p := by
  rw [evidence_formula]
  exact half_pos (add_pos_of_pos_of_nonneg he (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr m.bounded.le) m.retention.le) (active_nonneg p)))

/-- No fallback is needed on this word when the sensor has positive noise. -/
noncomputable def afterHits (p : FiniteLaw (Fin 3)) : ℕ → FiniteLaw (Fin 3)
  | 0 => p
  | n + 1 => (hit m).update (afterHits p n) (possible m he _)

variable (p : FiniteLaw (Fin 3))

theorem live_cell (n : ℕ) (i : Fin 3) (hi : i ≠ 2) :
    afterHits m he p (n+1) i * (hit m).evidence (afterHits m he p n) =
      afterHits m he p n i * m.d / 2 := by
  let q := afterHits m he p n
  have h : afterHits m he p (n+1) i * (hit m).evidence q =
      (reset m).predictive q i * sensor m i true :=
    forwardFilter_reconstruction q (reset m) (sensor m) true (possible m he q) i
  rw [h, predicted]
  simp [hi, sensor, q]
  ring

noncomputable def x (n : ℕ) : ℝ := active (afterHits m he p n)

theorem scaled (n : ℕ) :
    x m he p (n+1) * (hit m).evidence (afterHits m he p n) = x m he p n * m.d / 2 := by
  unfold x active
  rw [add_mul, live_cell m he p n 0 (by decide), live_cell m he p n 1 (by decide)]
  ring

theorem recursion (n : ℕ) :
    x m he p (n+1) = m.d * x m he p n / (m.e + (1 - m.e) * m.d * x m he p n) := by
  have h := scaled m he p n
  have hz := possible m he (afterHits m he p n)
  rw [evidence_formula] at h hz
  change _ * ((_ + _ * x m he p n) / 2) = _ at h
  change 0 < (_ + _ * x m he p n) / 2 at hz
  apply (eq_div_iff (by linarith : m.e + (1 - m.e) * m.d * x m he p n ≠ 0)).mpr
  linarith

/-- The difference in expected losses follows the live mass exactly,
without any approximation or stationary initial law. -/
theorem gap_scale (n : ℕ) :
    (risk (afterHits m he p n) true - risk (afterHits m he p n) false) * active p =
      (risk p true - risk p false) * x m he p n := by
  have gap (q : FiniteLaw (Fin 3)) : risk q true - risk q false = q 0 - q 1 := by
    norm_num [risk, wrong, VariationalDuality.expectation, Fin.sum_univ_three]
  simp only [gap]
  induction n with
  | zero => rfl
  | succ n ih =>
    apply mul_right_cancel₀ (possible m he (afterHits m he p n)).ne'
    rw [mul_right_comm, sub_mul, live_cell m he p n 0 (by decide),
      live_cell m he p n 1 (by decide), mul_assoc (p 0 - p 1), scaled]
    linarith only [congrArg (fun v : ℝ ↦ v * m.d) ih]

variable (hp : 0 < active p)
include hp

theorem x_pos (n : ℕ) : 0 < x m he p n := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [recursion]
    have hd := m.retention
    have hu := sub_pos.mpr m.bounded
    positivity

theorem inverse_step (n : ℕ) :
    (x m he p (n+1))⁻¹ = m.e / m.d * (x m he p n)⁻¹ + (1 - m.e) := by
  have hd := m.retention
  have hx := x_pos m he p hp n
  rw [recursion, inv_div]
  field_simp

/-- The geometric sum avoids dividing by zero at equality. -/
theorem exact_inverse (n : ℕ) :
    (x m he p n)⁻¹ = (m.e / m.d)^n * (active p)⁻¹ +
      (1 - m.e) * ∑ i ∈ range n, (m.e / m.d)^i := by
  induction n with
  | zero => simp [x, afterHits]
  | succ n ih =>
    rw [inverse_step m he p hp, ih, pow_succ, sum_range_succ']
    simp_rw [pow_succ, ← sum_mul]
    ring

/-- When the reset state is relatively easy to observe, the initial
live mass bounds the prefactor of a geometric decay. -/
theorem noise_bound (n : ℕ) :
    x m he p n ≤ (m.d / m.e)^n * active p := by
  induction n with
  | zero => simp [x, afterHits]
  | succ n ih =>
    rw [recursion, pow_succ', mul_assoc (m.d / m.e)]
    have hd := m.retention
    have hx := x_pos m he p hp n
    have hu := sub_pos.mpr m.bounded
    calc
      _ ≤ m.d * x m he p n / m.e :=
        div_le_div_of_nonneg_left (by positivity) he (le_add_of_nonneg_right (by positivity))
      _ = m.d / m.e * x m he p n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

theorem noise_limit (h : m.d < m.e) : Tendsto (x m he p) atTop (𝓝 0) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg m.retention.le he.le)
    ((div_lt_one he).mpr h)
  have hupper := hpow.mul_const (active p)
  rw [zero_mul] at hupper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ (x_pos m he p hp n).le) (noise_bound m he p hp)

/-- At criticality time enters linearly in the reciprocal, not the mass. -/
theorem critical (h : m.d = m.e) (n : ℕ) :
    x m he p n = ((active p)⁻¹ + (1 - m.e) * n)⁻¹ := by
  have hi := exact_inverse m he p hp n
  rw [h, div_self he.ne'] at hi
  simpa using congrArg Inv.inv hi

theorem critical_limit (h : m.d = m.e) : Tendsto (x m he p) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ ↦ (active p)⁻¹ + (1 - m.e) * n) atTop atTop :=
    tendsto_atTop_add_const_left atTop _ ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (sub_pos.mpr m.bounded))
  exact (tendsto_inv_atTop_zero.comp hd).congr' (Eventually.of_forall
    fun n ↦ (critical m he p hp h n).symm)

/-- Above the threshold, the reciprocal contracts exactly toward a
finite fixed point at a rate independent of the initial live mass. -/
theorem inverse_gap (h : m.e < m.d) (n : ℕ) :
    (x m he p n)⁻¹ - (live m)⁻¹ =
      (m.e / m.d)^n * ((active p)⁻¹ - (live m)⁻¹) := by
  induction n with
  | zero => simp [x, afterHits]
  | succ n ih =>
    have hf : m.e / m.d * (live m)⁻¹ + (1 - m.e) = (live m)⁻¹ := by
      have hd := m.retention
      have hn := sub_pos.mpr h
      rw [live, inv_div]
      field_simp
      ring
    rw [inverse_step m he p hp, pow_succ', mul_assoc, ← ih]
    linarith

theorem persistence_limit (h : m.e < m.d) : Tendsto (x m he p) atTop (𝓝 (live m)) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg he.le m.retention.le)
    ((div_lt_one m.retention).mpr h)
  have hi := (hpow.mul_const ((active p)⁻¹ - (live m)⁻¹)).add_const (live m)⁻¹
  rw [zero_mul, zero_add] at hi
  have ht : Tendsto (fun n ↦ (x m he p n)⁻¹) atTop (𝓝 (live m)⁻¹) :=
    hi.congr' (Eventually.of_forall fun n ↦
      (sub_eq_iff_eq_add.mp (inverse_gap m he p hp h n)).symm)
  simpa using ht.inv₀ (inv_ne_zero (live_pos m h).ne')

/-- At the threshold, each extra wrong decision costs less and less,
but the sum along the hit word diverges by harmonic comparison. -/
theorem summable_iff : Summable (x m he p) ↔ m.d < m.e := by
  constructor
  · intro hs
    rcases lt_trichotomy m.d m.e with h | h | h
    · exact h
    · exfalso
      apply lt_irrefl (1 : ℝ)
      apply (Real.summable_one_div_nat_add_rpow (active p)⁻¹ 1).mp
      refine hs.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
      rw [Real.rpow_one, one_div, abs_of_pos (by positivity), critical m he p hp h]
      have hpos := sub_pos.mpr m.bounded
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg m.noise (Nat.cast_nonneg (α := ℝ) n)]
    · have heq := tendsto_nhds_unique (persistence_limit m he p hp h) hs.tendsto_atTop_zero
      exact ((live_pos m h).ne' heq).elim
  · intro h
    have hg := summable_geometric_of_lt_one (div_nonneg m.retention.le he.le)
      ((div_lt_one he).mpr h)
    exact (hg.mul_right (active p)).of_nonneg_of_le (fun n ↦ (x_pos m he p hp n).le)
      (noise_bound m he p hp)

/-- A strict initial preference never flips on this word, even when
the cost of ignoring it vanishes. -/
theorem preference (n : ℕ) :
    risk (afterHits m he p n) false < risk (afterHits m he p n) true ↔
      risk p false < risk p true := by
  have hg := gap_scale m he p n
  rw [← sub_pos, ← sub_pos (a := risk p true), ← mul_pos_iff_of_pos_right hp,
    hg, mul_pos_iff_of_pos_right (x_pos m he p hp n)]

/-- Every nonzero initial decision gap has the same summability threshold. -/
theorem gap_summable_iff (hne : risk p true ≠ risk p false) :
    Summable (fun n ↦ risk (afterHits m he p n) true - risk (afterHits m he p n) false) ↔
      m.d < m.e := by
  rw [← summable_iff m he p hp]
  have hg (n : ℕ) := gap_scale m he p n
  constructor
  · intro h
    apply ((h.mul_right (active p)).mul_left (risk p true - risk p false)⁻¹).congr
    intro n
    rw [hg n, inv_mul_cancel_left₀ (sub_ne_zero.mpr hne)]
  · intro h
    apply ((h.mul_left (risk p true - risk p false)).mul_right (active p)⁻¹).congr
    intro n
    rw [← hg n, mul_inv_cancel_right₀ hp.ne']

/-- Opposite live labels and a common initial reset mass. At every
finite horizon the posterior distance equals both wrong-action gaps,
even when the gap is becoming arbitrarily small. -/
theorem opposite (q : FiniteLaw (Fin 3)) (same : active p = active q)
    (left : p 1 = 0) (right : q 0 = 0) (n : ℕ) :
    totalVariation (afterHits m he p n) (afterHits m he q n) = x m he p n ∧
      risk (afterHits m he p n) true - risk (afterHits m he p n) false = x m he p n ∧
      risk (afterHits m he q n) false - risk (afterHits m he q n) true = x m he p n := by
  have hq : 0 < active q := same ▸ hp
  have hmass : x m he p n = x m he q n := by
    apply inv_injective
    rw [exact_inverse m he p hp, exact_inverse m he q hq, same]
  have gap (s : FiniteLaw (Fin 3)) : risk s true - risk s false = s 0 - s 1 := by
    norm_num [risk, wrong, VariationalDuality.expectation, Fin.sum_univ_three]
  have hl : risk (afterHits m he p n) true - risk (afterHits m he p n) false =
      x m he p n := by
    apply mul_right_cancel₀ hp.ne'
    rw [gap_scale, gap p, left, sub_zero, active, left, add_zero, mul_comm]
  have hr : risk (afterHits m he q n) false - risk (afterHits m he q n) true =
      x m he p n := by
    apply mul_right_cancel₀ hq.ne'
    rw [← neg_sub, neg_mul, gap_scale, gap q, right, zero_sub, neg_mul, neg_neg,
        hmass, active, right, zero_add, mul_comm]
  refine ⟨?_, hl, hr⟩
  rw [gap] at hl
  rw [← neg_sub, gap] at hr
  have lp : active (afterHits m he p n) = x m he p n := rfl
  have lq : active (afterHits m he q n) = x m he p n := hmass.symm
  unfold active at lp lq
  have sp := (afterHits m he p n).sum_one
  have sq := (afterHits m he q n).sum_one
  rw [Fin.sum_univ_three] at sp sq
  rw [totalVariation, Fin.sum_univ_three,
    show afterHits m he p n 0 - afterHits m he q n 0 = x m he p n by linarith,
    show afterHits m he p n 1 - afterHits m he q n 1 = -(x m he p n) by linarith,
    show afterHits m he p n 2 - afterHits m he q n 2 = 0 by linarith,
    abs_neg, abs_of_pos (x_pos m he p hp n), abs_zero]
  ring

end FilterActions.PersistentSignal
