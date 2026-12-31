import MemoryLimit

/-!
# Conditioning on every hit versus averaging over all records

The cost of choosing the worse of two actions is the absolute difference
of their posterior risks. The sensor treats both live labels alike on
hits and on misses. Averaging includes the probability of each branch.
-/

namespace FilterActions.PersistentSignal

open FEP FEP.TemporalInference FEP.VariationalDuality Finset

variable (m : Model) (he : 0 < m.e)

noncomputable def excess (p : FiniteLaw (Fin 3)) : ℝ := |risk p true - risk p false|

theorem conditional_summable (p : FiniteLaw (Fin 3)) (hp : 0 < active p)
    (hne : risk p true ≠ risk p false) :
    Summable (fun n ↦ excess (afterHits m he p n)) ↔ m.d < m.e := by
  exact summable_abs_iff.trans (gap_summable_iff m he p hp hne)

include he in
theorem possible_symbol (p : FiniteLaw (Fin 3)) (y : Bool) :
    0 < forwardEvidence p (reset m) (sensor m) y := by
  cases y
  · let q := (reset m).predictive p
    have h : 1 / 2 ≤ forwardEvidence p (reset m) (sensor m) false := by
      calc
        _ = ∑ i, q i * (1 / 2) := by rw [← sum_mul, q.sum_one, one_mul]
        _ ≤ ∑ i, q i * sensor m i false := by
          apply sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (q.nonneg i)
          have hb := m.bounded
          simp [sensor]
          split_ifs <;> linarith
    linarith
  · exact possible m he p

noncomputable def observe (p : FiniteLaw (Fin 3)) (y : Bool) : FiniteLaw (Fin 3) :=
  forwardFilter p (reset m) (sensor m) y (possible_symbol m he p y)

/-- For either reading the predictive probability cancels the denominator
and the identical likelihood of both live labels factors out. -/
theorem weighted_step (p : FiniteLaw (Fin 3)) (y : Bool) :
    forwardEvidence p (reset m) (sensor m) y * excess (observe m he p y) =
      m.d / 2 * excess p := by
  let q := observe m he p y
  let z := forwardEvidence p (reset m) (sensor m) y
  have cell (i : Fin 3) (hi : i ≠ 2) : z * q i = m.d / 2 * p i := by
    have h : q i * z = (reset m).predictive p i * sensor m i y :=
      forwardFilter_reconstruction p (reset m) (sensor m) y (possible_symbol m he p y) i
    rw [mul_comm, h, predicted]
    cases y <;> norm_num [hi, sensor] <;> ring
  have gap (s : FiniteLaw (Fin 3)) : excess s = |s 0 - s 1| := by
    norm_num [excess, risk, wrong, expectation, Fin.sum_univ_three]
  rw [gap, gap]
  change z * |q 0 - q 1| = _
  calc
    _ = |z * (q 0 - q 1)| := by rw [abs_mul, abs_of_pos (possible_symbol m he p y)]
    _ = _ := by
      rw [mul_sub, cell 0 (by decide), cell 1 (by decide), ← mul_sub, abs_mul,
        abs_of_pos (half_pos m.retention)]

noncomputable def wordMass (p : FiniteLaw (Fin 3)) (n : ℕ) : ℝ :=
  ∏ i ∈ range n, (hit m).evidence (afterHits m he p i)

theorem weighted_hits (p : FiniteLaw (Fin 3)) (n : ℕ) :
    wordMass m he p n * excess (afterHits m he p n) = (m.d / 2)^n * excess p := by
  induction n with
  | zero => simp [wordMass, afterHits]
  | succ n ih =>
    have hw : wordMass m he p (n+1) =
        wordMass m he p n * (hit m).evidence (afterHits m he p n) := prod_range_succ _ _
    have hs : (hit m).evidence (afterHits m he p n) * excess (afterHits m he p (n+1)) =
        m.d / 2 * excess (afterHits m he p n) := weighted_step m he _ true
    rw [hw, mul_assoc, hs, mul_left_comm, ih, pow_succ', mul_assoc]

/-- Conditional expectation over the full binary observation tree.
The argument n is the number of readings before scoring the action. -/
noncomputable def meanExcess (p : FiniteLaw (Fin 3)) : ℕ → ℝ
  | 0 => excess p
  | n + 1 => ∑ y : Bool, forwardEvidence p (reset m) (sensor m) y *
      meanExcess (observe m he p y) n

theorem mean_excess (p : FiniteLaw (Fin 3)) (n : ℕ) :
    meanExcess m he p n = m.d^n * excess p := by
  induction n generalizing p with
  | zero => simp [meanExcess]
  | succ n ih =>
    rw [meanExcess]
    simp_rw [ih, mul_left_comm (forwardEvidence _ _ _ _), weighted_step]
    rw [Fintype.sum_bool, pow_succ]
    ring

/-- Unlike the unweighted all-hit sum, the unconditional sum is always
finite. The decision before the first reading is included. -/
theorem expected_total (p : FiniteLaw (Fin 3)) :
    HasSum (meanExcess m he p) (excess p / (1 - m.d)) := by
  have h := (hasSum_geometric_of_lt_one m.retention.le m.mixing).mul_right (excess p)
  rw [div_eq_inv_mul]
  exact h.congr_fun (fun n ↦ mean_excess m he p n)

end FilterActions.PersistentSignal
