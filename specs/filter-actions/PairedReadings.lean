import AcquisitionLimit

/-!
# Solving sequential sensing exactly at a quarter prior

Accuracy 3/4, fee 1/20. The relevant posteriors have odds 1:9, 1:3,
1:1, or their reflections. Prove that the extreme pair always stops
before eliminating them from the recursion.
-/

namespace FilterActions.Acquisition

open Filter Topology

theorem scale (p c : ℝ) (n : ℕ) (x y t : ℝ) (ht : 0 ≤ t) :
    value p c n (t*x) (t*y) = t * value p c n x y := by
  induction n generalizing x y with
  | zero => exact (mul_min_of_nonneg _ _ ht).symm
  | succ n ih =>
    rw [value, value, mul_min_of_nonneg _ _ ht, mul_min_of_nonneg _ _ ht,
      mul_left_comm p t, mul_left_comm (1-p) t, mul_left_comm (1-p) t,
      mul_left_comm p t, ih, ih]
    congr 1
    ring

namespace Example

noncomputable def risk (n : ℕ) (b : ℝ) : ℝ := value (3/4) (1/20) n (1-b) b

theorem scaled (n : ℕ) (b t : ℝ) (ht : 0 ≤ t) :
    value (3/4) (1/20) n (t*(1-b)) (t*b) = t * risk n b :=
  scale _ _ _ _ _ _ ht

theorem quarter_cap (n : ℕ) : risk n (1/4) ≤ 1/4 :=
  (stop_bound _ _ _ _ _).trans (min_le_right _ _)

theorem fair (n : ℕ) :
    risk (n+1) (1/2) = 1/20 + risk n (1/4) := by
  have h := scaled n (1/4) (1/2) (by norm_num)
  unfold risk
  rw [value]
  norm_num at h ⊢
  rw [symmetry _ _ n (1/8), h]
  have hc := quarter_cap n
  unfold risk at hc
  norm_num at hc
  rw [min_eq_right (by unfold risk; norm_num; linarith)]
  unfold risk
  norm_num
  ring

theorem quarter (n : ℕ) :
    risk (n+1) (1/4) = min (1/4) (1/20 + 5/8 * risk n (1/10) + 3/8 * risk n (1/2)) := by
  have l := scaled n (1/10) (5/8) (by norm_num)
  have r := scaled n (1/2) (3/8) (by norm_num)
  unfold risk at l r ⊢
  rw [value]
  norm_num at l r ⊢
  rw [l, r]

theorem extreme (n : ℕ) (h : 21/100 ≤ risk n (1/4)) :
    risk (n+1) (1/10) = 1/10 := by
  have r := scaled n (1/4) (3/10) (by norm_num)
  have l := value_nonneg (3/4) (1/20) (by constructor <;> norm_num)
    (by norm_num) n (27/40) (1/40) (by norm_num) (by norm_num)
  unfold risk at r h ⊢
  rw [value]
  norm_num at r h ⊢
  rw [r]
  linarith

theorem floor_all (n : ℕ) :
    risk n (1/10) = 1/10 ∧ 21/100 ≤ risk n (1/4) ∧ 26/100 ≤ risk n (1/2) := by
  induction n with
  | zero => norm_num [risk, value]
  | succ n ih =>
    refine ⟨extreme n ih.2.1, ?_, ?_⟩
    · rw [quarter, ih.1]
      exact le_min (by norm_num) (by linarith [ih.2.2])
    · rw [fair]
      linarith [ih.2.1]

theorem price_bounds (v : ℝ) (lo : 21/100 ≤ v) (hi : v ≤ 1/4) :
    21/100 ≤ 1/20 + 1/16 + 3/8 * (1/20 + v) ∧
    1/20 + 1/16 + 3/8 * (1/20 + v) < 1/4 := by
  have h1 : (1:ℝ)/20 + 1/16 + 3/8 * (1/20 + v) = 21/160 + 3/8 * v := by ring
  rw [h1]
  constructor <;> linarith

theorem step (n : ℕ) :
    risk (n+2) (1/4) = 1/20 + 1/16 + 3/8 * (1/20 + risk n (1/4)) := by
  rw [quarter, (floor_all (n+1)).1, fair, show (5:ℝ)/8*(1/10) = 1/16 by norm_num]
  exact min_eq_right (price_bounds _ (floor_all n).2.1 (quarter_cap n)).2.le

theorem paired (q : ℕ → ℝ) (q0 : q 0 = 1/4)
    (rec : ∀ n, q (n+2) = 1/20 + 1/16 + 3/8 * (1/20 + q n)) (n : ℕ) :
    q (2*n) = 21/100 + 1/25 * (3/8)^n := by
  induction n with
  | zero => norm_num [q0]
  | succ n ih =>
    have h : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [h, rec, ih, pow_succ]
    ring

theorem even (n : ℕ) :
    risk (2*n) (1/4) = 21/100 + 1/25 * (3/8)^n :=
  paired (fun k ↦ risk k (1/4)) (by norm_num [risk, value]) step n

theorem odd (n : ℕ) :
    risk (2*n+1) (1/4) = 21/100 + 1/25 * (3/8)^n := by
  apply paired (fun k ↦ risk (k+1) (1/4)) (by norm_num [risk, value]) _ n
  exact fun k ↦ step (k+1)

theorem no_finite_attainment (n : ℕ) : 21/100 < risk n (1/4) := by
  have h := horizon (3/4) (1/20) n (2*n) (by omega) (1-1/4) (1/4)
  change risk (2*n) (1/4) ≤ risk n (1/4) at h
  rw [even] at h
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) h

theorem exact_limit : limitValue (3/4) (1/20) (3/4) (1/4) = 21/100 := by
  have hv := value_tendsto (3/4) (1/20) (by constructor <;> norm_num)
    (by norm_num) (3/4) (1/4) (by norm_num) (by norm_num)
  have ht : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ 2*n by omega) tendsto_id
  have h : Tendsto (fun n ↦ risk (2*n) (1/4)) atTop
      (𝓝 (limitValue (3/4) (1/20) (3/4) (1/4))) := by
    unfold risk
    rw [show (1:ℝ)-1/4 = 3/4 by norm_num]
    exact hv.comp ht
  simp_rw [even] at h
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 3/8 by norm_num) (by norm_num)
  exact tendsto_nhds_unique h (by simpa using
    ((hg.const_mul (1/25 : ℝ)).const_add (21/100 : ℝ)))

end Example
end FilterActions.Acquisition
