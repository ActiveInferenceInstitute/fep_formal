module
public import FepSketches.compositions.nonlinear_sensor

@[expose] public section

/-!
# Discount-independent stability of the noisy binary filter

The exact report interval bounds the slope of the binary entropy. A
monotone coupling of the two posterior laws controls future costs for
every Lipschitz continuation. Both estimates hold for each common action.
-/

namespace FEPComposed.SensorStability

open FEPComposed.BeliefPOMDP FEPComposed.NonlinearSensor FEPComposed.ContinuousGate
open scoped NNReal

noncomputable section

theorem belief_dist (b c : Belief Bool) : dist b c = |b.val true - c.val true| := by
  change dist b.val c.val = _
  apply le_antisymm
  · apply (dist_pi_le_iff (abs_nonneg _)).mpr
    intro i
    rw [Real.dist_eq]
    cases i with
    | true => exact le_rfl
    | false =>
      change |law b false - law c false| ≤ |law b true - law c true|
      rw [false_mass, false_mass, sub_sub_sub_cancel_left, abs_sub_comm]
  · rw [← Real.dist_eq]
    exact dist_le_pi_dist b.val c.val true

def L : ℝ≥0 := ⟨Real.log (13/7) / 5, by
  exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)⟩

theorem entropy_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.negMulLog y - Real.negMulLog x ≤ (x-y)*(1+Real.log x) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rw [Real.log_div hx.ne' hy.ne', mul_sub y (x/y), mul_div_cancel₀ _ hy.ne'] at h
  unfold Real.negMulLog
  linarith only [h]

theorem log_odds {x : ℝ} (hx : x ∈ Set.Icc (7/20:ℝ) (13/20)) :
    |Real.log x - Real.log (1-x)| ≤ Real.log (13/7) := by
  obtain ⟨hl, hh⟩ := hx
  rw [show (13/7:ℝ) = (13/20)/(7/20) by norm_num,
    Real.log_div (by norm_num) (by norm_num), abs_sub_le_iff]
  exact ⟨sub_le_sub (Real.log_le_log (by linarith) hh)
    (Real.log_le_log (by norm_num) (by linarith)),
    sub_le_sub (Real.log_le_log (by linarith) (by linarith))
    (Real.log_le_log (by norm_num) hl)⟩

theorem entropy_slope {x y : ℝ} (hx : x ∈ Set.Icc (7/20:ℝ) (13/20))
    (hy : y ∈ Set.Icc (7/20:ℝ) (13/20)) :
    Real.negMulLog y + Real.negMulLog (1-y) -
      (Real.negMulLog x + Real.negMulLog (1-x)) ≤ |x-y| * Real.log (13/7) := by
  have ha := entropy_tangent (show 0 < x by linarith [hx.1]) (show 0 < y by linarith [hy.1])
  have hb := entropy_tangent (show 0 < 1-x by linarith [hx.2]) (show 0 < 1-y by linarith [hy.2])
  calc
    _ ≤ (x-y)*(Real.log x - Real.log (1-x)) := by linarith only [ha, hb]
    _ ≤ |(x-y)*(Real.log x - Real.log (1-x))| := le_abs_self _
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (log_odds hx) (abs_nonneg _)

theorem response_dist (b c : Belief Bool) (u : Intensity) :
    |response b u - response c u| = dist b c / 5 := by
  have hs : response b u - response c u = (b.val true - c.val true) / 5 := by
    unfold response signal
    ring
  rw [hs, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 5), belief_dist]

variable (β : ℝ) (h0 : 0 ≤ β) (h1 : β < 1)

theorem stage_bound (b c : Belief Bool) (u : Intensity) :
    |(process (system β h0 h1)).stage b u - (process (system β h0 h1)).stage c u| ≤
      (L : ℝ) * dist b c := by
  have ha := entropy_slope (response_bounds b u) (response_bounds c u)
  have hb := entropy_slope (response_bounds c u) (response_bounds b u)
  rw [response_dist] at ha hb
  rw [dist_comm c b] at hb
  rw [stage_formula, stage_formula, abs_sub_le_iff]
  rw [show (L : ℝ) = Real.log (13/7) / 5 by rfl]
  constructor <;> linarith only [ha, hb]

def average (v : Belief Bool → ℝ) (b : Belief Bool) (u : Intensity) : ℝ :=
  ∑ y, (process (system β h0 h1)).observation b u y *
    v ((process (system β h0 h1)).update b u y)

def coordinate (b : Belief Bool) : ℝ := b.val true

theorem average_coordinate (b : Belief Bool) (u : Intensity) :
    average β h0 h1 coordinate b u = signal b u :=
  (posterior_mean (system β h0 h1) b u true).trans (prediction_true β h0 h1 b u)

/-- For ordered priors these three weights transport the first posterior
distribution to the second, moving probability only to the right. -/
theorem coupling (v : Belief Bool → ℝ) (b c : Belief Bool) (u : Intensity) :
    let B := posterior (system β h0 h1) b u
    let C := posterior (system β h0 h1) c u
    average β h0 h1 v c u - average β h0 h1 v b u =
      response b u * (v (C true) - v (B true)) +
      (response c u - response b u) * (v (C true) - v (B false)) +
      (1 - response c u) * (v (C false) - v (B false)) := by
  simp only [average, Fintype.sum_bool, process, report_true, report_false]
  ring

theorem ordered_lipschitz (K : ℝ≥0) (v : Belief Bool → ℝ) (hv : LipschitzWith K v)
    {b c : Belief Bool} (h : b.val true ≤ c.val true) :
    |v c - v b| ≤ (K : ℝ) * (coordinate c - coordinate b) := by
  have ht := hv.dist_le_mul c b
  rw [Real.dist_eq, belief_dist, abs_of_nonneg (sub_nonneg.mpr h)] at ht
  exact ht

theorem ordered_filter (K : ℝ≥0) (v : Belief Bool → ℝ) (hv : LipschitzWith K v)
    {b c : Belief Bool} (h : b.val true ≤ c.val true) (u : Intensity) :
    |average β h0 h1 v c u - average β h0 h1 v b u| ≤ (K : ℝ) * (signal c u - signal b u) := by
  have h₁ := posterior_mono β h0 h1 h u true
  have h₂ := (posterior_order β h0 h1 b u).le.trans h₁
  have h₃ := posterior_mono β h0 h1 h u false
  have h₄ : 0 ≤ response b u := by linarith [(response_bounds b u).1]
  have h₅ : 0 ≤ response c u - response b u := by unfold response signal; linarith
  have h₆ : 0 ≤ 1 - response c u := by linarith [(response_bounds c u).2]
  rw [← average_coordinate β h0 h1, ← average_coordinate β h0 h1, coupling, coupling]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h₄, abs_of_nonneg h₅, abs_of_nonneg h₆]
  have ha := mul_le_mul_of_nonneg_left (ordered_lipschitz K v hv h₁) h₄
  have hb := mul_le_mul_of_nonneg_left (ordered_lipschitz K v hv h₂) h₅
  have hc := mul_le_mul_of_nonneg_left (ordered_lipschitz K v hv h₃) h₆
  exact (add_le_add (add_le_add ha hb) hc).trans_eq (by ring)

theorem signal_dist (b c : Belief Bool) (u : Intensity) :
    |signal b u - signal c u| = 2/5 * dist b c := by
  have hs : signal b u - signal c u = 2/5 * (b.val true - c.val true) := by
    unfold signal
    ring
  rw [hs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2/5), belief_dist]

/-- The report-averaged filter contracts Lipschitz constants by 2/5.
The estimate accounts for the change in report probabilities. -/
theorem filter_bound (K : ℝ≥0) (v : Belief Bool → ℝ) (hv : LipschitzWith K v)
    (b c : Belief Bool) (u : Intensity) :
    |(∑ y, (process (system β h0 h1)).observation b u y *
        v ((process (system β h0 h1)).update b u y)) -
      (∑ y, (process (system β h0 h1)).observation c u y *
        v ((process (system β h0 h1)).update c u y))| ≤ 2/5 * (K:ℝ) * dist b c := by
  change |average β h0 h1 v b u - average β h0 h1 v c u| ≤ _
  have he : 2/5 * (K:ℝ) * dist b c = (K:ℝ) * |signal b u - signal c u| := by
    rw [signal_dist]
    ring
  rw [he]
  rcases le_total (c.val true) (b.val true) with h | h
  · exact (ordered_filter β h0 h1 K v hv h u).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) K.val_nonneg)
  · rw [abs_sub_comm, abs_sub_comm (signal b u)]
    exact (ordered_filter β h0 h1 K v hv h u).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) K.val_nonneg)

theorem coordinate_lipschitz : LipschitzWith 1 coordinate := by
  apply LipschitzWith.of_dist_le_mul
  intro b c
  rw [Real.dist_eq, belief_dist, NNReal.coe_one, one_mul]
  exact le_rfl

/-- The constant is attained by the true-state probability itself. -/
theorem filter_sharp (b c : Belief Bool) (u : Intensity) :
    |average β h0 h1 coordinate b u - average β h0 h1 coordinate c u| = 2/5 * dist b c := by
  rw [average_coordinate, average_coordinate, signal_dist]

end

end FEPComposed.SensorStability
