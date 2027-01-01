import MarketIdle

/-!
# Lower model cost by choosing an off-center prediction

Choose a small fixed distance from a balanced prediction. The two reports
then produce opposite positions, so their expected squared sizes can be
evaluated exactly. A stationary feedback sustains that distance inside
a closed interval containing the uniform prior.
-/

namespace FilterActions.MarketProbe

open FEPComposed FEPComposed.AverageControl FEPComposed.ContinuousGate
open FEPComposed.MarketSensor FEPComposed.MarketHedge
open FEPComposed.NonlinearSensor FEPComposed.NonlinearAverage
open FEPComposed.NonlinearFeedback (radius radius_nonneg)
open FEPComposed.DiscountedControl (feedback)
open FilterActions.MarketIdle (entry attainable invariant entry_nonpos)
open Filter
open scoped Topology

noncomputable section

/-- The two reports place the posterior on opposite sides of the
no-trade interval, allowing a zero position at either boundary. -/
theorem opposite (f p : ℝ) (hf : f ≤ 1/2) (hp : p ∈ Set.Icc (1/5:ℝ) (4/5))
    (hr : (4-2*f)*|p-1/2| ≤ 1-2*f) :
    f ≤ 2 * readout true p - 1 ∧ 2 * readout false p - 1 ≤ -f := by
  have h₁ : 0 < 1 + 2*p := by linarith [hp.1]
  have h₂ : 0 < 3 - 2*p := by linarith [hp.2]
  have hc : 0 ≤ 4-2*f := by linarith
  have ha := (mul_le_mul_of_nonneg_left (le_abs_self (p-1/2)) hc).trans hr
  have hb := (mul_le_mul_of_nonneg_left (neg_le_abs (p-1/2)) hc).trans hr
  simp only [readout, Bool.false_eq_true, ite_true, ite_false]
  constructor
  · rw [le_sub_iff_add_le, ← mul_div_assoc, le_div_iff₀ h₁]
    linarith only [hb]
  rw [sub_le_iff_le_add, ← mul_div_assoc, div_le_iff₀ h₂]
  linarith only [ha]

theorem next_net (f : ℝ) (hf : 0 ≤ f) (hl : f ≤ 1/2) (b : State) (u : Intensity)
    (hr : (4-2*f)*radius b u ≤ 1-2*f) :
    expect plant (residual f) b u =
      -(1/4-f/2)^2 - PriceBounds.reduction (radius b u) := by
  have hp : signal b u ∈ Set.Icc (1/5:ℝ) (4/5) := signal_bounds b u
  obtain ⟨ht,hs⟩ := opposite f (signal b u) hl hp hr
  rw [expect, Fintype.sum_bool]
  simp only [plant, BeliefPOMDP.process, MarketSensor.residual, mass, report_true, report_false, bayes,
    response, net_eq f _ hf, long f _ hf ht, short f _ hf hs, radius, PriceBounds.reduction]
  have hv := ForecastChoice.variance_identity _ hp.1 hp.2
  dsimp only at hv
  have he : (1/4+signal b u/2) * (readout true (signal b u) - 1/2) -
      (1-(1/4+signal b u/2)) * (readout false (signal b u) - 1/2) = 1/4 := by
    simp only [readout, Bool.false_eq_true, ite_true, ite_false]
    linarith only [high _ (show 0 < 1 + 2 * signal b u by linarith [hp.1]),
      low _ (show 0 < 3 - 2 * signal b u by linarith [hp.2])]
  linarith only [hv, congrArg (f * ·) he]

def target (f w r : ℝ) :=
  gain - w * (1/4-f/2)^2 + (ForecastChoice.info r - w * PriceBounds.reduction r)

theorem corrected_step (f w : ℝ) (hf : 0 ≤ f) (hl : f ≤ 1/2) (b : State) (u : Intensity)
    (hr : (4-2*f)*radius b u ≤ 1-2*f) :
    step (reduced f w) (entry f w) b u = target f w (radius b u) + entry f w b := by
  have he : expect plant (entry f w) b u = w * expect plant (residual f) b u := by
    rw [expect, expect, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  change plant.stage b u + entry f w b + expect plant (entry f w) b u = _
  rw [he, next_net f hf hl b u hr, ForecastChoice.stage_info, target, radius]
  ring

def probe (r : ℝ) (b : State) : Intensity := by
  classical
  exact if h : ∃ u : Intensity, radius b u = r then Classical.choose h else myopic b

theorem probe_radius (r : ℝ) (hr : r ≤ 1/10) (b : State) (hb : band b ≤ 5/2*r) :
    radius b (probe r b) = r := by
  rw [probe, dite_eq_left (attainable r hr b hb)]
  exact Classical.choose_spec (attainable r hr b hb)

theorem probe_next (r : ℝ) (hr : r ≤ 1/10) (b : State) (hb : band b ≤ 5/2*r) (y : Bool) :
    band (plant.update b (probe r b) y) ≤ 5/2*r := by
  have ht := invariant b (probe r b) y
  rwa [probe_radius r hr b hb] at ht

theorem probe_bill (f w : ℝ) (hf : 0 ≤ f) (hl : f ≤ 1/2)
    (r : ℝ) (hr : r ≤ 1/10) (hd : (4-2*f)*r ≤ 1-2*f)
    (n : ℕ) (b : State) (hb : band b ≤ 5/2*r) :
    bill (reduced f w) (reduced f w).stage (feedback (probe r)) (entry f w) n [] b =
      n * target f w r + entry f w b := by
  let M := reduced f w
  let π := feedback (Y := Bool) (probe r)
  let gapCost := gap M (target f w r) (entry f w)
  have hzero (k : ℕ) (h : List (State × Intensity × Bool)) (c : State)
      (hc : band c ≤ 5/2*r) : bill M gapCost π 0 k h c = 0 := by
    induction k generalizing h c with
    | zero => rfl
    | succ k ih =>
      have hrad := probe_radius r hr c hc
      have he : gapCost c (π h c) = 0 := by
        have ha := corrected_step f w hf hl c (probe r c) (by rwa [hrad])
        rw [hrad] at ha
        exact sub_eq_zero.mpr ha
      simp only [bill, he, zero_add]
      apply Finset.sum_eq_zero
      exact fun y _ ↦ mul_eq_zero_of_right _
        (ih _ _ (probe_next r hr c hc y))
  rw [telescope _ (target f w r), hzero n [] b hb, add_zero]

theorem probe_limit (f w : ℝ) (hf : 0 ≤ f) (hl : f ≤ 1/2) (hw : 0 ≤ w)
    (r : ℝ) (hr : r ≤ 1/10) (hd : (4-2*f)*r ≤ 1-2*f)
    (b : State) (hb : band b ≤ 5/2*r) :
    Tendsto (average (reduced f w) (feedback (probe r)) b) atTop (𝓝 (target f w r)) := by
  let M := reduced f w
  let π := feedback (Y := Bool) (probe r)
  have he := probe_bill f w hf hl r hr hd
  apply limit_of_bounds M (target f w r) (entry f w b) (entry f w b + w/4) π b
  · intro n
    rw [← he n b hb]
    exact bill_mono M M.stage M.stage π _ 0 (fun _ _ ↦ le_rfl)
      (entry_nonpos f w hf hw) n [] b
  intro n
  have hv (c : State) : -(w/4) ≤ entry f w c := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) (position_bound f _ hf (mass_mem c)) 2
    rw [sq_abs] at ht
    rw [entry, net_eq _ _ hf]
    linarith only [mul_le_mul_of_nonneg_left ht hw]
  have hu := bill_mono M M.stage M.stage π (fun _ ↦ -(w/4)) (entry f w)
    (fun _ _ ↦ le_rfl) hv n [] b
  rw [bill_shift, he n b hb] at hu
  change bill M M.stage π 0 n [] b ≤ _
  linarith only [hu]

theorem probe_upper (f w : ℝ) (hf : 0 ≤ f) (hl : f ≤ 1/2) (hw : 0 ≤ w)
    (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) (1/10)) (hd : (4-2*f)*r ≤ 1-2*f) :
    value f w ≤ target f w r := by
  obtain ⟨_,_,S⟩ := solved f w hf hw
  apply gain_le_limit S _ SensorLimit.center _ (probe_limit f w hf hl hw r hr.2 hd _ _)
  rw [SensorLimit.center_band]
  exact mul_nonneg (by norm_num) hr.1

theorem joint_limit (f w : ℝ) (hf : 0 ≤ f) (hl : f ≤ 1/2) (hw : 0 ≤ w)
    (r : ℝ) (hr : r ≤ 1/10) (hd : (4-2*f)*r ≤ 1-2*f)
    (b : State) (hb : band b ≤ 5/2*r) :
    Tendsto (average (joint f w) (feedback (paired f (probe r))) b)
      atTop (𝓝 (target f w r)) := by
  have ht (n : ℕ) : total (joint f w) (feedback (paired f (probe r))) n b =
      total (reduced f w) (feedback (probe r)) n b :=
    MarketControl.stationary_total plant mass f w (probe r) b n
  unfold average
  simp only [ht]
  exact probe_limit f w hf hl hw r hr hd b hb

/-- At weight 8/9 the quadratic terms cancel, leaving a strictly
positive fourth-order improvement for every positive feasible radius. -/
theorem target_bound (f w r : ℝ) (hr : r ∈ Set.Ico (0:ℝ) 1) :
    target f w r ≤ gain - w*(1/4-f/2)^2 -
      ((9*w/16-1/2)*r^2 + 5*r^4/12)/(1-r^2) := by
  have hp := ForecastChoice.denom r hr
  rw [target, PriceBounds.reduction]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add, mul_sub _ (gain - _), mul_sub _ (ForecastChoice.info _), mul_div_cancel₀ _ hp.ne']
  rw [mul_left_comm (1-r^2) w, mul_left_comm (1-r^2) (9/16), mul_div_cancel₀ _ hp.ne']
  linarith only [PriceBounds.quartic_ceiling r hr]

def small (f : ℝ) := min (1/10) ((1/2-f)/4)

theorem small_spec (f : ℝ) (hf : 0 ≤ f) (hl : f < 1/2) :
    0 < small f ∧ small f ≤ 1/10 ∧ (4-2*f)*small f ≤ 1-2*f := by
  have hp : 0 < small f :=
    lt_min (by norm_num) (div_pos (sub_pos.mpr hl) (by norm_num))
  have hu : small f ≤ (1/2-f)/4 := min_le_right _ _
  exact ⟨hp,min_le_left _ _,by linarith only [mul_nonneg hf hp.le, hu, hl]⟩

theorem strict_light (f w : ℝ) (hf : 0 ≤ f) (hl : f < 1/2) (hw : 8/9 ≤ w) :
    value f w < gain - w*(1/4-f/2)^2 := by
  obtain ⟨hp,hu,hd⟩ := small_spec f hf hl
  have ht : small f ∈ Set.Ico (0:ℝ) 1 := ⟨hp.le, by linarith only [hu]⟩
  apply (probe_upper f w hf hl.le (by linarith) _ ⟨hp.le,hu⟩ hd).trans_lt
  apply (target_bound f w _ ht).trans_lt
  have hx : 0 ≤ 9*w/16-1/2 := by linarith
  exact sub_lt_self _ (div_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg hx (sq_nonneg _)) (by positivity)) (ForecastChoice.denom _ ht))

end

end FilterActions.MarketProbe
