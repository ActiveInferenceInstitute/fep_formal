import MarketReach

/-!
# A weight-dependent guarantee below the all-weight fee cutoff

On the invariant interval the absolute exposure is bounded by a fraction
of the exposure at fee one half. Comparing expected entry credits to the
known boundary case gives a sufficient condition that allows arbitrarily
large weights as the fee increases to the cutoff.
-/

namespace FilterActions.MarketCeiling

open FEPComposed FEPComposed.AverageControl FEPComposed.ContinuousGate
open FEPComposed.MarketSensor FEPComposed.MarketHedge
open FEPComposed.NonlinearSensor FEPComposed.NonlinearAverage
open FilterActions.MarketReach
open FilterActions.MarketIdle (entry)

noncomputable section

def factor (f : ℝ) := (cutoff - f)/(cutoff - 1/2)

theorem half_lt : 1/2 < cutoff := by
  unfold cutoff
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 105), Real.sqrt_nonneg 105]

theorem factor_positive (f : ℝ) (hf : f < cutoff) : 0 < factor f :=
  div_pos (sub_pos.mpr hf) (sub_pos.mpr half_lt)

theorem factor_mem (f : ℝ) (hf : 1/2 ≤ f) (hl : f ≤ cutoff) :
    factor f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr half_lt).le,
    (div_le_one (sub_pos.mpr half_lt)).mpr (by linarith)⟩

theorem factor_identity (f : ℝ) : factor f * (cutoff - 1/2) = cutoff - f :=
  div_mul_cancel₀ _ (sub_pos.mpr half_lt).ne'

theorem factor_improves (f : ℝ) (hf : 1/2 < f) : factor f < MarketIdle.factor f := by
  have hc : cutoff < 11/13 := by
    unfold cutoff
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 105), Real.sqrt_nonneg 105]
  apply lt_of_lt_of_le _ (le_max_right 0 ((22 - 26*f)/9))
  rw [factor, div_lt_iff₀ (sub_pos.mpr half_lt)]
  linarith only [mul_pos (sub_pos.mpr hf) (sub_pos.mpr hc)]

/-- On the smaller invariant interval, interpolation between the two
fee endpoints bounds the entire piecewise-linear sizing rule. -/
theorem exposure (f : ℝ) (hf : 1/2 ≤ f) (hl : f ≤ cutoff) (b : State) (hb : b ∈ region) :
    |position f (mass b)| ≤ factor f * |position (1/2) (mass b)| := by
  have he : |2 * mass b - 1| ≤ cutoff :=
    (no_trade cutoff _ (by linarith only [half_lt])).mp (no_exposure cutoff le_rfl b hb)
  obtain ⟨ha,hc⟩ := factor_mem f hf hl
  have hk := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr he)
  rw [position_abs _ _ (by linarith), position_abs _ _ (by norm_num),
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ zero_le_two
  apply max_le (mul_nonneg ha (le_max_left _ _))
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
  linarith only [factor_identity f, hk]

/-- No smaller multiplier can bound absolute sizing throughout the
invariant region. This sharpness concerns the exposure comparison. -/
theorem factor_attained (f : ℝ) (hf : 1/2 ≤ f) (hl : f ≤ cutoff) :
    ∃ b ∈ region, 0 < |position (1/2) (mass b)| ∧
      |position f (mass b)| = factor f * |position (1/2) (mass b)| := by
  let b : State := ⟨fun y ↦ if y then endpoint else 1 - endpoint, by
    intro y
    cases y
    · exact sub_nonneg.mpr endpoint_bounds.2
    · exact le_trans (by norm_num) endpoint_bounds.1, by simp⟩
  have hb : b ∈ region := by
    change endpoint ∈ Set.Icc (1 - endpoint) endpoint
    exact ⟨by linarith only [endpoint_bounds.1], le_rfl⟩
  have hd : |2*mass b - 1| = cutoff := by
    change |2*endpoint - 1| = cutoff
    rw [← cutoff_eq, abs_of_nonneg (by linarith only [half_lt])]
  refine ⟨b, hb, ?_⟩
  rw [position_abs _ _ (by norm_num), position_abs f _ (by linarith), hd,
    max_eq_right (sub_nonneg.mpr half_lt.le), max_eq_right (sub_nonneg.mpr hl),
    ← mul_div_assoc, factor_identity]
  exact ⟨div_pos (sub_pos.mpr half_lt) zero_lt_two, rfl⟩

theorem entry_bound (f w : ℝ) (hf : 1/2 ≤ f) (hl : f ≤ cutoff) (hw : 0 ≤ w)
    (h : w * (factor f)^2 ≤ 16/9) (b : State) (hb : b ∈ region) :
    entry (1/2) (16/9) b ≤ entry f w b := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (exposure f hf hl b hb) 2
  rw [mul_pow, sq_abs, sq_abs] at he
  rw [entry, entry, net_eq _ _ (by norm_num), net_eq _ _ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left he hw,
    mul_le_mul_of_nonneg_right h (sq_nonneg (position (1/2) (mass b)))]

/-- Comparing at fee one half and weight 16/9 cancels the current
entry term. Only the two possible next entries need to be compared. -/
theorem lower_step (f w : ℝ) (hf : 1/2 ≤ f) (hl : f ≤ cutoff) (hw : 0 ≤ w)
    (h : w * (factor f)^2 ≤ 16/9) (b : State) (hb : b ∈ region) (u : Intensity) :
    gain + entry f w b ≤ step (reduced f w) (entry f w) b u := by
  have he : expect plant (entry (1/2) (16/9)) b u ≤ expect plant (entry f w) b u := by
    exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      (entry_bound f w hf hl hw h _ (invariant b hb u y)) ((plant.observation b u).nonneg y)
  have ht := MarketIdle.lower_step (1/2) (16/9) le_rfl (by norm_num)
    (by norm_num [MarketIdle.factor]) b u
  change _ ≤ plant.stage b u + entry (1/2) (16/9) b + expect plant (entry (1/2) (16/9)) b u at ht
  change _ ≤ plant.stage b u + entry f w b + expect plant (entry f w) b u
  linarith only [ht, he]

theorem sufficient (f w : ℝ) (hf : 1/2 ≤ f) (hl : f ≤ cutoff) (hw : 0 ≤ w)
    (h : w * (factor f)^2 ≤ 16/9) : value f w = gain := by
  have h0 : 0 ≤ f := by linarith only [hf]
  obtain ⟨_,_,T⟩ := solved f w h0 hw
  refine le_antisymm (gain_le_limit T _ SensorLimit.center _
    (MarketIdle.myopic_limit f w hf hw _)) ?_
  obtain ⟨v,g,k,_,_,S⟩ := continuous_solution f w h0 hw SensorLimit.center
  let a := entry f w
  let M := reduced f w
  have hc : Continuous (fun b ↦ v b - a b) :=
    v.continuous.sub (continuous_const.mul (residual_lipschitz f h0).continuous)
  obtain ⟨b,hb,hmin⟩ := region_compact.exists_isMinOn ⟨_,center_mem⟩ hc.continuousOn
  have he : expect M a b (k b) + (v b - a b) ≤ expect M v b (k b) := by
    have hcst : ∑ y, M.observation b (k b) y * (v b - a b) = v b - a b := by
      rw [← Finset.sum_mul, (M.observation b (k b)).sum_one, one_mul]
    rw [expect, expect, ← hcst, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ ((M.observation b (k b)).nonneg y)
    have hy : v b - a b ≤ v (M.update b (k b) y) - a (M.update b (k b) y) :=
      hmin (invariant b hb (k b) y)
    linarith only [hy]
  rw [unique_gain T b S]
  have hs : M.stage b (k b) + expect M v b (k b) = g + v b := S.achieves b
  have ht : gain + a b ≤ M.stage b (k b) + expect M a b (k b) :=
    lower_step f w hf hl hw h b hb _
  linarith only [ht, hs, he]

theorem approach (w : ℝ) (hw : 0 ≤ w) :
    ∃ f, 1/2 ≤ f ∧ f < cutoff ∧ value f w = gain := by
  let t := Real.sqrt ((16/9)/(w + 16/9))
  have hu : 0 < w + 16/9 := by positivity
  have ht : 0 < t := by unfold t; positivity
  have hs : t^2 = (16/9)/(w + 16/9) := Real.sq_sqrt (by positivity)
  have ht1 : t ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [hs, one_pow]
    exact (div_le_one hu).mpr (by linarith)
  let f := cutoff - t * (cutoff - 1/2)
  have hd := sub_pos.mpr half_lt
  have hf : 1/2 ≤ f := by
    unfold f
    linarith only [mul_le_mul_of_nonneg_right ht1 hd.le]
  have hl : f < cutoff := sub_lt_self _ (mul_pos ht hd)
  have he : factor f = t := by
    unfold factor f
    rw [sub_sub_cancel, mul_div_cancel_right₀ _ hd.ne']
  refine ⟨f, hf, hl, sufficient f w hf hl.le hw ?_⟩
  rw [he, hs, ← mul_div_assoc, div_le_iff₀ hu]
  linarith

end

end FilterActions.MarketCeiling
