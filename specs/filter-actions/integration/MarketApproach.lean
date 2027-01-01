import MarketProbe
import MarketLight

/-!
# Contact with the original control cost as the fee approaches one half

Small displacements inherit a lower bound from the zero-fee problem.
For larger displacements a change in position size controls the extra
benefit relative to the half-fee problem. The squared fee difference
cancels against the change of benchmark. This leaves a quadratic bound
on the distance to the limiting weight threshold from below.
-/

namespace FilterActions.MarketApproach

open FEPComposed FEPComposed.AverageControl FEPComposed.ContinuousGate
open FEPComposed.MarketSensor FEPComposed.MarketHedge
open FEPComposed.NonlinearSensor FEPComposed.NonlinearAverage
open FEPComposed.NonlinearFeedback (radius radius_nonneg)
open FilterActions.MarketIdle (entry entry_nonpos position_half rate lower_spread)
open FilterActions.MarketLight (target increase expected_increment)

noncomputable section

theorem zero_entry (w : ℝ) (b : State) (u : Intensity) :
    expect plant (entry 0 w) b u =
      w * (3/16 - PriceBounds.reduction (radius b u) - 1/4) := by
  have he : expect plant (entry 0 w) b u =
      w * (expect plant ForecastChoice.variance b u - 1/4) := by
    have hc : ∑ y, plant.observation b u y * (1/4) = 1/4 := by
      rw [← Finset.sum_mul, (plant.observation b u).sum_one, one_mul]
    rw [expect, expect, ← hc, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [entry, net_zero, ← mul_sub, mul_left_comm]
    rfl
  rw [he, ForecastChoice.next_variance]
  rfl

theorem small_info (w r : ℝ) (hr : r ∈ Set.Ico (0:ℝ) 1)
    (hs : r^2 ≤ 1-9*w/8) : w * PriceBounds.reduction r ≤ ForecastChoice.info r := by
  apply le_trans _ (ForecastChoice.info_lower _ hr)
  rw [PriceBounds.reduction, ← mul_assoc, ← mul_div_assoc,
    div_le_iff₀ (ForecastChoice.denom r hr)]
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg r)]

theorem small_floor (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) (b : State) (u : Intensity)
    (hs : (radius b u)^2 ≤ 1-9*w/8) :
    target f w + entry f w b ≤ step (reduced f w) (entry f w) b u := by
  have hr : radius b u ∈ Set.Ico (0:ℝ) 1 :=
    ⟨radius_nonneg b u, lt_of_le_of_lt (ForecastChoice.deviation b u) (by norm_num)⟩
  have he : expect plant (entry f w) b u =
      expect plant (entry 0 w) b u + expect plant (increase 0 f w) b u := by
    rw [expect, expect, expect, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    unfold entry increase
    ring
  change _ ≤ plant.stage b u + entry f w b + expect plant (entry f w) b u
  rw [target, he, zero_entry, ForecastChoice.stage_info]
  change _ ≤ gain + ForecastChoice.info (radius b u) + entry f w b + _
  linarith only [small_info w _ hr hs, expected_increment 0 f w le_rfl hf hw b u]

/-- Lowering the fee by d can increase absolute position size by at
most d/2. At fee one half the starting size is exactly the band distance. -/
theorem position_change (f : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (b : State) :
    |position f (mass b)| ≤ band b + (1/2-f)/2 := by
  have ht := position_fee_lipschitz f (1/2) (mass b) hf (by norm_num)
  rw [abs_of_nonpos (sub_nonpos.mpr hcap)] at ht
  have h := abs_sub_abs_le_abs_sub (position f (mass b)) (position (1/2) (mass b))
  rw [position_half] at h
  linarith only [ht,h]

theorem point_floor (f w : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (hw : 0 ≤ w) (b : State) :
    entry (1/2) w b - w*((1/2-f)*band b + (1/4-f/2)^2) ≤ entry f w b := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) (position_change f hf hcap b) 2
  rw [sq_abs] at ht
  rw [MarketIdle.half_entry, entry, net_eq _ _ hf]
  linarith only [mul_le_mul_of_nonneg_left ht hw]

theorem expectation_floor (f w : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (hw : 0 ≤ w)
    (b : State) (u : Intensity) :
    expect plant (entry (1/2) w) b u -
      w*((1/2-f)*(3/8*radius b u) + (1/4-f/2)^2) ≤ expect plant (entry f w) b u := by
  have hc : ∑ y, plant.observation b u y * (1/4-f/2)^2 = (1/4-f/2)^2 := by
    rw [← Finset.sum_mul, (plant.observation b u).sum_one, one_mul]
  rw [radius, ← expected_band, ← hc, expect, expect, expect, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro y _
  apply le_trans _ (mul_le_mul_of_nonneg_left (point_floor f w hf hcap hw _)
    ((plant.observation b u).nonneg y))
  exact le_of_eq (by ring)

theorem large_rate (f w r : ℝ) (hcap : f ≤ 1/2) (hr : 0 ≤ r)
    (hq : w + 128/81*(1/2-f)^2 ≤ 8/9) (hs : 1-9*w/8 ≤ r^2) :
    w*((1/2-f)*(3/8*r)) ≤ rate (1/2) w * r^2 := by
  have hp : w ≤ 8/9 := by linarith only [hq, sq_nonneg (1/2-f)]
  have hd : 1/2-f ≤ 3/4*r := by
    have hx : (1/2-f)^2 ≤ (3/4*r)^2 := by linarith only [hq, hs]
    exact (le_abs_self _).trans ((sq_le_sq.mp hx).trans_eq
      (abs_of_nonneg (mul_nonneg (by norm_num) hr)))
  have h₁ := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (sub_nonneg.mpr hcap) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/8) hr))
  have h₂ := mul_le_mul_of_nonneg_right hd hr
  have h₃ : 1/4 ≤ rate (1/2) w := by
    norm_num [rate, MarketIdle.factor]
    linarith only [hp]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (sq_nonneg r)]

theorem large_floor (f w : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (hw : 0 ≤ w)
    (hq : w + 128/81*(1/2-f)^2 ≤ 8/9) (b : State) (u : Intensity)
    (hs : 1-9*w/8 ≤ (radius b u)^2) :
    target f w + entry f w b ≤ step (reduced f w) (entry f w) b u := by
  have he := lower_spread (1/2) w le_rfl hw b u
  change _ ≤ plant.stage b u + entry (1/2) w b + expect plant (entry (1/2) w) b u at he
  change _ ≤ plant.stage b u + entry f w b + expect plant (entry f w) b u
  unfold target
  linarith only [he, expectation_floor f w hf hcap hw b u,
    large_rate f w _ hcap (radius_nonneg b u) hq hs]

theorem quadratic (f w : ℝ) (hf : 0 ≤ f) (hcap : f ≤ 1/2) (hw : 0 ≤ w)
    (hq : w + 128/81*(1/2-f)^2 ≤ 8/9) : value f w = target f w := by
  apply le_antisymm (MarketLight.ceiling f w hf hcap hw)
  apply MarketComparative.compare hf hw (entry f w) (entry_nonpos f w hf hw)
  intro b u
  rcases le_total ((radius b u)^2) (1-9*w/8) with h|h
  · exact small_floor f w hf hw b u h
  exact large_floor f w hf hcap hw hq b u h

theorem neighborhood (w : ℝ) (hw : 0 ≤ w) (hl : w < 8/9)
    (f : ℝ) (hf : 9*w/16 ≤ f) (hcap : f ≤ 1/2) :
    value f w = gain - w*(1/4-f/2)^2 := by
  have hp : 0 ≤ f := by linarith
  apply quadratic f w hp hcap hw
  have hs : (1/2-f)^2 ≤ (1/2-f)/2 := by nlinarith only [hp,hcap]
  linarith only [hs, hf, hl]

theorem contact (w : ℝ) (hw : 0 ≤ w) (hl : w < 8/9) :
    ∃ f ∈ Set.Ico (0:ℝ) (1/2), value f w = gain - w*(1/4-f/2)^2 := by
  have hp : 9*w/16 < 1/2 := by linarith only [hl]
  exact ⟨9*w/16, ⟨by positivity,hp⟩, neighborhood w hw hl _ le_rfl hp.le⟩

/-- For fees strictly below one half, a weight is attainable at the
original control cost for some fee exactly when the weight is below 8/9. -/
theorem contact_iff (w : ℝ) (hw : 0 ≤ w) :
    (∃ f ∈ Set.Ico (0:ℝ) (1/2), value f w = target f w) ↔ w < 8/9 := by
  constructor
  · rintro ⟨f,⟨hf,hl⟩,he⟩
    exact lt_of_not_ge fun hp ↦ (MarketProbe.strict_light f w hf hl hp).ne he
  exact contact w hw

end

end FilterActions.MarketApproach
