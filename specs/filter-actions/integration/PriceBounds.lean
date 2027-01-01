import ForecastChoice

/-!
# Prices for the variance correction on the binary sensor

The ratio of information cost to expected variance reduction decreases
strictly with displacement. Its values at two attainable endpoints give
sharp conditions for the one-step bounds using the variance correction.
The resulting average-cost guarantees are sufficient conditions.
-/

namespace FilterActions.PriceBounds

open FEPComposed FEPComposed.AverageControl FEPComposed.NonlinearSensor
open FEPComposed.ContinuousGate
open FEPComposed.DiscountedControl (Policy feedback)
open FilterActions.ForecastChoice hiding light_floor push_bound remains_optimal reversal
open Filter
open scoped Topology

noncomputable section

theorem cubic_floor (z : ℝ) (h : z ∈ Set.Ico (0:ℝ) 1) :
    z + z^3/3 ≤ slope z := by
  apply sub_nonneg.mp
  apply from_zero (fun x ↦ slope x - (x + x^3/3))
    (fun x ↦ 1/(1-x^2) - (1+x^2)) (by simp [ForecastChoice.slope]) _ _ z h
  · intro x hx
    have a := hasDerivAt_id' x
    convert (slope_deriv x hx).sub (a.add ((a.pow 3).div_const 3)) using 1
    ring
  intro x hx
  rw [sub_nonneg, le_div_iff₀ (denom x hx)]
  nlinarith [sq_nonneg (x^2)]

theorem quartic_floor (z : ℝ) (h : z ∈ Set.Ico (0:ℝ) 1) :
    z^2/2 + z^4/12 ≤ info z := by
  apply sub_nonneg.mp
  apply from_zero (fun x ↦ info x - (x^2/2 + x^4/12))
    (fun x ↦ slope x - (x + x^3/3)) (by simp [info])
    _ (fun x hx ↦ sub_nonneg.mpr (cubic_floor x hx)) z h
  intro x hx
  have a := hasDerivAt_id' x
  convert (info_deriv x hx).sub (((a.pow 2).div_const 2).add ((a.pow 4).div_const 12)) using 1
  ring

theorem cubic_ceiling (z : ℝ) (h : z ∈ Set.Ico (0:ℝ) 1) :
    (1-z^2) * slope z ≤ z - 2*z^3/3 := by
  apply sub_nonneg.mp
  apply from_zero (fun x ↦ x - 2*x^3/3 - (1-x^2) * slope x)
    (fun x ↦ 2*x * (slope x - x)) (by simp [ForecastChoice.slope]) _ _ z h
  · intro x hx
    have a := hasDerivAt_id' x
    have hp := denom x hx
    convert (a.sub (((a.pow 3).const_mul 2).div_const 3)).sub
      (((a.pow 2).const_sub 1).mul (slope_deriv x hx)) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  exact fun x hx ↦ mul_nonneg (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr (slope_lower x hx))

theorem quartic_ceiling (z : ℝ) (h : z ∈ Set.Ico (0:ℝ) 1) :
    (1-z^2) * info z ≤ z^2/2 - 5*z^4/12 := by
  apply sub_nonneg.mp
  apply from_zero (fun x ↦ x^2/2 - 5*x^4/12 - (1-x^2) * info x)
    (fun x ↦ x - 5*x^3/3 + 2*x * info x - (1-x^2)*slope x) (by simp [info]) _ _ z h
  · intro x hx
    have a := hasDerivAt_id' x
    convert (((a.pow 2).div_const 2).sub (((a.pow 4).const_mul 5).div_const 12)).sub
      (((a.pow 2).const_sub 1).mul (info_deriv x hx)) using 1
    simp only [Pi.pow_apply]
    ring
  intro x hx
  linarith only [cubic_ceiling x hx, mul_le_mul_of_nonneg_left (info_lower x hx) hx.1]

/-- Meaningful only for strictly positive displacements below one. -/
def price (z : ℝ) : ℝ := 16/9 * ((1-z^2) * info z / z^2)

theorem price_deriv (z : ℝ) (h : z ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt price (16/9 * (((1-z^2)*z*slope z - 2*info z) / z^3)) z := by
  have hp := h.1
  have a := (hasDerivAt_id' z).pow 2
  convert ((((a.const_sub 1).mul (info_deriv z ⟨hp.le,h.2⟩)).div a
    (show z^2 ≠ 0 by positivity)).const_mul (16/9)) using 1 <;> try rfl
  simp only [Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

theorem price_decreases : StrictAntiOn price (Set.Ioo (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun x hx ↦ (price_deriv x hx).continuousAt.continuousWithinAt)
  intro x hx
  have hu : x ∈ Set.Ioo (0:ℝ) 1 := interior_subset hx
  have ht : x ∈ Set.Ico (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
  have hp := hu.1
  rw [(price_deriv x hu).deriv]
  apply mul_neg_of_pos_of_neg (by norm_num)
  apply div_neg_of_neg_of_pos _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (cubic_ceiling x ht) hp.le, info_lower x ht,
    show 0 < x^4 by positivity]

theorem endpoint_prices :
    41/50 ≤ price (3/10) ∧ price (3/10) < price (1/10) ∧ price (1/10) ≤ 119/135 := by
  refine ⟨?_, price_decreases (by norm_num) (by norm_num) (by norm_num), ?_⟩
  · unfold price
    have ht := quartic_floor (3/10) (by norm_num)
    norm_num at ht ⊢
    linarith only [ht]
  · unfold price
    have ht := quartic_ceiling (1/10) (by norm_num)
    norm_num at ht ⊢
    linarith only [ht]

/-- Positive reduction in expected variance relative to a balanced
prediction. The same factor multiplies the price difference in the gap. -/
def reduction (z : ℝ) := 9/16 * (z^2/(1-z^2))

theorem reduction_pos (z : ℝ) (h : z ∈ Set.Ioo (0:ℝ) 1) :
    0 < reduction z :=
  mul_pos (by norm_num) (div_pos (pow_pos h.1 _) (denom z ⟨h.1.le,h.2⟩))

theorem price_identity (w : ℝ) (b : State) (u : Intensity) :
    let z := |signal b u - 1/2|
    step (charged w) (relative w) b u =
      baseline w + relative w b + (price z - w) * reduction z := by
  dsimp only
  rw [charge_identity]
  generalize hz : |signal b u - 1/2| = z
  have h : z ∈ Set.Ico (0:ℝ) 1 :=
    ⟨hz ▸ abs_nonneg _, by linarith only [hz, deviation b u]⟩
  rcases h.1.eq_or_lt with hz'|hz'
  · rw [← hz']
    simp [reduction, info]
  have hp := denom z h
  unfold price reduction
  field_simp

theorem floor_iff (w : ℝ) :
    (∀ (b : State) (u : Intensity),
      baseline w + relative w b ≤ step (charged w) (relative w) b u) ↔ w ≤ price (3/10) := by
  constructor
  · intro hf
    let b : State := ⟨fun x ↦ if x then 0 else 1,
      fun x ↦ by cases x <;> norm_num, by norm_num⟩
    let u : Intensity := ⟨0, le_rfl, zero_le_one⟩
    have hu : |signal b u - 1/2| = 3/10 := by norm_num [signal, b, u]
    have he := hf b u
    rw [price_identity, hu] at he
    have hv : 0 ≤ (price (3/10) - w) * reduction (3/10) := by linarith only [he]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hv (reduction_pos _ (by norm_num)))
  intro hw b u
  rw [price_identity]
  apply le_add_of_nonneg_right
  rcases (abs_nonneg (signal b u - 1/2)).eq_or_lt with hz|hz
  · rw [← hz]
    simp [reduction]
  have hu : |signal b u - 1/2| ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨hz, by linarith only [deviation b u]⟩
  exact mul_nonneg (sub_nonneg.mpr (hw.trans
    (price_decreases.antitoneOn hu (by norm_num) (deviation b u)))) (reduction_pos _ hu).le

theorem light_floor (w : ℝ) (hw : w ≤ 41/50) (b : State) (u : Intensity) :
    baseline w + relative w b ≤ step (charged w) (relative w) b u :=
  (floor_iff w).mpr (hw.trans endpoint_prices.1) b u

theorem push_reduction (b : State) : 1/176 ≤ reduction |signal b (push b) - 1/2| := by
  have ht := push_far b
  have hp := denom |signal b (push b) - 1/2| ⟨abs_nonneg _, by linarith only [deviation b (push b)]⟩
  unfold reduction
  rw [← mul_div_assoc, le_div_iff₀ hp]
  nlinarith only [ht]

/-- For prices above the upper endpoint the largest one-step residual
of the push rule with the variance correction occurs at the uniform prior. -/
def margin (w : ℝ) := (w - price (1/10)) / 176

theorem push_ceiling (w : ℝ) (hw : price (1/10) ≤ w) (b : State) :
    step (charged w) (relative w) b (push b) ≤ baseline w - margin w + relative w b := by
  have ht := push_far b
  have hu : |signal b (push b) - 1/2| ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by linarith only [ht], by linarith only [deviation b (push b)]⟩
  have hm := price_decreases.antitoneOn (by norm_num) hu ht
  have he := mul_le_mul (sub_le_sub_left hm w) (push_reduction b) (by norm_num)
    (sub_nonneg.mpr (hm.trans hw))
  rw [price_identity, margin]
  linarith only [he]

theorem center_margin (w : ℝ) :
    step (charged w) (relative w) SensorLimit.center (push SensorLimit.center) =
      baseline w - margin w + relative w SensorLimit.center := by
  have he : |signal SensorLimit.center (push SensorLimit.center) - 1/2| = 1/10 := by
    norm_num [signal, push, SensorLimit.center]
  rw [price_identity, he]
  unfold margin reduction
  ring

/-- For a proposed nonnegative margin this test is necessary and
sufficient for a bound uniform over all priors. -/
theorem push_iff (w r : ℝ) (hr : 0 ≤ r) :
    (∀ b : State, step (charged w) (relative w) b (push b) ≤
      baseline w - r + relative w b) ↔ r ≤ margin w := by
  constructor
  · intro h
    have he := h SensorLimit.center
    rw [center_margin] at he
    linarith only [he]
  intro h b
  have hw : price (1/10) ≤ w := by unfold margin at h; linarith only [h,hr]
  exact (push_ceiling w hw b).trans (add_le_add_left (sub_le_sub_left h _) _)

theorem sharp_bound (w : ℝ) (hw : price (1/10) ≤ w) (n : ℕ) (b : State) :
    total (charged w) (feedback push) n b ≤ n*(baseline w - margin w) + relative w b := by
  have hv (c : State) : 0 ≤ relative w c :=
    mul_nonneg (by linarith only [hw,endpoint_prices.1,endpoint_prices.2.1]) (var_bounds c).1
  simpa only [sub_zero] using upper (charged w) (baseline w - margin w) 0 (relative w)
    hv (feedback push) (fun _ c ↦ push_ceiling w hw c) n b

theorem push_bound (w : ℝ) (hw : 8/9 ≤ w) (n : ℕ) (b : State) :
    total (charged w) (feedback push) n b ≤ n*(baseline w - 1/40000) + relative w b := by
  have hp := endpoint_prices.2.2
  have hm : 1/40000 ≤ margin w := by unfold margin; linarith only [hw,hp]
  apply (sharp_bound w (by linarith only [hw,hp]) n b).trans
  exact add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hm _) (Nat.cast_nonneg n)) _

theorem remains_optimal (w : ℝ) (hw : 0 ≤ w) (hl : w ≤ price (3/10))
    (b : State) (r : ℝ) (hr : r < baseline w) :
    ∀ᶠ n : ℕ in atTop, ∀ π : Policy State Intensity Bool, r < average (charged w) π b n :=
  AverageControl.eventually_lower (charged w) (baseline w) (w*(1/4)) (relative w)
    (fun c ↦ mul_le_mul_of_nonneg_left (var_bounds c).2 hw) ((floor_iff w).mpr hl) b r hr

theorem reversal (w : ℝ) (hw : price (1/10) < w) (b : State) (r : ℝ) (hr : r < margin w) :
    ∀ᶠ n : ℕ in atTop, average (charged w) (feedback push) b n + r <
      average (charged w) (feedback myopic) b n := by
  have hw' : 0 ≤ w := by linarith only [hw, endpoint_prices.1, endpoint_prices.2.1]
  have ha := (original_limit w hw' b).sub
    (affine_limit (baseline w - margin w) (relative w b))
  filter_upwards [ha.eventually (lt_mem_nhds
    (show r < baseline w - (baseline w - margin w) by linarith only [hr]))] with n hn
  have hk := div_le_div_of_nonneg_right (sharp_bound w hw.le n b) (Nat.cast_nonneg n)
  unfold average at *
  linarith only [hn,hk]

/-- A second potential uses how the current displacement controls the
expected distance of the next posterior from the central interval.
It still certifies pushing when the variance correction alone cannot. -/
def corrected (w : ℝ) (b : State) := relative w b + (1/4 - band b) / 175

theorem push_band (b : State) :
    band b = max 0 (5/2 * |signal b (push b) - 1/2| - 1/2) := by
  unfold band push signal
  congr 1
  split <;> simp only
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- The two quartics come from the two pieces of the band distance.
Squares at nearby rational points give nonnegative polynomial bounds
on both pieces without numerical optimization in the proof. -/
theorem polynomial_bound (z : ℝ) (hz : 1/10 ≤ z) :
    (1/2 - 106/125 * 9/16) * z^2 - 5*z^4/12 +
      (1-z^2) * ((max 0 (5/2*z - 1/2) - 3/8*z)/175) ≤ -(1/400000) := by
  have hp : 0 ≤ 5/12*z^2 + 467/4200*z - 1/100 := by
    linarith only [sq_nonneg z,hz]
  have hq : 0 ≤ 5/12*z^2 + 3529/16800*z - 1/100 := by
    linarith only [sq_nonneg z,hz]
  rcases le_total (5/2*z - 1/2) 0 with h|h
  · rw [max_eq_left h]
    linarith only [mul_nonneg (sq_nonneg (z - 17/125)) hp,
      sq_nonneg (z - 137/1000), sq_nonneg (z - 139/1000)]
  rw [max_eq_right h]
  linarith only [mul_nonneg (sq_nonneg (z - 19/80)) hq,
    sq_nonneg (z - 237/1000), sq_nonneg (z - 239/1000)]

theorem corrected_gap (w z : ℝ) (hw : 106/125 ≤ w) (hz : z ∈ Set.Icc (1/10:ℝ) (3/10)) :
    info z - (w*9/16)*(z^2/(1-z^2)) + (max 0 (5/2*z - 1/2) - 3/8*z)/175 ≤
      -(1/400000) := by
  have ht : z ∈ Set.Ico (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hd := denom z ht
  rw [← mul_le_mul_iff_right₀ hd, mul_add, mul_sub, mul_left_comm (1-z^2) (w*9/16),
    mul_div_cancel₀ _ hd.ne']
  linarith only [quartic_ceiling z ht, polynomial_bound z hz.1,
    mul_le_mul_of_nonneg_right hw (sq_nonneg z), sq_nonneg z]

theorem corrected_step (w : ℝ) (b : State) (u : Intensity) :
    step (charged w) (corrected w) b u =
      step (charged w) (relative w) b u + (1/4 - 3/8 * |signal b u - 1/2|) / 175 := by
  rw [step, step, ← NonlinearAverage.expected_band, add_assoc]
  congr 1
  change expect NonlinearAverage.plant (corrected w) b u =
    expect NonlinearAverage.plant (relative w) b u + _
  unfold expect corrected
  simp only [mul_add, ← mul_div_assoc, mul_sub, Finset.sum_add_distrib,
    ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, FEP.FiniteLaw.sum_one, one_mul]

def corrected_margin (w : ℝ) := 1/400000 + (w - 106/125)/176

theorem corrected_ceiling (w : ℝ) (hw : 106/125 ≤ w) (b : State) :
    step (charged w) (corrected w) b (push b) ≤
      baseline w - corrected_margin w + corrected w b := by
  have hz : |signal b (push b) - 1/2| ∈ Set.Icc (1/10:ℝ) (3/10) :=
    ⟨push_far b, deviation b (push b)⟩
  have ht := mul_le_mul_of_nonneg_left (push_reduction b) (sub_nonneg.mpr hw)
  unfold reduction at ht
  rw [corrected_step, charge_identity, corrected, push_band, corrected_margin]
  linarith only [corrected_gap (106/125) _ le_rfl hz, ht]

theorem corrected_bound (w : ℝ) (hw : 106/125 ≤ w) (n : ℕ) (b : State) :
    total (charged w) (feedback push) n b ≤
      n*(baseline w - corrected_margin w) + corrected w b := by
  have hv (c : State) : 0 ≤ corrected w c :=
    add_nonneg (mul_nonneg (by linarith only [hw]) (var_bounds c).1)
      (div_nonneg (sub_nonneg.mpr (NonlinearAverage.band_bounds c).2) (by norm_num))
  simpa only [sub_zero] using upper (charged w) (baseline w - corrected_margin w)
    0 (corrected w) hv (feedback push) (fun _ c ↦ corrected_ceiling w hw c) n b

theorem corrected_reversal (w : ℝ) (hw : 106/125 ≤ w) (b : State)
    (r : ℝ) (hr : r < corrected_margin w) :
    ∀ᶠ n : ℕ in atTop, average (charged w) (feedback push) b n + r <
      average (charged w) (feedback myopic) b n := by
  have ha := (original_limit w (by linarith only [hw]) b).sub
    (affine_limit (baseline w - corrected_margin w) (corrected w b))
  filter_upwards [ha.eventually (lt_mem_nhds
    (show r < baseline w - (baseline w - corrected_margin w) by linarith only [hr]))] with n hn
  have hk := div_le_div_of_nonneg_right (corrected_bound w hw n b) (Nat.cast_nonneg n)
  unfold average at *
  linarith only [hn,hk]

/-- A concrete separation of the two certificates. At this price
the pure variance correction cannot prove even a non-strict uniform
push improvement, although pushing beats the original rule eventually. -/
theorem separation (b : State) :
    ¬(∀ x : State, step (charged (106/125)) (relative (106/125)) x (push x) ≤
        baseline (106/125) - 0 + relative (106/125) x) ∧
    ∀ᶠ n : ℕ in atTop, average (charged (106/125)) (feedback push) b n + 1/500000 <
      average (charged (106/125)) (feedback myopic) b n := by
  constructor
  · rw [push_iff _ _ le_rfl, not_le, margin, price]
    have ht := quartic_floor (1/10) (by norm_num)
    norm_num at ht ⊢
    linarith only [ht]
  exact corrected_reversal _ le_rfl _ _ (by norm_num [corrected_margin])

end

end FilterActions.PriceBounds
