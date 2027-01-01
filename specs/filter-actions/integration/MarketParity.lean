import PriceCutoff

/-!
# When trading fees are small

At zero fees the coupled prediction charge and the optimally sized
round-trip objective differ by a constant. The same stationary pushing
policy still improves on the original sensing rule at small positive
fees, with an explicit certificate that does not require the optimal bias.
-/

namespace FilterActions.MarketParity

open FEPComposed FEPComposed.AverageControl FEPComposed.MarketSensor
open FEPComposed.NonlinearAverage FEPComposed.ContinuousGate
open FEPComposed.DiscountedControl (feedback)
open FilterActions.ForecastChoice (charged baseline push variance var_bounds)

noncomputable section

theorem step_free (w : ℝ) (v : State → ℝ) (b : State) (u : Intensity) :
    step (reduced 0 w) v b u = step (charged w) v b u - w/4 := by
  simp only [step,expect,reduced,MarketControl.reduced,charged,
    MarketHedge.net_zero,variance,mass]
  ring

theorem free_solution (w g : ℝ) (v : State → ℝ) (k : State → Intensity)
    (H : Solution (charged w) g v k) : Solution (reduced 0 w) (g-w/4) v k := by
  refine ⟨H.bounded,?_,?_⟩
  · intro b u
    rw [step_free]
    linarith only [H.optimal b u]
  intro b
  rw [step_free,H.achieves]
  ring

theorem free (w : ℝ) (hw : 0 ≤ w) : value 0 w = PriceCutoff.value w - w/4 := by
  obtain ⟨v,k,H⟩ := PriceCutoff.solved w hw
  obtain ⟨_,_,S⟩ := solved 0 w le_rfl hw
  exact unique_gain S SensorLimit.center (free_solution w _ v k H)

theorem free_phase (w : ℝ) (hw : 0 ≤ w) :
    value 0 w = gain - w/16 ↔ w ≤ PriceCutoff.criticalPrice := by
  rw [free w hw, ← PriceCutoff.phase w hw, baseline]
  constructor <;> intro h <;> linarith only [h]

theorem margin (w f : ℝ) (hw : 1 ≤ w) (hf : f ≤ 1/1000) :
    1/400000 + (w - 106/125)/176 - w*f/2 ≥ 1/3000 := by
  have hwf : 0 ≤ w := by linarith
  have h2 : w * f ≤ w * (1/1000) := mul_le_mul_of_nonneg_left hf hwf
  linarith only [hw,h2]

theorem push_step (f w : ℝ) (hf : 0 ≤ f) (hl : f ≤ 1/1000) (hw : 1 ≤ w) (b : State) :
    step (reduced f w) (PriceBounds.corrected w) b (push b) ≤
      gain - w/16 - 1/3000 + PriceBounds.corrected w b := by
  have hz : 0 ≤ w := by linarith
  have h := PriceBounds.corrected_ceiling w (by linarith only [hw]) b
  have he := step_free w (PriceBounds.corrected w) b (push b)
  have hd := MarketHedge.net_fee_lipschitz f 0 _ hf le_rfl (mass_mem b)
  rw [sub_zero, abs_of_nonneg hf] at hd
  have hk := mul_le_mul_of_nonneg_left (abs_le.mp hd).2 hz
  unfold PriceBounds.corrected_margin baseline at h
  simp only [step,expect,reduced,MarketControl.reduced] at h he ⊢
  linarith only [h,he,hk,margin w f hw hl]

theorem push_total (f w : ℝ) (hf : 0 ≤ f) (hl : f ≤ 1/1000) (hw : 1 ≤ w) (n : ℕ) (b : State) :
    total (joint f w) (feedback (paired f push)) n b ≤
      n * (gain - w/16 - 1/3000) + PriceBounds.corrected w b := by
  have hv (c : State) : 0 ≤ PriceBounds.corrected w c :=
    add_nonneg (mul_nonneg (by linarith only [hw]) (var_bounds c).1)
      (div_nonneg (sub_nonneg.mpr (band_bounds c).2) (by norm_num))
  rw [joint,paired,MarketControl.stationary_total]
  simpa only [sub_zero,reduced] using upper (reduced f w) (gain - w/16 - 1/3000)
    0 (PriceBounds.corrected w) hv (feedback push) (fun _ c ↦ push_step f w hf hl hw c) n b

theorem low_fee (f w : ℝ) (hf : 0 ≤ f) (hl : f ≤ 1/1000) (hw : 1 ≤ w) :
    value f w ≤ gain - w/16 - 1/3000 := by
  have hz : 0 ≤ w := by linarith
  have h := PriceCutoff.high PriceCutoff.solved (w := w) (by linarith only [hw])
  have ha := MarketComparative.fee_bound f 0 w hf le_rfl hz
  rw [sub_zero,abs_of_nonneg hf,free w hz] at ha
  unfold baseline PriceBounds.corrected_margin at h
  linarith only [h,(abs_le.mp ha).2,margin w f hw hl]

end

end FilterActions.MarketParity
