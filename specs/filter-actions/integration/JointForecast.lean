import ForecastChoice
import VectorBelief

/-!
# A vector forecast changes which control is optimal

The reduced scalar model is the exact restriction to optimal forecasts.
The upper and lower bounds concern the same optimal gain of the unrestricted
joint system. A controller using the uncharged square-root command and the
best possible concurrent forecast is strictly suboptimal in average cost.
-/

namespace FilterActions.JointForecast

open FEPComposed FEPComposed.AverageControl FEPComposed.BeliefPOMDP
open FEPComposed.NonlinearSensor FEPComposed.NonlinearAverage
open FEPComposed.ContinuousGate
open FEPComposed.DiscountedControl (feedback Policy)
open FilterActions.Examples.VectorBelief
open Filter
open scoped Topology

noncomputable section

theorem same_model : charged = ForecastChoice.charged 1 := charged_model

theorem total_equal (f : Belief Bool → Intensity) (n : ℕ) (b : Belief Bool) :
    total unrestricted (feedback (paired feature f)) n b =
      total (ForecastChoice.charged 1) (feedback f) n b := by
  rw [← same_model]
  suffices ∀ h k,
      bill unrestricted unrestricted.stage (feedback (paired feature f)) 0 n h b =
      bill charged charged.stage (feedback f) 0 n k b from this [] []
  intro h k
  induction n generalizing h k b with
  | zero => rfl
  | succ n ih =>
    rw [bill, bill]
    have he : unrestricted.stage b (paired feature f b) = charged.stage b (f b) := by
      rw [unrestricted, stage_gap]
      simp [paired, VectorControl.quad, charged]
    refine congrArg₂ (· + ·) he (Finset.sum_congr rfl ?_)
    intro y _
    exact congrArg (fun t ↦ charged.observation b (f b) y * t) (ih _ _ _)

/-- The excess is strictly positive even when the two components of the
forecast are unbounded and the comparator has access to the whole history. -/
theorem joint_interval :
    ∃ (g : ℝ) (f : Belief Bool → Intensity),
      gain + 12/169 ≤ g ∧ g ≤ gain + 3/16 - 1/1600 ∧
      (∀ b, Tendsto (average unrestricted (feedback (paired feature f)) b) atTop (𝓝 g)) ∧
      (∀ b r, r < g → ∀ᶠ n : ℕ in atTop,
        ∀ π : Policy (Belief Bool) (Intensity × (Bool → ℝ)) Bool,
          r < average unrestricted π b n) ∧
      (∀ b, Tendsto (average unrestricted (feedback (paired feature myopic)) b)
        atTop (𝓝 (gain + 3/16))) := by
  obtain ⟨h,g,f,_,_,H,J⟩ := average_solution SensorLimit.center
  refine ⟨g,f,gain_floor g h f H,?_, optimal_average J, all_histories J, ?_⟩
  · rw [same_model] at H
    simpa only [ForecastChoice.baseline, one_mul] using
      ForecastChoice.optimal_gain_bound 1 le_rfl H SensorLimit.center
  intro b
  have ht := ForecastChoice.original_limit 1 zero_le_one b
  have he : average unrestricted (feedback (paired feature myopic)) b =
      average (ForecastChoice.charged 1) (feedback myopic) b := by
    funext n
    rw [average, average, total_equal]
  rw [he]
  simpa only [ForecastChoice.baseline, one_mul] using ht

end

end FilterActions.JointForecast
