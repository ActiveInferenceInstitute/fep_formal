import ForecastChoice
import VectorBelief

/-!
# Existence for every nonnegative forecast price

The charge is the coupled two-coordinate Bayes risk multiplied by the
forecast price. This adds the price to the stage Lipschitz bound and
leaves the posterior contraction unchanged. The resulting bounded bias
also solves the equation for unrestricted vector predictions.
-/

namespace FilterActions.PriceSolution

open FEPComposed FEPComposed.ContinuousGate FEPComposed.BeliefPOMDP
open FilterActions.ForecastChoice FilterActions.Examples
open scoped NNReal

noncomputable section

theorem variance_lipschitz : LipschitzWith 1 variance := by
  apply LipschitzWith.of_dist_le_mul
  intro b c
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, variance, VectorBelief.scalar_residual]
    using VectorBelief.residual_lipschitz b c

theorem regular (w : ℝ) : CompactControl.Regular (charged w) := by
  have h := SensorLimit.regular
  exact ⟨h.stage.add (continuous_const.mul (variance_lipschitz.continuous.comp continuous_fst)),
    h.observation, h.update⟩

def bound (w : ℝ) (hw : 0 ≤ w) : ℝ≥0 := 5 / 3 * (SensorStability.L + ⟨w, hw⟩)

theorem stable (w : ℝ) (hw : 0 ≤ w) :
    AverageLimit.Stable (charged w) (SensorStability.L + ⟨w, hw⟩) (2/5) (bound w hw) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bound
    push_cast
    linarith
  · intro b c u
    change |NonlinearAverage.plant.stage b u + w * variance b -
      (NonlinearAverage.plant.stage c u + w * variance c)| ≤
      ((SensorStability.L : ℝ) + w) * dist b c
    have hv := variance_lipschitz.dist_le_mul b c
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at hv
    rw [add_sub_add_comm, ← mul_sub, add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg hw]
    exact add_le_add (SensorStability.stage_bound 0 le_rfl zero_lt_one b c u)
      (mul_le_mul_of_nonneg_left hv hw)
  intro v hv b c u
  push_cast
  exact SensorStability.filter_bound 0 le_rfl zero_lt_one (bound w hw) v hv b c u

theorem continuous_solution (w : ℝ) (hw : 0 ≤ w) (origin : State) :
    ∃ (v : C(State, ℝ)) (g : ℝ) (f : State → Intensity),
      v origin = 0 ∧ LipschitzWith (bound w hw) v ∧
      AverageControl.Solution (charged w) g v f :=
  AverageLimit.solve (charged w) (stable w hw) (regular w) origin

theorem exists_solution (w : ℝ) (hw : 0 ≤ w) :
    ∃ (g : ℝ) (v : State → ℝ) (f : State → Intensity),
      AverageControl.Solution (charged w) g v f := by
  obtain ⟨v, g, f, _, _, H⟩ := continuous_solution w hw SensorLimit.center
  exact ⟨g, v, f, H⟩

def weight (w : ℝ) (i j : Bool) : ℝ := w * VectorBelief.weight i j

def joint (w : ℝ) :=
  process (VectorBelief.joint VectorBelief.feature (weight w) VectorBelief.sensorTask)

theorem scaled_quad (w : ℝ) (a : Bool → ℝ) :
    VectorControl.quad (weight w) a = w * VectorControl.quad VectorBelief.weight a := by
  simp only [VectorControl.quad, weight, Finset.mul_sum, mul_assoc]

theorem scaled_risk (w : ℝ) (b : State) :
    VectorBelief.residual VectorBelief.feature (weight w) b = w * variance b := by
  rw [show variance b = VectorBelief.residual VectorBelief.feature VectorBelief.weight b
    from (VectorBelief.scalar_residual b).symm]
  rw [VectorBelief.covariance_charge, VectorBelief.covariance_charge]
  simp only [weight, Finset.mul_sum, mul_assoc]

theorem reduced_model (w : ℝ) :
    process (VectorBelief.reduced VectorBelief.feature (weight w) VectorBelief.sensorTask) =
    charged w := by
  have he : (process (VectorBelief.reduced VectorBelief.feature (weight w)
      VectorBelief.sensorTask)).stage = (charged w).stage := by
    funext b u
    rw [VectorBelief.reduced_stage, scaled_risk]
    rfl
  exact congrArg (fun c ↦ { NonlinearAverage.plant with stage := c }) he

theorem separation (w : ℝ) (v : State → ℝ) (b : State) (a : Intensity × (Bool → ℝ)) :
    AverageControl.step (joint w) v b a =
      AverageControl.step (charged w) v b a.1 +
        w * VectorControl.quad VectorBelief.weight
          (a.2 - VectorBelief.forecast VectorBelief.feature b) := by
  rw [joint, VectorBelief.average_gap, reduced_model, scaled_quad]

/-- When forecasts are free every forecast is admissible at a minimizing
actuator. At any strictly positive price the conditional mean is forced. -/
theorem equality (w : ℝ) (hw : 0 ≤ w) {g : ℝ} {v : State → ℝ} {f : State → Intensity}
    (H : AverageControl.Solution (charged w) g v f) (b : State) (a : Intensity × (Bool → ℝ)) :
    AverageControl.step (joint w) v b a = g + v b ↔
      AverageControl.step (charged w) v b a.1 = g + v b ∧
      (w = 0 ∨ a.2 = VectorBelief.forecast VectorBelief.feature b) := by
  rw [separation]
  constructor
  · intro he
    have ha : w = 0 ∨ a.2 = VectorBelief.forecast VectorBelief.feature b := by
      by_contra! hn
      have hp := mul_pos (lt_of_le_of_ne hw (Ne.symm hn.1))
        (VectorBelief.weight_positive _ (sub_ne_zero.mpr hn.2))
      linarith only [hp, he, H.optimal b a.1]
    refine ⟨?_, ha⟩
    rcases ha with h | h <;> simpa [h, VectorControl.quad] using he
  rintro ⟨he, h⟩
  rw [he]
  rcases h with h | h <;> simp [h, VectorControl.quad]

theorem transfer (w : ℝ) (hw : 0 ≤ w) {g : ℝ} {v : State → ℝ} {f : State → Intensity}
    (H : AverageControl.Solution (charged w) g v f) :
    AverageControl.Solution (joint w) g v (VectorBelief.paired VectorBelief.feature f) := by
  refine ⟨H.bounded, ?_, ?_⟩
  · intro b a
    rw [separation]
    exact (H.optimal b a.1).trans (le_add_of_nonneg_right
      (mul_nonneg hw (VectorControl.quad_nonneg _ VectorBelief.weight_positive _)))
  intro b
  exact (equality w hw H b _).mpr ⟨H.achieves b, Or.inr rfl⟩

theorem joint_solution (w : ℝ) (hw : 0 ≤ w) :
    ∃ (g : ℝ) (v : State → ℝ) (f : State → Intensity),
      AverageControl.Solution (charged w) g v f ∧
      AverageControl.Solution (joint w) g v (VectorBelief.paired VectorBelief.feature f) := by
  obtain ⟨g, v, f, H⟩ := exists_solution w hw
  exact ⟨g, v, f, H, transfer w hw H⟩

end

end FilterActions.PriceSolution
