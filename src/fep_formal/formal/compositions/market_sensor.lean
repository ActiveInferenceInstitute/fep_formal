module
public import FepSketches.compositions.market_control
public import FepSketches.compositions.sensor_limit

@[expose] public section

/-!
# Long-run sensing and fee-sensitive exposure

The binary posterior ranges over the full simplex. The controlled transition
is quadratic in intensity. The only observation is a noisy next-regime report.
Sizing the current exposure affects cost but does not reveal the settlement.
Eliminating this real-valued decision preserves the filter contraction.
-/

namespace FEPComposed.MarketSensor

open FEPComposed.BeliefPOMDP FEPComposed.ContinuousGate
open FEPComposed.AverageControl
open FEPComposed.DiscountedControl (feedback Policy)
open Filter
open scoped Topology NNReal

noncomputable section

abbrev State := Belief Bool

def mass (b : State) := b.val true

theorem mass_mem (b : State) : mass b ∈ Set.Icc (0:ℝ) 1 := (law b).mass_mem_Icc true

def reduced (f w : ℝ) := MarketControl.reduced NonlinearAverage.plant mass f w

def joint (f w : ℝ) := MarketControl.joint NonlinearAverage.plant mass f w

def paired (f : ℝ) (k : State → Intensity) := MarketControl.pair mass f k

def residual (f : ℝ) (b : State) := MarketHedge.net f (mass b)

theorem residual_lipschitz (f : ℝ) (hf : 0 ≤ f) : LipschitzWith 1 (residual f) := by
  apply LipschitzWith.of_dist_le_mul
  intro b c
  rw [Real.dist_eq, NNReal.coe_one, one_mul, SensorStability.belief_dist]
  exact MarketHedge.net_lipschitz f _ _ hf (mass_mem b) (mass_mem c)

theorem regular (f w : ℝ) (hf : 0 ≤ f) : CompactControl.Regular (reduced f w) := by
  have h := SensorLimit.regular
  exact ⟨h.stage.add (continuous_const.mul
    ((residual_lipschitz f hf).continuous.comp continuous_fst)), h.observation, h.update⟩

def bound (w : ℝ) (hw : 0 ≤ w) : ℝ≥0 := 5 / 3 * (SensorStability.L + ⟨w, hw⟩)

theorem stable (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) :
    AverageLimit.Stable (reduced f w) (SensorStability.L + ⟨w, hw⟩) (2/5) (bound w hw) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bound
    push_cast
    linarith
  · intro b c u
    change |NonlinearAverage.plant.stage b u + w * residual f b -
      (NonlinearAverage.plant.stage c u + w * residual f c)| ≤
      ((SensorStability.L : ℝ) + w) * dist b c
    have hv := (residual_lipschitz f hf).dist_le_mul b c
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at hv
    rw [add_sub_add_comm, ← mul_sub, add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg hw]
    exact add_le_add (SensorStability.stage_bound 0 le_rfl zero_lt_one b c u)
      (mul_le_mul_of_nonneg_left hv hw)
  intro v hv b c u
  push_cast
  exact SensorStability.filter_bound 0 le_rfl zero_lt_one (bound w hw) v hv b c u

theorem continuous_solution (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) (origin : State) :
    ∃ (v : C(State, ℝ)) (g : ℝ) (k : State → Intensity),
      v origin = 0 ∧ LipschitzWith (bound w hw) v ∧
      Solution (reduced f w) g v k :=
  AverageLimit.solve (reduced f w) (stable f w hf hw) (regular f w hf) origin

theorem exists_solution (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) :
    ∃ (g : ℝ) (v : State → ℝ) (k : State → Intensity), Solution (reduced f w) g v k := by
  obtain ⟨v, g, k, _, _, H⟩ := continuous_solution f w hf hw SensorLimit.center
  exact ⟨g, v, k, H⟩

def value (f w : ℝ) : ℝ :=
  if h : 0 ≤ f ∧ 0 ≤ w then Classical.choose (exists_solution f w h.1 h.2) else 0

variable (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w)

include hf hw

theorem solved : ∃ v k, Solution (reduced f w) (value f w) v k := by
  rw [value, dite_eq_left ⟨hf,hw⟩]
  exact Classical.choose_spec (exists_solution f w hf hw)

theorem transfer {g : ℝ} {v : State → ℝ} {k : State → Intensity}
    (S : Solution (reduced f w) g v k) : Solution (joint f w) g v (paired f k) :=
  MarketControl.transfer NonlinearAverage.plant mass f w hf hw S

theorem average_optimum :
    ∃ k : State → Intensity, ∀ b : State,
      Tendsto (average (joint f w) (feedback (paired f k)) b) atTop (𝓝 (value f w)) ∧
      ∀ r < value f w, ∀ᶠ n : ℕ in atTop, ∀ π : Policy State (Intensity × ℝ) Bool,
        r < average (joint f w) π b n := by
  obtain ⟨_, k, H⟩ := solved f w hf hw
  have S := transfer f w hf hw H
  exact ⟨k, fun b ↦ ⟨optimal_average S b, all_histories S b⟩⟩

theorem gain_limit (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) (hl : ∀ n, d n < 1)
    (ht : Tendsto d atTop (𝓝 1)) (b : ℕ → State) :
    Tendsto (fun n ↦ (1-d n)*VanishingDiscount.discounted (reduced f w)
      (regular f w hf) (d n) (hd n) (hl n) (b n)) atTop (𝓝 (value f w)) := by
  obtain ⟨v,g,k,_,_,H⟩ := continuous_solution f w hf hw SensorLimit.center
  obtain ⟨_,_,S⟩ := solved f w hf hw
  rw [unique_gain S SensorLimit.center H]
  exact AverageLimit.gain_limit _ (regular f w hf) v g k H d hd hl ht b

end

end FEPComposed.MarketSensor
