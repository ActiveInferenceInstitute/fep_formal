module
public import FepSketches.compositions.average_limit
public import FepSketches.compositions.nonlinear_average
public import FepSketches.compositions.nonlinear_feedback
public import FepSketches.compositions.sensor_stability

@[expose] public section

/-!
# A common optimizer and the transient cost of learning

The nonlinear binary plant satisfies the abstract stability condition.
We identify its limiting gain, an ordered relative value and the unique
action minimizing the bias equation. The two criteria are distinct. A
single wrong command can have positive bias penalty and zero average penalty.
-/

namespace FEPComposed.SensorLimit

open FEP FEP.FiniteInformation FEPComposed.BeliefPOMDP
open FEPComposed.ContinuousGate FEPComposed.NonlinearSensor
open FEPComposed.NonlinearFeedback FEPComposed.NonlinearAverage
open FEPComposed.AverageControl
open FEPComposed.DiscountedControl (feedback)
open Filter Finset
open scoped Topology NNReal

noncomputable section

def K : ℝ≥0 := 5/3 * SensorStability.L

theorem regular : CompactControl.Regular plant := BeliefControl.regular _

theorem stable : AverageLimit.Stable plant SensorStability.L (2/5) K := by
  refine ⟨?_, SensorStability.stage_bound 0 le_rfl zero_lt_one, ?_⟩
  · unfold K
    push_cast
    linarith
  intro v hv b c a
  push_cast
  exact SensorStability.filter_bound 0 le_rfl zero_lt_one K v hv b c a

theorem uniform_lipschitz (d : ℝ) (hd : 0 ≤ d) (hl : d < 1) :
    LipschitzWith K (BeliefControl.cost (system d hd hl)) :=
  AverageLimit.uniform_bound plant stable regular d hd hl

def center : State := ⟨fun _ ↦ 1/2, fun _ ↦ by norm_num, by norm_num⟩

theorem center_band : band center = 0 := by norm_num [band,center]

/-- In addition to the average gain, the relative value records the
expected future excess over the sensor entropy. -/
structure Bias (h : C(State, ℝ)) : Prop where
  zero : h center = 0
  ordered : Ordered h
  lipschitz : LipschitzWith K h
  equation : Solution plant gain h myopic

theorem step_ordered (h : State → ℝ) (ho : Ordered h) (b : State) (u : Intensity) :
    plant.stage b u - plant.stage b (myopic b) ≤
      step plant h b u - step plant h b (myopic b) := by
  have hc : AverageControl.expect plant h b (myopic b) ≤ AverageControl.expect plant h b u :=
    continuation_mono 0 le_rfl zero_lt_one ho (radius_min b u)
  unfold step
  linarith only [hc]

theorem bias_exists : ∃ h, Bias h := by
  let d := fun n : ℕ ↦ (n:ℝ)/(n+1)
  have hd (n : ℕ) : 0 ≤ d n := by unfold d; positivity
  have hl (n : ℕ) : d n < 1 :=
    (div_lt_one (by positivity : (0:ℝ) < n+1)).mpr (by linarith)
  obtain ⟨h,g,φ,_,ht,_,hz,hk,hs⟩ := VanishingDiscount.solution_subsequence
    plant regular center K d hd hl (tendsto_natCast_div_add_atTop 1)
    (fun n ↦ AverageLimit.uniform_bound plant stable regular (d n) (hd n) (hl n))
  have ho : Ordered h := by
    intro b c he
    apply le_of_tendsto_of_tendsto' (((continuous_eval_const b).tendsto _).comp ht)
      (((continuous_eval_const c).tendsto _).comp ht)
    intro n
    let V := BeliefControl.cost (system (d (φ n)) (hd (φ n)) (hl (φ n)))
    change V b - V center ≤ V c - V center
    exact sub_le_sub (value_ordered (d (φ n)) (hd (φ n)) (hl (φ n)) b c he) le_rfl
  obtain ⟨f,hf⟩ := AverageLimit.implement plant h g hs
  have hm : Solution plant g h myopic := by
    refine ⟨hf.bounded,hf.optimal,fun b ↦ le_antisymm ?_ (hf.optimal b _)⟩
    apply le_trans _ (hf.achieves b).le
    exact sub_nonneg.mp ((sub_nonneg.mpr (myopic_min 0 le_rfl zero_lt_one b (f b))).trans
      (step_ordered h ho b (f b)))
  have he := tendsto_nhds_unique (optimal_average hm center) (optimal center)
  rw [he] at hm
  exact ⟨h,hz,ho,hk,hm⟩

variable {h : C(State, ℝ)} (H : Bias h)

include H

theorem bias_nonneg (b : State) : 0 ≤ h b := by
  exact H.zero.symm.trans_le (H.ordered center b (center_band.trans_le (band_bounds b).1))

theorem bias_zero (b : State) (hb : band b = 0) : h b = 0 :=
  le_antisymm ((H.ordered b center (by rw [hb, center_band])).trans_eq H.zero)
    (bias_nonneg H b)

theorem bias_penalty (b : State) (u : Intensity) :
    finiteKL (plant.observation b u) (plant.observation b (myopic b)) ≤
      gap plant gain h b u := by
  unfold gap
  rw [← H.equation.achieves]
  exact (myopic_regret 0 le_rfl zero_lt_one b u).trans (step_ordered h H.ordered b u)

theorem bias_unique_action (b : State) (u : Intensity) :
    step plant h b u = gain + h b ↔ u = myopic b := by
  refine ⟨fun hq ↦ ?_, fun e ↦ e ▸ H.equation.achieves b⟩
  have h₀ := step_ordered h H.ordered b u
  rw [hq, H.equation.achieves, sub_self] at h₀
  exact (myopic_unique 0 le_rfl zero_lt_one b u).mp
    (le_antisymm (sub_nonpos.mp h₀) (myopic_min 0 le_rfl zero_lt_one b u))

theorem normalized_limit (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) (hl : ∀ n, d n < 1)
    (ht : Tendsto d atTop (𝓝 1)) (b : ℕ → State) :
    Tendsto (fun n ↦ (1-d n)*BeliefControl.cost (system (d n) (hd n) (hl n)) (b n))
      atTop (𝓝 gain) :=
  AverageLimit.gain_limit plant regular h gain myopic H.equation d hd hl ht b

/-- The expected terminal bias after n decisions. -/
def tail (v : State → ℝ) : ℕ → State → ℝ
  | 0, b => v b
  | n+1, b => AverageControl.expect plant (tail v n) b (myopic b)

theorem tail_zero (n : ℕ) (b : State) (hb : band b = 0) : tail h n b = 0 := by
  induction n generalizing b with
  | zero => exact bias_zero H b hb
  | succ n ih =>
    rw [tail]
    change continuation 0 le_rfl zero_lt_one (tail h n) b (myopic b) = _
    rw [continuation_eq, ih _ (inward_distance _ _ _ _ _),
      ih _ (by rw [outward_distance, radius, displacement, hb]; norm_num [NonlinearFeedback.excess])]
    ring

/-- Only one reading can remain outside the central interval.
Its probability is at most 11/20 throughout the feedback trajectory. -/
theorem tail_bound (n : ℕ) (b : State) :
    |tail h n b| ≤ (11/20)^n * ‖h‖ := by
  induction n generalizing b with
  | zero =>
    simpa only [tail, pow_zero, one_mul, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h b
  | succ n ih =>
    rw [tail]
    change |continuation 0 le_rfl zero_lt_one (tail h n) b (myopic b)| ≤ _
    rw [continuation_eq, tail_zero H _ _ (inward_distance _ _ _ _ _), mul_zero, add_zero,
      abs_mul, pow_succ', mul_assoc]
    apply mul_le_mul _ (ih _) (abs_nonneg _) (by norm_num)
    rw [weight, radius, displacement, abs_le]
    constructor <;> linarith [(band_bounds b).1,(band_bounds b).2]

theorem accounting (n : ℕ) (b : State) :
    total plant (feedback myopic) n b + tail h n b = n * gain + h b := by
  suffices ∀ history, bill plant plant.stage (feedback myopic) 0 n history b + tail h n b =
      n * gain + h b from this []
  intro history
  induction n generalizing b history with
  | zero => simp [bill,tail]
  | succ n ih =>
    rw [bill, tail]
    simp only [feedback, AverageControl.expect, add_assoc, ← sum_add_distrib, ← mul_add, ih]
    have he := H.equation.achieves b
    unfold step AverageControl.expect at he
    simp only [mul_add, sum_add_distrib, ← sum_mul, FiniteLaw.sum_one, Nat.cast_succ]
    linarith only [he]

theorem transient_error (n : ℕ) (b : State) :
    |total plant (feedback myopic) n b - n * gain - h b| ≤ (11/20)^n * ‖h‖ := by
  rw [show total plant (feedback myopic) n b - n * gain - h b = -tail h n b by
    linarith only [accounting H n b], abs_neg]
  exact tail_bound H n b

theorem transient_limit (b : State) :
    Tendsto (fun n : ℕ ↦ total plant (feedback myopic) n b - n * gain) atTop (𝓝 (h b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 11/20) (by norm_num)).mul_const ‖h‖
  rw [zero_mul] at ht
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by rw [Real.dist_eq]; exact transient_error H n b) ht

theorem bias_le (b : State) : h b ≤ potential b :=
  le_of_tendsto (transient_limit H b) (Eventually.of_forall
    fun n ↦ by linarith only [cumulative n b])

theorem bias_norm : ‖h‖ ≤ 1/85 := by
  apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 1/85)).mpr
  intro b
  rw [Real.norm_eq_abs, abs_of_nonneg (bias_nonneg H b)]
  exact (bias_le H b).trans (potential_bounds b).2

theorem unique_bias {v : C(State, ℝ)} (Hv : Bias v) : h = v := by
  ext b
  exact tendsto_nhds_unique (transient_limit H b) (transient_limit Hv b)

end

end FEPComposed.SensorLimit
