import FepSketches.composed

/-!
# Vector forecasts and active sensing on the belief simplex

The actuator controls transition and observation kernels. A simultaneous
unrestricted forecast of the current latent feature incurs quadratic loss.
Eliminating the forecast leaves a belief-dependent charge, so information
obtained today affects tomorrow's cost. Only the actuator needs compactness.
-/

namespace FilterActions.Examples.VectorBelief

open FEP FEP.VariationalDuality FEPComposed FEPComposed.BeliefPOMDP
open FEPComposed.VectorControl
open FEPComposed.DiscountedControl (Q backup feedback Policy rollout)
open Filter
open scoped Topology NNReal

noncomputable section

variable {S U Y I : Type*} [Fintype S] [Fintype I]
  (X : S → I → ℝ) (W : I → I → ℝ)

def forecast (b : Belief S) : I → ℝ := mean (law b) X

def residual (b : Belief S) : ℝ := risk (law b) X W (forecast X b)

theorem covariance_charge (b : Belief S) :
    residual X W b = ∑ i, ∑ j, W i j * cov (law b) X i j := by
  rw [residual, forecast, risk_decomposition, sub_self]
  simp [quad]

omit [Fintype I] in
theorem continuous_forecast : Continuous (forecast X) := by
  apply continuous_pi
  intro i
  unfold forecast mean expectation
  exact continuous_finsetSum _ fun s _ ↦ (continuous_mass s).mul continuous_const

theorem continuous_loss {T : Type*} [TopologicalSpace T] {b : T → Belief S} {a : T → I → ℝ}
    (hb : Continuous b) (ha : Continuous a) :
    Continuous (fun z ↦ risk (law (b z)) X W (a z)) := by
  simp only [risk, quad, expectation, Pi.sub_apply]
  apply continuous_finsetSum
  intro s _
  apply ((continuous_mass s).comp hb).mul
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul ((((continuous_apply i).comp ha).sub
    continuous_const).mul (((continuous_apply j).comp ha).sub continuous_const))

theorem continuous_residual : Continuous (residual X W) :=
  continuous_loss X W (b := id) (a := forecast X) continuous_id (continuous_forecast X)

variable [TopologicalSpace U] [Fintype Y] (D : System S U Y)

/-- A compact actuator can be optimized separately once the Bayes risk
has been added to the original EFE and charge. -/
def reduced : System S U Y :=
  { D with
    charge := fun b u ↦ D.charge b u + residual X W b
    charge_cont := D.charge_cont.add ((continuous_residual X W).comp continuous_fst) }

/-- The unrestricted forecast is priced but does not affect the dynamics. -/
def joint : System S (U × (I → ℝ)) Y where
  transition a := D.transition a.1
  likelihood a := D.likelihood a.1
  preferences := D.preferences
  charge b a := D.charge b a.1 + risk (law b) X W a.2
  transition_cont s t := (D.transition_cont s t).comp continuous_fst
  likelihood_cont s y := (D.likelihood_cont s y).comp continuous_fst
  charge_cont :=
    (D.charge_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).add
      (continuous_loss X W (b := Prod.fst) (a := fun z : Belief S × U × (I → ℝ) ↦ z.2.2)
        continuous_fst (continuous_snd.comp continuous_snd))
  transition_pos a := D.transition_pos a.1
  visible a := D.visible a.1
  preference_pos := D.preference_pos
  discount := D.discount
  nonneg := D.nonneg
  lt_one := D.lt_one

theorem regular :
    CompactControl.Regular (process (reduced X W D)) ∧
    CompactControl.Regular (process (joint X W D)) :=
  ⟨BeliefControl.regular _, BeliefControl.regular _⟩

def paired (f : Belief S → U) (b : Belief S) : U × (I → ℝ) := (f b, forecast X b)

theorem next_forecast (f : Belief S → U) (b : Belief S) (a : U × (I → ℝ)) (y : Y) :
    (paired X f ((process (joint X W D)).update b a y)).2 =
      estimate (prediction D b a.1) (D.likelihood a.1) X y := by
  unfold estimate prediction
  rw [post_forward _ _ _ _ (report_pos D b a.1 y)]
  rfl

theorem reduced_stage (b : Belief S) (u : U) :
    (process (reduced X W D)).stage b u = (process D).stage b u + residual X W b :=
  (add_assoc _ _ _).symm

theorem stage_gap (b : Belief S) (a : U × (I → ℝ)) :
    (process (joint X W D)).stage b a =
      (process (reduced X W D)).stage b a.1 + quad W (a.2 - forecast X b) := by
  rw [reduced_stage]
  have hr : risk (law b) X W a.2 = residual X W b + quad W (a.2 - forecast X b) :=
    (sub_eq_iff_eq_add'.mp (regret (law b) X W a.2))
  change FEP.ActiveInference.expectedFreeEnergy (slice D b a.1) () +
    (D.charge b a.1 + risk (law b) X W a.2) =
    (_ + D.charge b a.1) + residual X W b + _
  rw [hr]
  simp only [add_assoc]

theorem discounted_gap (v : Belief S → ℝ) (b : Belief S) (a : U × (I → ℝ)) :
    Q (process (joint X W D)) v b a =
      Q (process (reduced X W D)) v b a.1 + quad W (a.2 - forecast X b) := by
  unfold Q backup
  rw [stage_gap, add_right_comm]
  rfl

theorem average_gap (v : Belief S → ℝ) (b : Belief S) (a : U × (I → ℝ)) :
    AverageControl.step (process (joint X W D)) v b a =
      AverageControl.step (process (reduced X W D)) v b a.1 + quad W (a.2 - forecast X b) := by
  unfold AverageControl.step
  rw [stage_gap, add_right_comm]
  rfl

/-- Any zero Bellman gap forces the mean forecast, including when the
actuator has ties. This is a statement about the bias equation. -/
theorem average_equality (hW : Positive W) (g : ℝ) (v : Belief S → ℝ) (f : Belief S → U)
    (H : AverageControl.Solution (process (reduced X W D)) g v f)
    (b : Belief S) (a : U × (I → ℝ)) :
    AverageControl.step (process (joint X W D)) v b a = g + v b ↔
      AverageControl.step (process (reduced X W D)) v b a.1 = g + v b ∧
      a.2 = forecast X b := by
  rw [average_gap]
  constructor
  · intro he
    have ha : a.2 = forecast X b := by
      by_contra hn
      linarith only [he, H.optimal b a.1, hW _ (sub_ne_zero.mpr hn)]
    exact ⟨by simpa [ha, quad] using he, ha⟩
  rintro ⟨he, ha⟩
  simp [he, ha, quad]

theorem transfer (hW : Positive W) (g : ℝ) (v : Belief S → ℝ) (f : Belief S → U)
    (H : AverageControl.Solution (process (reduced X W D)) g v f) :
    AverageControl.Solution (process (joint X W D)) g v (paired X f) := by
  refine ⟨H.bounded, ?_, ?_⟩
  · intro b a
    rw [average_gap]
    exact (H.optimal b a.1).trans (le_add_of_nonneg_right (quad_nonneg W hW _))
  intro b
  exact (average_equality X W D hW g v f H b (paired X f b)).mpr ⟨H.achieves b, rfl⟩

section Discounted

variable [CompactSpace U] [Nonempty U]

theorem discounted_pair (b : Belief S) :
    Q (process (joint X W D)) (BeliefControl.cost (reduced X W D)) b
      (paired X (BeliefControl.act (reduced X W D)) b) = BeliefControl.cost (reduced X W D) b := by
  rw [discounted_gap]
  simp only [paired, sub_self, quad, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  exact (CompactControl.stationary_eq _ (BeliefControl.regular (reduced X W D)) b).symm

omit [CompactSpace U] [Nonempty U] in
/-- The unrestricted action space causes no compactness issue for the
chosen feedback. Its rollouts coincide with those of the reduced system. -/
theorem paired_rollout (f : Belief S → U) (v : Belief S → ℝ) (n : ℕ)
    (k : List (Belief S × (U × (I → ℝ)) × Y)) (h : List (Belief S × U × Y)) (b : Belief S) :
    rollout (process (joint X W D)) (feedback (paired X f)) v n k b =
      rollout (process (reduced X W D)) (feedback f) v n h b := by
  induction n generalizing k h b with
  | zero => rfl
  | succ n ih =>
    rw [rollout, rollout]
    simp only [backup, feedback, stage_gap, paired, sub_self, quad, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero]
    congr 2
    apply Finset.sum_congr rfl
    intro y _
    exact congrArg (fun t ↦ report D b (f b) y * t) (ih _ _ _)

theorem discounted_achieves (b : Belief S) :
    Tendsto (fun n ↦ rollout (process (joint X W D))
      (feedback (paired X (BeliefControl.act (reduced X W D)))) 0 n [] b)
      atTop (𝓝 (BeliefControl.cost (reduced X W D) b)) := by
  simp_rw [paired_rollout X W D _ _ _ _ []]
  exact BeliefControl.achieves _ _

theorem finite_lower (hW : Positive W)
    (π : Policy (Belief S) (U × (I → ℝ)) Y) (n : ℕ)
    (k : List (Belief S × (U × (I → ℝ)) × Y)) (b : Belief S) :
    (CompactControl.bellman (process (reduced X W D))
      (BeliefControl.regular (reduced X W D)))^[n] 0 b ≤
      rollout (process (joint X W D)) π 0 n k b := by
  induction n generalizing k b with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', rollout]
    apply (CompactControl.bellman_le _ _ _ b (π k b).1).trans
    apply (le_add_of_nonneg_right (quad_nonneg W hW ((π k b).2 - forecast X b))).trans
    rw [← discounted_gap]
    exact sub_nonpos.mp ((DiscountedControl.backup_sub_le _ _ _ _ _ 0
      (fun y ↦ sub_nonpos.mpr (ih _ _))).trans_eq (mul_zero _))

/-- The bound is uniform over all history policies, even those whose
unrestricted prediction losses have no finite discounted limit. -/
theorem discounted_histories (hW : Positive W) (b : Belief S) (r : ℝ)
    (hr : r < BeliefControl.cost (reduced X W D) b) :
    ∀ᶠ n : ℕ in atTop, ∀ π : Policy (Belief S) (U × (I → ℝ)) Y,
      r < rollout (process (joint X W D)) π 0 n [] b := by
  have ht := ((continuous_eval_const b).tendsto _).comp
    (CompactControl.iterate_tendsto _ (BeliefControl.regular (reduced X W D)) 0)
  filter_upwards [ht.eventually (lt_mem_nhds hr)] with n hn
  exact fun π ↦ lt_of_lt_of_le hn (finite_lower X W D hW π n [] b)

end Discounted

open FEPComposed.ContinuousGate FEPComposed.NonlinearSensor

/-- Two complementary features with unequal diagonal weights and a
shared loading. The off-diagonal terms contribute to the Bayes risk. -/
def feature (s i : Bool) : ℝ := if s = i then 1 else 0

def weight : Bool → Bool → ℝ :=
  coupled (fun i ↦ if i then 1/2 else 1/4) (fun (_ : Unit) i ↦ if i then 1/2 else 1)

theorem weight_positive : Positive weight :=
  coupled_positive _ _ (by intro i; cases i <;> norm_num)

theorem scalar_residual (b : Belief Bool) :
    residual feature weight b = b.val true * (1 - b.val true) := by
  have h : law b false = 1 - law b true := false_mass (law b)
  change risk (law b) feature weight (mean (law b) feature) =
    law b true * (1 - law b true)
  simp [risk, mean, quad, feature, expectation, weight, coupled, diagonal, h]
  ring

theorem residual_lipschitz (b c : Belief Bool) :
    |residual feature weight b - residual feature weight c| ≤ dist b c := by
  rw [scalar_residual, scalar_residual, SensorStability.belief_dist]
  have hb : b.val true ∈ Set.Icc (0:ℝ) 1 := (law b).mass_mem_Icc true
  have hc : c.val true ∈ Set.Icc (0:ℝ) 1 := (law c).mass_mem_Icc true
  rw [show b.val true * (1 - b.val true) - c.val true * (1 - c.val true) =
    (b.val true - c.val true) * (1 - b.val true - c.val true) by ring, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2, hc.1, hc.2]

def sensorTask := system 0 le_rfl zero_lt_one

def charged := process (reduced feature weight sensorTask)

def unrestricted := process (joint feature weight sensorTask)

def bound : ℝ≥0 := 5 / 3 * (SensorStability.L + 1)

theorem stable : AverageLimit.Stable charged (SensorStability.L + 1) (2/5) bound := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bound
    push_cast
    linarith
  · intro b c u
    unfold charged
    rw [reduced_stage, reduced_stage, add_sub_add_comm]
    push_cast
    rw [add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add
      (SensorStability.stage_bound 0 le_rfl zero_lt_one b c u) (residual_lipschitz b c))
  intro v hv b c u
  push_cast
  exact SensorStability.filter_bound 0 le_rfl zero_lt_one bound v hv b c u

theorem average_solution (origin : Belief Bool) :
    ∃ (h : C(Belief Bool, ℝ)) (g : ℝ) (f : Belief Bool → Intensity),
      h origin = 0 ∧ LipschitzWith bound h ∧ AverageControl.Solution charged g h f ∧
      AverageControl.Solution unrestricted g h (paired feature f) := by
  obtain ⟨h, g, f, hz, hk, H⟩ := AverageLimit.solve charged stable
    (BeliefControl.regular (reduced feature weight sensorTask)) origin
  exact ⟨h, g, f, hz, hk, H, transfer feature weight sensorTask weight_positive g h f H⟩

theorem charged_model :
    charged = { NonlinearAverage.plant with
      stage := fun b u ↦
        NonlinearAverage.plant.stage b u + 1 * (b.val true * (1 - b.val true)) } := by
  have he : charged.stage = fun b u ↦
        NonlinearAverage.plant.stage b u + 1 * (b.val true * (1 - b.val true)) := by
    funext b u
    rw [charged, reduced_stage, scalar_residual, one_mul]
    rfl
  exact congrArg (fun c ↦ { NonlinearAverage.plant with stage := c }) he

/-- Even a boundary prior produces interior posteriors for both readings.
Consequently the vector loss cannot disappear in the long run. -/
theorem posterior_floor (b : Belief Bool) (u : Intensity) (y : Bool) :
    12/169 ≤ residual feature weight (charged.update b u y) := by
  rw [scalar_residual]
  change 12/169 ≤ (posterior (system 0 le_rfl zero_lt_one) b u y).val true *
    (1 - (posterior (system 0 le_rfl zero_lt_one) b u y).val true)
  rw [bayes]
  obtain ⟨hlo,hhi⟩ := signal_bounds b u
  have h := signal_unit b u
  have l := (readout_strict y).monotoneOn (by norm_num : (1/5:ℝ) ∈ Set.Icc (0:ℝ) 1) h hlo
  have r := (readout_strict y).monotoneOn h (by norm_num : (4/5:ℝ) ∈ Set.Icc (0:ℝ) 1) hhi
  have bounds : readout y (signal b u) ∈ Set.Icc (1/13:ℝ) (12/13) := by
    constructor
    · exact le_trans (by cases y <;> norm_num [readout]) l
    · exact le_trans r (by cases y <;> norm_num [readout])
  nlinarith only [mul_nonneg (sub_nonneg.mpr bounds.1) (sub_nonneg.mpr bounds.2)]

theorem lower_step (b : Belief Bool) (u : Intensity) :
    NonlinearAverage.gain + 12/169 + residual feature weight b ≤
      AverageControl.step charged (residual feature weight) b u := by
  have he : 12/169 ≤ AverageControl.expect charged (residual feature weight) b u := by
    calc
      (12/169:ℝ) = ∑ y, charged.observation b u y * (12/169) := by
        rw [← Finset.sum_mul, FiniteLaw.sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (posterior_floor b u y) ((charged.observation b u).nonneg y)
  rw [AverageControl.step, show charged.stage b u =
    NonlinearAverage.plant.stage b u + residual feature weight b from
    reduced_stage feature weight sensorTask b u]
  linarith only [he, NonlinearAverage.floor_cost b u]

theorem gain_floor (g : ℝ) (v : Belief Bool → ℝ) (f : Belief Bool → Intensity)
    (H : AverageControl.Solution charged g v f) :
    NonlinearAverage.gain + 12/169 ≤ g := by
  let b := SensorLimit.center
  apply le_of_tendsto_of_tendsto'
    (AverageControl.affine_limit _ (residual feature weight b - 1/4))
    (AverageControl.optimal_average H b)
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [← add_sub_assoc]
  apply AverageControl.lower charged _ (1/4) _ _ lower_step
  intro c
  rw [scalar_residual]
  nlinarith [sq_nonneg (c.val true - 1/2)]

/-- The joint policy realizes the same gain from every belief. The
eventual lower bound quantifies over all histories and arbitrary
unbounded vector predictions, including horizon-dependent strategies. -/
theorem history_optimal :
    ∃ (g : ℝ) (f : Belief Bool → Intensity),
      NonlinearAverage.gain + 12/169 ≤ g ∧
      (∀ b, Tendsto (AverageControl.average unrestricted (feedback (paired feature f)) b)
        atTop (𝓝 g)) ∧
      (∀ b r, r < g → ∀ᶠ n : ℕ in atTop,
        ∀ π : Policy (Belief Bool) (Intensity × (Bool → ℝ)) Bool,
        r < AverageControl.average unrestricted π b n) := by
  obtain ⟨h,g,f,_,_,H,J⟩ := average_solution SensorLimit.center
  exact ⟨g, f, gain_floor g h f H, AverageControl.optimal_average J,
    AverageControl.all_histories J⟩

end

end FilterActions.Examples.VectorBelief
