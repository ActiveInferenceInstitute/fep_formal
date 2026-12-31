import MarketIdle

/-!
# An exact fee cutoff for all nonnegative exposure weights

A closed interval around the central prior is invariant under every
actuator setting and either report. Its upper endpoint is the fixed point
of the largest possible posterior update. Repeated upward reports approach
that endpoint uniformly from every prior. Their probabilities bound how
much an average-cost bias can change along the path.
-/

namespace FilterActions.MarketReach

open FEPComposed FEPComposed.AverageControl FEPComposed.ContinuousGate
open FEPComposed.MarketSensor FEPComposed.MarketHedge FEPComposed.BeliefPOMDP
open FEPComposed.NonlinearSensor FEPComposed.NonlinearAverage
open Filter
open scoped Topology

noncomputable section

def endpoint : ℝ := (Real.sqrt 105 - 3)/8

def cutoff : ℝ := (Real.sqrt 105 - 7)/4

def region : Set State := mass ⁻¹' Set.Icc (1 - endpoint) endpoint

theorem endpoint_bounds : endpoint ∈ Set.Icc (3/4:ℝ) 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 105)
  have hp := Real.sqrt_nonneg 105
  unfold endpoint
  constructor <;> nlinarith

theorem cutoff_eq : cutoff = 2*endpoint - 1 := by
  unfold cutoff endpoint
  ring

theorem half_le : 1/2 ≤ cutoff := by
  rw [cutoff_eq]
  linarith only [endpoint_bounds.1]

theorem endpoint_equation : 4*endpoint^2 + 3*endpoint = 6 := by
  unfold endpoint
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 105)]

theorem center_mem : SensorLimit.center ∈ region := by
  change (1/2:ℝ) ∈ Set.Icc (1 - endpoint) endpoint
  constructor <;> linarith only [endpoint_bounds.1]

theorem region_compact : IsCompact region := by
  have hc : Continuous mass := BeliefPOMDP.continuous_mass true
  exact (isClosed_Icc.preimage hc).isCompact

theorem invariant (b : State) (hb : b ∈ region) (u : Intensity) (y : Bool) :
    plant.update b u y ∈ region := by
  change b.val true ∈ Set.Icc (1 - endpoint) endpoint at hb
  have hm : 0 ≤ 3 - 2*endpoint := by linarith only [endpoint_bounds.2]
  have hi : signal b u ≤ (2 + 2*endpoint)/5 := by
    unfold signal
    linarith only [hb.2, (square_bounds u).2]
  have lo : (3 - 2*endpoint)/5 ≤ signal b u := by
    unfold signal
    linarith only [hb.1, (square_bounds u).1]
  have hu : mass (plant.update b u true) ≤ endpoint := by
    change (posterior (system 0 le_rfl zero_lt_one) b u true).val true ≤ _
    rw [bayes]
    change 3 * signal b u / (1 + 2 * signal b u) ≤ _
    rw [div_le_iff₀ (by linarith only [(signal_bounds b u).1])]
    linarith only [mul_le_mul_of_nonneg_left hi hm, endpoint_equation]
  have hl : 1 - endpoint ≤ mass (plant.update b u false) := by
    change _ ≤ (posterior (system 0 le_rfl zero_lt_one) b u false).val true
    rw [bayes]
    change _ ≤ signal b u / (3 - 2 * signal b u)
    rw [le_div_iff₀ (by linarith only [(signal_bounds b u).2])]
    linarith only [mul_le_mul_of_nonneg_left lo hm, endpoint_equation]
  have ho : mass (plant.update b u false) ≤ mass (plant.update b u true) :=
    (posterior_order 0 le_rfl zero_lt_one b u).le
  cases y
  · exact ⟨hl, ho.trans hu⟩
  · exact ⟨hl.trans ho, hu⟩

theorem no_exposure (f : ℝ) (hf : cutoff ≤ f) (b : State) (hb : b ∈ region) :
    position f (mass b) = 0 := by
  change mass b ∈ Set.Icc (1 - endpoint) endpoint at hb
  apply flat
  rw [cutoff_eq] at hf
  exact abs_le.mpr (by constructor <;> linarith only [hf, hb.1, hb.2])

theorem stage_floor (f w : ℝ) (hf : cutoff ≤ f) (b : State) (hb : b ∈ region)
    (u : Intensity) : gain ≤ (reduced f w).stage b u := by
  change gain ≤ plant.stage b u + w * net f (mass b)
  rw [net_eq _ _ (by linarith only [half_le, hf]), no_exposure f hf b hb]
  simpa using floor_cost b u

/-- A bias minimum on the invariant set gives the lower bound even when
the initial belief used by the controller lies outside that set. -/
theorem idle (f w : ℝ) (hf : cutoff ≤ f) (hw : 0 ≤ w) : value f w = gain := by
  have h0 : 0 ≤ f := by linarith only [half_le, hf]
  obtain ⟨_,_,T⟩ := solved f w h0 hw
  refine le_antisymm (gain_le_limit T _ SensorLimit.center _
    (MarketIdle.myopic_limit f w (half_le.trans hf) hw _)) ?_
  obtain ⟨v,g,k,_,_,S⟩ := continuous_solution f w h0 hw SensorLimit.center
  obtain ⟨b,hb,hmin⟩ := region_compact.exists_isMinOn ⟨_, center_mem⟩ v.continuous.continuousOn
  let M := reduced f w
  have he : v b ≤ expect M v b (k b) := by
    calc
      v b = ∑ y, M.observation b (k b) y * v b := by
        rw [← Finset.sum_mul, (M.observation b (k b)).sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (hmin (invariant b hb (k b) y))
          ((M.observation b (k b)).nonneg y)
  rw [unique_gain T b S]
  have hs : M.stage b (k b) + expect M v b (k b) = g + v b := S.achieves b
  have hl : gain ≤ M.stage b (k b) := stage_floor f w hf b hb (k b)
  linarith only [hs, hl, he]

def full : Intensity := ⟨1, by norm_num⟩

def rise (b : State) := plant.update b full true

theorem rise_equation (b : State) :
    mass (rise b) = 6*(1 + mass b) / (9 + 4*mass b) := by
  change (posterior (system 0 le_rfl zero_lt_one) b full true).val true = _
  rw [bayes]
  change 3 * signal b full / (1 + 2 * signal b full) = _
  rw [div_eq_div_iff (by linarith only [(signal_bounds b full).1] : 1 + 2*signal b full ≠ 0)
    (by linarith only [(mass_mem b).1] : 9 + 4*mass b ≠ 0)]
  unfold signal full mass
  dsimp
  ring

theorem rise_contract (b : State) :
    |mass (rise b) - endpoint| ≤ (1/3) * |mass b - endpoint| := by
  have hp : 0 < 9 + 4*mass b := by linarith only [(mass_mem b).1]
  have he : (9 + 4*mass b) * (mass (rise b) - endpoint) =
      (6 - 4*endpoint) * (mass b - endpoint) := by
    rw [mul_sub, rise_equation, mul_div_cancel₀ _ hp.ne']
    linarith only [endpoint_equation]
  have ha := congrArg abs he
  rw [abs_mul, abs_of_pos hp, abs_mul,
    abs_of_nonneg (by linarith only [endpoint_bounds.2] : 0 ≤ 6 - 4*endpoint)] at ha
  have h := mul_le_mul_of_nonneg_right
    (by linarith only [endpoint_bounds.1] : 6 - 4*endpoint ≤ 3) (abs_nonneg (mass b - endpoint))
  have k := mul_nonneg (mass_mem b).1 (abs_nonneg (mass (rise b) - endpoint))
  linarith only [ha, h, k]

/-- Uniform geometric approach to the extremal posterior, including
initial priors outside the invariant interval. -/
theorem rise_bound (n : ℕ) (b : State) :
    |mass (rise^[n] b) - endpoint| ≤ (1/3:ℝ)^n := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, abs_le]
    constructor <;> linarith only [endpoint_bounds.1, endpoint_bounds.2,
      (mass_mem b).1, (mass_mem b).2]
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact (rise_contract _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem exit (x : ℝ) (hx : x < endpoint) :
    ∀ᶠ n : ℕ in atTop, ∀ b : State, x < mass (rise^[n] b) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1/3:ℝ) < 1)
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hx))] with n hn
  intro b
  linarith only [hn, (abs_le.mp (rise_bound n b)).1]

/-- No narrower centered interval can be invariant. In fact one report
word eventually makes the optimal position uniformly positive. -/
theorem forced_trade (f : ℝ) (hf : 0 ≤ f) (hlt : f < cutoff) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ b : State,
      δ ≤ position f (mass (rise^[n] b)) := by
  rw [cutoff_eq] at hlt
  let x := (endpoint + (1+f)/2)/2
  have hx : x < endpoint := by unfold x; linarith
  refine ⟨x - (1+f)/2, by unfold x; linarith, ?_⟩
  filter_upwards [exit x hx] with n hn
  intro b
  have h := hn b
  rw [long f _ hf (by unfold x at h; linarith)]
  linarith only [h]

/-- The same cutoff is necessary and sufficient to stay flat along
every prefix of the upward-report path from the uniform prior. -/
theorem path_cutoff (f : ℝ) (hf : 0 ≤ f) :
    (∀ n : ℕ, position f (mass (rise^[n] SensorLimit.center)) = 0) ↔ cutoff ≤ f := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨δ, hδ, ht⟩ := forced_trade f hf hlt
    obtain ⟨n, hn⟩ := ht.exists
    exact (hδ.trans_le (hn SensorLimit.center)).ne' (h n)
  intro h n
  apply no_exposure f h
  induction n with
  | zero => exact center_mem
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact invariant _ ih full true

theorem rise_probability (b : State) : 1/3 ≤ plant.observation b full true := by
  change 1/3 ≤ report (system 0 le_rfl zero_lt_one) b full true
  rw [report_true]
  linarith only [(response_bounds b full).1]

/-- At least one third of the probability goes to the upward successor,
so the expected deficit pays for a third of that branch's deficit. -/
theorem expect_deficit (v : State → ℝ) (R : ℝ) (hv : ∀ c, v c ≤ R) (b : State) :
    expect plant v b full + (R - v (rise b))/3 ≤ R := by
  have h := mul_le_mul_of_nonneg_right (rise_probability b) (sub_nonneg.mpr (hv (rise b)))
  have k := mul_le_mul_of_nonneg_left (hv (plant.update b full false))
    ((plant.observation b full).nonneg false)
  rw [expect, Fintype.sum_bool, false_mass]
  rw [false_mass] at k
  unfold rise at h ⊢
  linarith only [h, k]

theorem full_cost (b : State) : plant.stage b full ≤ gain + 1 := by
  have h := excess b full
  have hr := ForecastChoice.deviation b full
  have hu := pow_le_pow_left₀ (abs_nonneg _) hr 2
  linarith only [h, hu]

/-- The Bellman inequality holds for the full-intensity action even
when that action is suboptimal. Thus the cost of a favorable run of
reports is bounded in terms of the initial bias deficit. -/
theorem branch_cost (f w : ℝ) (hf : 0 ≤ f) {v : State → ℝ} {g : ℝ} {k : State → Intensity}
    (S : Solution (reduced f w) g v k) (R : ℝ) (hv : ∀ c, v c ≤ R) (b : State) :
    w * (position f (mass b))^2 + (R - v (rise b))/3 ≤ gain + 1 - g + (R - v b) := by
  have h : g + v b ≤ plant.stage b full + w * net f (mass b) + expect plant v b full :=
    S.optimal b full
  rw [net_eq f _ hf] at h
  linarith only [h, full_cost b, expect_deficit v R hv b]

theorem branch_bound (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w)
    {v : State → ℝ} {g : ℝ} {k : State → Intensity}
    (S : Solution (reduced f w) g v k) (b : State) (hb : ∀ c, v c ≤ v b) (n : ℕ) :
    w * (position f (mass (rise^[n] b)))^2 ≤ (4:ℝ)^n * (gain + 1 - g) := by
  have hc := branch_cost f w hf S (v b) hb
  have bound (m : ℕ) : gain + 1 - g + (v b - v (rise^[m] b)) ≤ (4:ℝ)^m * (gain + 1 - g) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      have hq := mul_nonneg hw (sq_nonneg (position f (mass (rise^[m] b))))
      linarith only [hc (rise^[m] b), hq, hb (rise^[m] b), ih]
  linarith only [hc (rise^[n] b), hb (rise (rise^[n] b)), bound n]

/-- Below the cutoff, a finite number of upward reports forces a
positive position from every initial prior. Its benefit grows linearly
in the exposure weight, while the sensing cost remains bounded. -/
theorem affine_ceiling (f : ℝ) (hf : 0 ≤ f) (hlt : f < cutoff) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℝ, 0 ≤ w → value f w ≤ gain + 1 - c*w := by
  obtain ⟨δ, hδ, ht⟩ := forced_trade f hf hlt
  obtain ⟨n, hn⟩ := ht.exists
  refine ⟨δ^2 / (4:ℝ)^n, by positivity, ?_⟩
  intro w hw
  obtain ⟨v,g,k,_,_,S⟩ := continuous_solution f w hf hw SensorLimit.center
  obtain ⟨b,_,hmax⟩ := isCompact_univ.exists_isMaxOn
    ⟨SensorLimit.center, Set.mem_univ _⟩ v.continuous.continuousOn
  have h := branch_bound f w hf hw S b (fun c ↦ hmax (Set.mem_univ c)) n
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (hn b) 2) hw
  obtain ⟨_,_,T⟩ := solved f w hf hw
  rw [unique_gain T b S, le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hl, h]

theorem strict_heavy (f : ℝ) (hf : 0 ≤ f) (hlt : f < cutoff) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ w : ℝ, W < w → value f w < gain := by
  obtain ⟨c, hc, h⟩ := affine_ceiling f hf hlt
  refine ⟨1/c, by positivity, ?_⟩
  intro w hw
  have hx := (div_lt_iff₀ hc).mp hw
  exact (h w ((by positivity : (0:ℝ) < 1/c).le.trans hw.le)).trans_lt
    (by linarith only [hx])

theorem all_weights (f : ℝ) (hf : 0 ≤ f) :
    (∀ w : ℝ, 0 ≤ w → value f w = gain) ↔ cutoff ≤ f := by
  refine ⟨?_, fun h w hw ↦ idle f w h hw⟩
  intro h
  by_contra! hlt
  obtain ⟨W,hW,hstrict⟩ := strict_heavy f hf hlt
  exact (hstrict (W+1) (by linarith)).ne (h _ (by linarith))

end

end FilterActions.MarketReach
