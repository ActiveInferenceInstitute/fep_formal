import PriceCutoff

/-!
# A fee threshold for the binary sensor

A sufficiently large round-trip fee prevents exposure in the central
posterior interval. The squared distance to that interval controls the
expected benefit of moving the predicted probability away from a half.
All averages concern the model cost, including the exposure penalty.
-/

namespace FilterActions.MarketIdle

open FEPComposed FEPComposed.AverageControl FEPComposed.ContinuousGate
open FEPComposed.MarketSensor FEPComposed.MarketHedge
open FEPComposed.NonlinearSensor FEPComposed.NonlinearAverage
open FEPComposed.NonlinearFeedback (radius radius_nonneg outward outward_distance
  inward_distance continuation continuation_eq weight)
open FEPComposed.DiscountedControl (Policy feedback)
open Filter
open scoped Topology

noncomputable section

theorem position_half (b : State) : |position (1/2) (mass b)| = band b := by
  rw [position_abs _ _ (by norm_num), mass, band,
    show 2*b.val true - 1 = 2*(b.val true - 1/2) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [show 2*|b.val true - 1/2| - 1/2 = 2*(|b.val true - 1/2| - 1/4) by ring,
    div_eq_iff (by norm_num : (2:ℝ) ≠ 0), mul_comm _ (2:ℝ),
    mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), mul_zero]

theorem position_band (f : ℝ) (hf : 1/2 ≤ f) (b : State) :
    |position f (mass b)| ≤ band b := by
  rw [← position_half]
  exact position_fee_antitone _ _ _ (by norm_num) hf

theorem next_band (b : State) (u : Intensity) (y : Bool) :
    band (plant.update b u y) ≤ NonlinearFeedback.excess (radius b u) := by
  have he := outward_distance 0 le_rfl zero_lt_one b u
  have hi := inward_distance 0 le_rfl zero_lt_one b u
  change band (plant.update b u (outward b u)) = _ at he
  change band (plant.update b u (!outward b u)) = _ at hi
  by_cases hy : y = outward b u
  · rw [hy, he]
  have h : y = !outward b u := by cases y <;> cases ho : outward b u <;> simp_all
  rw [h, hi, ← he]
  exact (band_bounds _).1

theorem next_cap (b : State) (u : Intensity) (y : Bool) :
    band (plant.update b u y) ≤ 9/52 := by
  apply (next_band b u y).trans
  apply (NonlinearFeedback.excess_mono (radius_nonneg b u) (ForecastChoice.deviation b u)).trans
  norm_num [NonlinearFeedback.excess]

theorem band_moment (b : State) (u : Intensity) :
    expect plant (fun c ↦ (band c)^2) b u = 9*(radius b u)^2 / (32*(1 + radius b u)) := by
  change continuation 0 le_rfl zero_lt_one (fun c ↦ (band c)^2) b u = _
  rw [continuation_eq, outward_distance, inward_distance]
  have hp := radius_nonneg b u
  unfold weight NonlinearFeedback.excess
  field_simp
  ring

theorem band_moment_bound (b : State) (u : Intensity) :
    expect plant (fun c ↦ (band c)^2) b u ≤ 9/32 * (radius b u)^2 := by
  rw [band_moment]
  have hp := radius_nonneg b u
  rw [div_le_iff₀ (by positivity)]
  linarith only [show 0 ≤ (radius b u)^3 by positivity]

/-- A posterior cannot be farther than 9/52 outside the central interval.
This gives a fee-dependent multiplicative bound on the next position. -/
def factor (f : ℝ) := max 0 ((22 - 26*f)/9)

theorem next_position (f : ℝ) (hf : 1/2 ≤ f) (b : State) (u : Intensity) (y : Bool) :
    let c := plant.update b u y
    |position f (mass c)| ≤ factor f * band c := by
  let c := plant.update b u y
  have hc : band c ≤ 9/52 := next_cap b u y
  have hp := (band_bounds c).1
  have hu := position_half c
  rw [position_abs _ _ (by norm_num)] at hu
  have hq : (|2*mass c - 1| - 1/2)/2 ≤ band c := by
    rw [← hu]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
  change |position f (mass c)| ≤ factor f * band c
  rw [position_abs _ _ (by linarith), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply max_le
  · exact mul_nonneg (mul_nonneg (le_max_left _ _) hp) (by norm_num)
  have hl : (22 - 26*f)/9 ≤ factor f := le_max_right _ _
  linarith only [hq, mul_le_mul_of_nonneg_right hl hp,
    mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hf)]

def entry (f w : ℝ) (b : State) := w * net f (mass b)

theorem entry_nonpos (f w : ℝ) (hf : 0 ≤ f) (hw : 0 ≤ w) (b : State) :
    entry f w b ≤ 0 := by
  rw [entry, net_eq f _ hf]
  exact mul_nonpos_of_nonneg_of_nonpos hw (neg_nonpos.mpr (sq_nonneg _))

theorem expected_entry (f w : ℝ) (hf : 1/2 ≤ f) (hw : 0 ≤ w)
    (b : State) (u : Intensity) :
    -(w*(factor f)^2) * expect plant (fun c ↦ (band c)^2) b u ≤
      expect plant (entry f w) b u := by
  rw [expect, expect, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [mul_left_comm, entry, net_eq _ _ (by linarith)]
  apply mul_le_mul_of_nonneg_left _ ((plant.observation b u).nonneg y)
  have ht := pow_le_pow_left₀ (abs_nonneg _) (next_position f hf b u y) 2
  rw [sq_abs, mul_pow] at ht
  linarith only [mul_le_mul_of_nonneg_left ht hw]

def rate (f w : ℝ) := 1/2 - 9/32 * (w*(factor f)^2)

theorem lower_spread (f w : ℝ) (hf : 1/2 ≤ f) (hw : 0 ≤ w)
    (b : State) (u : Intensity) :
    gain + entry f w b + rate f w * (radius b u)^2 ≤
      step (reduced f w) (entry f w) b u := by
  have hr : radius b u ∈ Set.Ico (0:ℝ) 1 :=
    ⟨radius_nonneg b u, lt_of_le_of_lt (ForecastChoice.deviation b u) (by norm_num)⟩
  have ht := mul_le_mul_of_nonneg_left (band_moment_bound b u)
    (mul_nonneg hw (sq_nonneg (factor f)))
  change _ ≤ plant.stage b u + entry f w b + expect plant (entry f w) b u
  rw [ForecastChoice.stage_info, rate]
  change _ ≤ gain + ForecastChoice.info (radius b u) + entry f w b + expect plant (entry f w) b u
  linarith only [expected_entry f w hf hw b u, ForecastChoice.info_lower _ hr, ht]

theorem rate_nonneg (f w : ℝ) (hl : w*(factor f)^2 ≤ 16/9) : 0 ≤ rate f w := by
  unfold rate
  linarith only [hl]

theorem lower_step (f w : ℝ) (hf : 1/2 ≤ f) (hw : 0 ≤ w)
    (hl : w*(factor f)^2 ≤ 16/9) (b : State) (u : Intensity) :
    gain + entry f w b ≤ step (reduced f w) (entry f w) b u :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (rate_nonneg f w hl) (sq_nonneg _)))
    (lower_spread f w hf hw b u)

def penalty (f w : ℝ) (b : State) (a : Intensity × ℝ) :=
  rate f w * (radius b a.1)^2 + w * (a.2 - position f (mass b))^2

theorem penalty_nonneg (f w : ℝ) (hw : 0 ≤ w) (hl : w*(factor f)^2 ≤ 16/9)
    (b : State) (a : Intensity × ℝ) : 0 ≤ penalty f w b a :=
  add_nonneg (mul_nonneg (rate_nonneg f w hl) (sq_nonneg _)) (mul_nonneg hw (sq_nonneg _))

theorem step_penalty (f w : ℝ) (hf : 1/2 ≤ f) (hw : 0 ≤ w)
    (b : State) (a : Intensity × ℝ) :
    penalty f w b a ≤ gap (joint f w) gain (entry f w) b a := by
  have he : step (joint f w) (entry f w) b a = step (reduced f w) (entry f w) b a.1 +
      w * (loss f (mass b) a.2 - net f (mass b)) :=
    MarketControl.step_gap plant mass f w _ _ _
  rw [penalty, gap, he]
  linarith only [lower_spread f w hf hw b a.1,
    mul_le_mul_of_nonneg_left (strong_gap f (mass b) a.2 (by linarith)) hw]

/-- An arbitrary history-dependent strategy pays the cumulative
prediction and sizing terms up to the initial credit. Both terms
are nonnegative in the certified region. -/
theorem joint_lower (f w : ℝ) (hf : 1/2 ≤ f) (hw : 0 ≤ w)
    (π : Policy State (Intensity × ℝ) Bool) (n : ℕ) (b : State) :
    n*gain + entry f w b + bill (joint f w) (penalty f w) π 0 n [] b ≤
      total (joint f w) π n b := by
  let M := joint f w
  let v := entry f w
  have ha := bill_mono M M.stage M.stage π v 0 (fun _ _ ↦ le_rfl)
    (entry_nonpos f w (by linarith) hw) n [] b
  rw [telescope M gain] at ha
  have ht := bill_mono M (penalty f w) (gap M gain v) π 0 0
    (fun h c ↦ step_penalty f w hf hw c (π h c)) (fun _ ↦ le_rfl) n [] b
  change n*gain + v b + bill M (penalty f w) π 0 n [] b ≤ bill M M.stage π 0 n [] b
  linarith only [ha,ht]

theorem paired_total (f w : ℝ) (n : ℕ) (b : State) :
    total (joint f w) (feedback (paired f myopic)) n b =
      total (reduced f w) (feedback myopic) n b :=
  MarketControl.stationary_total plant mass f w myopic b n

/-- Even when this policy is suboptimal the total exposure benefit
along its trajectory is bounded in expectation, uniformly in time. -/
theorem myopic_bounds (f w : ℝ) (hf : 1/2 ≤ f) (hw : 0 ≤ w) (n : ℕ) (b : State) :
    n*gain + (-w * band b) ≤ total (reduced f w) (feedback myopic) n b ∧
      total (reduced f w) (feedback myopic) n b ≤ n*gain + potential b := by
  let M := reduced f w
  let π := feedback (Y := Bool) myopic
  let v := fun c : State ↦ -w * band c
  have hf' : 0 ≤ f := by linarith
  have hs (c : State) : gain + v c ≤ step M v c (myopic c) := by
    have he : expect M v c (myopic c) = -w * (3/20 * band c) := by
      rw [← band_decay, expect, expect, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ mul_left_comm _ _ _)
    have ht := pow_le_pow_left₀ (abs_nonneg _) (position_band f hf c) 2
    rw [sq_abs] at ht
    obtain ⟨hx,hy⟩ := band_bounds c
    have hp : (position f (mass c))^2 + 3/20 * band c ≤ band c := by
      linarith only [ht, hx, mul_le_mul_of_nonneg_left hy hx]
    rw [step, he]
    change gain + -w * band c ≤ plant.stage c (myopic c) + w * net f (mass c) + _
    rw [net_eq _ _ hf']
    linarith only [floor_cost c (myopic c), mul_le_mul_of_nonneg_left hp hw]
  constructor
  · have hv (c : State) : v c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (band_bounds _).1
    have ha := bill_mono M M.stage M.stage π v 0 (fun _ _ ↦ le_rfl) hv n [] b
    rw [telescope M gain] at ha
    have ht := bill_mono M 0 (gap M gain v) π 0 0
      (fun _ c ↦ sub_nonneg.mpr (hs c)) (fun _ ↦ le_rfl) n [] b
    rw [bill_zero] at ht
    change n*gain + v b ≤ bill M M.stage π 0 n [] b
    linarith only [ht,ha]
  have hu (c : State) : step M potential c (myopic c) ≤ gain + potential c := by
    apply le_trans _ (drift c)
    change plant.stage c (myopic c) + entry f w c + expect plant potential c (myopic c) ≤
      plant.stage c (myopic c) + expect plant potential c (myopic c)
    linarith only [entry_nonpos f w hf' hw c]
  simpa only [sub_zero] using upper M gain 0 potential (fun c ↦ (potential_bounds c).1)
    π (fun _ c ↦ hu c) n b

theorem myopic_limit (f w : ℝ) (hf : 1/2 ≤ f) (hw : 0 ≤ w) (b : State) :
    Tendsto (average (reduced f w) (feedback myopic) b) atTop (𝓝 gain) :=
  limit_of_bounds _ gain (-w * band b) (potential b) _ b
    (fun n ↦ (myopic_bounds f w hf hw n b).1) (fun n ↦ (myopic_bounds f w hf hw n b).2)

theorem paired_limit (f w : ℝ) (hf : 1/2 ≤ f) (hw : 0 ≤ w) (b : State) :
    Tendsto (average (joint f w) (feedback (paired f myopic)) b) atTop (𝓝 gain) := by
  unfold average
  simp only [paired_total]
  exact myopic_limit f w hf hw b

theorem idle_region (f w : ℝ) (hf : 1/2 ≤ f) (hw : 0 ≤ w)
    (hl : w*(factor f)^2 ≤ 16/9) : value f w = gain := by
  have hf' : 0 ≤ f := by linarith
  obtain ⟨h,k,S⟩ := solved f w hf' hw
  let b := SensorLimit.center
  refine le_antisymm (gain_le_limit S _ b _ (myopic_limit f w hf hw b)) ?_
  apply le_of_tendsto_of_tendsto' (affine_limit gain (entry f w b - 0)) (optimal_average S b)
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [← add_sub_assoc]
  exact lower _ gain 0 _ (entry_nonpos f w hf' hw) (lower_step f w hf hw hl) _ n b

theorem value_idle (f w : ℝ) (hf : 1/2 ≤ f) (hw : 0 ≤ w) (hl : w ≤ 16/9) :
    value f w = gain := by
  have hu : factor f ≤ 1 := max_le zero_le_one (by linarith only [hf])
  have ht := pow_le_pow_left₀ (show 0 ≤ factor f from le_max_left _ _) hu 2
  exact idle_region f w hf hw (by linarith only [hl,mul_le_mul_of_nonneg_left ht hw])

theorem flat_after (f : ℝ) (hf : 11/13 ≤ f) (b : State) (u : Intensity) (y : Bool) :
    position f (mass (plant.update b u y)) = 0 := by
  have hp := next_position f (by linarith) b u y
  dsimp only at hp
  rw [factor, max_eq_left (by linarith), zero_mul] at hp
  exact abs_nonpos_iff.mp hp

theorem value_flat (f w : ℝ) (hf : 11/13 ≤ f) (hw : 0 ≤ w) : value f w = gain := by
  apply idle_region f w (by linarith) hw
  rw [factor, max_eq_left (by linarith)]
  norm_num

/-- At fee one half the entire distance from the central interval
becomes the absolute trade size. The corrected cost of a step then
depends only on the distance of its prediction from one half. -/
def premium (w r : ℝ) := ForecastChoice.info r - w * (9*r^2 / (32*(1+r)))

theorem half_entry (w : ℝ) (b : State) : entry (1/2) w b = -w * (band b)^2 := by
  rw [entry, net_eq _ _ (by norm_num), ← sq_abs, position_half]
  ring

theorem half_step (w : ℝ) (b : State) (u : Intensity) :
    step (reduced (1/2) w) (entry (1/2) w) b u =
      gain + entry (1/2) w b + premium w (radius b u) := by
  have he : expect plant (entry (1/2) w) b u =
      -w * expect plant (fun c ↦ (band c)^2) b u := by
    rw [expect, expect, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [half_entry]; ring
  change plant.stage b u + entry (1/2) w b + expect plant (entry (1/2) w) b u = _
  rw [he, band_moment, ForecastChoice.stage_info, premium, radius]
  ring

theorem attainable (r : ℝ) (hr : r ≤ 1/10) (b : State) (hb : band b ≤ 5/2*r) :
    ∃ u : Intensity, radius b u = r := by
  have hc : Continuous (radius b) := by unfold radius signal; fun_prop
  apply intermediate_value_univ (myopic b) (ForecastChoice.push b) hc
  refine ⟨?_, hr.trans (ForecastChoice.push_far b)⟩
  rw [radius, displacement]
  linarith only [hb]

theorem invariant (b : State) (u : Intensity) (y : Bool) :
    band (plant.update b u y) ≤ 5/2 * radius b u := by
  apply (next_band b u y).trans
  have hp := radius_nonneg b u
  rw [NonlinearFeedback.excess, div_le_iff₀ (by positivity)]
  nlinarith only [hp, sq_nonneg (radius b u)]

theorem band_continuous : Continuous band := by
  have ht : Continuous (fun b : State ↦ b.val true) := BeliefPOMDP.continuous_mass true
  exact continuous_const.max (((ht.sub continuous_const).abs).sub continuous_const)

/-- Inside a closed interval containing the uniform prior, every belief
admits the target radius and every possible successor stays inside.
Maximizing the bias difference on this interval avoids any assumption
that a stationary distribution exists or is unique. -/
theorem probe_upper (w : ℝ) (hw : 0 ≤ w) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) (1/10)) :
    value (1/2) w ≤ gain + premium w r := by
  let M := reduced (1/2) w
  let a := entry (1/2) w
  let K := {c : State | band c ≤ 5/2*r}
  have hn : K.Nonempty :=
    ⟨SensorLimit.center, by
      change band SensorLimit.center ≤ _
      rw [SensorLimit.center_band]
      exact mul_nonneg (by norm_num) hr.1⟩
  have hk : IsCompact K := (isClosed_le band_continuous continuous_const).isCompact
  obtain ⟨v,g,k,_,_,S⟩ := continuous_solution (1/2) w (by norm_num) hw SensorLimit.center
  have hc : Continuous (fun c ↦ v c - a c) := by
    apply v.continuous.sub
    exact continuous_const.mul (residual_lipschitz _ (by norm_num : (0:ℝ) ≤ 1/2)).continuous
  obtain ⟨b,hb,hmax⟩ := hk.exists_isMaxOn hn hc.continuousOn
  obtain ⟨u,hu⟩ := attainable r hr.2 b hb
  have he : expect M v b u ≤ expect M a b u + (v b - a b) := by
    unfold expect
    have hcst : ∑ y, M.observation b u y * (v b - a b) = v b - a b := by
      rw [← Finset.sum_mul, (M.observation b u).sum_one, one_mul]
    rw [← hcst, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    have hy : M.update b u y ∈ K := by
      change band (plant.update b u y) ≤ 5/2*r
      rw [← hu]
      exact invariant b u y
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ ((M.observation b u).nonneg y)
    have hy' : v (M.update b u y) - a (M.update b u y) ≤ v b - a b := hmax hy
    linarith only [hy']
  obtain ⟨_,_,T⟩ := solved (1/2) w (by norm_num) hw
  rw [unique_gain T b S]
  have hs : g + v b ≤ M.stage b u + expect M v b u := S.optimal b u
  have ht : M.stage b u + expect M a b u = gain + a b + premium w r := by
    rw [← hu]
    exact half_step w b u
  linarith only [hs,ht,he]

theorem premium_negative (w r : ℝ) (hr : r ∈ Set.Ioc (0:ℝ) (1/10))
    (hw : 16 < 9*w*(1-r)) : premium w r < 0 := by
  have hp := hr.1
  have ht : r ∈ Set.Ico (0:ℝ) 1 := ⟨hp.le, by linarith only [hr.2]⟩
  have hd := ForecastChoice.denom r ht
  apply sub_neg.mpr
  apply (ForecastChoice.info_upper r ht).trans_lt
  rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hx : 0 < r^2 * (1+r) := by positivity
  linarith only [mul_lt_mul_of_pos_right hw hx]

theorem strict_half (w : ℝ) (hw : 16/9 < w) : value (1/2) w < gain := by
  have hp : 0 < w := by linarith
  let r := min (1/10) ((9*w - 16)/(18*w))
  have hr : r ∈ Set.Ioc (0:ℝ) (1/10) :=
    ⟨lt_min (by norm_num) (div_pos (by linarith) (by positivity)), min_le_left _ _⟩
  have hu : 16 < 9*w*(1-r) := by
    have hk : r * (18*w) ≤ 9*w - 16 :=
      (le_div_iff₀ (by positivity : 0 < 18*w)).mp (min_le_right _ _)
    linarith only [hk,hw]
  linarith only [probe_upper w hp.le r ⟨hr.1.le, hr.2⟩, premium_negative w r hr hu]

/-- The boundary is exact at fee one half. -/
theorem half_phase (w : ℝ) (hw : 0 ≤ w) : value (1/2) w = gain ↔ w ≤ 16/9 := by
  refine ⟨fun he ↦ ?_, value_idle _ w le_rfl hw⟩
  exact le_of_not_gt fun h ↦ (strict_half w h).ne he

theorem half_reversal (w : ℝ) (hw : 16/9 < w) :
    ∃ (k : State → Intensity) (δ : ℝ), 0 < δ ∧ ∀ b,
      Tendsto (fun n ↦ average (joint (1/2) w) (feedback (paired (1/2) myopic)) b n -
        average (joint (1/2) w) (feedback (paired (1/2) k)) b n) atTop (𝓝 δ) := by
  have hp : 0 ≤ w := by linarith
  obtain ⟨k, hk⟩ := average_optimum (1/2) w (by norm_num) hp
  exact ⟨k, _, sub_pos.mpr (strict_half w hw), fun b ↦
    (paired_limit (1/2) w le_rfl hp b).sub (hk b).1⟩

end

end FilterActions.MarketIdle
