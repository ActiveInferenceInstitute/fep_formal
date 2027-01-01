module
public import FepSketches.compositions.nonlinear_sensor
public import FepSketches.compositions.belief_control

@[expose] public section

/-!
# An exact feedback law on the full binary belief simplex

The distance to the interval [1/4,3/4] orders the values of all finite
horizons with zero terminal cost. For a given prediction only the more
likely reading can leave that interval. Both its probability and its
resulting distance increase with the prediction's distance from 1/2.
This proves that the unique one-step control remains optimal under
replanning, including the infinite discounted horizon.
-/

namespace FEPComposed.NonlinearFeedback

open FEP FEP.FiniteInformation FEPComposed.ContinuousGate FEPComposed.BeliefPOMDP
open FEPComposed.NonlinearSensor FEPComposed.CompactControl FEPComposed.BeliefControl
open Filter
open scoped Topology

noncomputable section

abbrev State := Belief Bool

/-- The more probable reading. At equality either label is valid. -/
def outward (b : State) (u : Intensity) : Bool := decide (1 / 2 ≤ signal b u)

def radius (b : State) (u : Intensity) : ℝ := |signal b u - 1 / 2|

def weight (d : ℝ) : ℝ := 1 / 2 + d / 2

def excess (d : ℝ) : ℝ := 3 * d / (4 + 4 * d)

theorem radius_nonneg (b : State) (u : Intensity) : 0 ≤ radius b u := abs_nonneg _

theorem excess_mono {d e : ℝ} (hd : 0 ≤ d) (h : d ≤ e) : excess d ≤ excess e := by
  unfold excess
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem weight_mono {d e : ℝ} (h : d ≤ e) : weight d ≤ weight e := by
  unfold weight
  linarith

theorem radius_min (b : State) (u : Intensity) : radius b (myopic b) ≤ radius b u := by
  rcases projection_sign b u with ⟨h,k⟩ | ⟨h,k⟩
  · unfold response at h k
    unfold radius
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · unfold response at h k
    unfold radius
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

variable (β : ℝ) (h0 : 0 ≤ β) (h1 : β < 1)

theorem outward_mass (b : State) (u : Intensity) :
    report (system β h0 h1) b u (outward b u) = weight (radius b u) := by
  unfold outward weight radius
  by_cases h : 1 / 2 ≤ signal b u
  · rw [decide_eq_true h, report_true, abs_of_nonneg (sub_nonneg.mpr h)]
    unfold response
    ring
  · rw [decide_eq_false h, report_false, abs_of_nonpos (sub_nonpos.mpr (not_le.mp h).le)]
    unfold response
    ring

theorem outward_distance (b : State) (u : Intensity) :
    band (posterior (system β h0 h1) b u (outward b u)) = excess (radius b u) := by
  unfold band outward radius excess
  rw [bayes]
  obtain ⟨hl,hr⟩ := signal_bounds b u
  by_cases h : 1 / 2 ≤ signal b u
  · have hp : 0 < 1 + 2 * signal b u := by linarith
    have hk : 3 / 4 ≤ readout true (signal b u) :=
      (le_div_iff₀ hp).mpr (by linarith)
    rw [decide_eq_true h, abs_of_nonneg (by linarith), max_eq_right (by linarith),
      abs_of_nonneg (sub_nonneg.mpr h)]
    change 3 * signal b u / (1 + 2 * signal b u) - 1 / 2 - 1 / 4 = _
    have hd : 0 < 4 + 4 * (signal b u - 1 / 2) := by linarith
    rw [div_sub' hp.ne', div_sub' hp.ne', div_eq_div_iff hp.ne' hd.ne']
    ring
  · have hp : 0 < 3 - 2 * signal b u := by linarith
    have hk : readout false (signal b u) ≤ 1 / 4 :=
      (div_le_iff₀ hp).mpr (by linarith)
    rw [decide_eq_false h, abs_of_nonpos (by linarith), max_eq_right (by linarith),
      abs_of_nonpos (by linarith)]
    change -(signal b u / (3 - 2 * signal b u) - 1 / 2) - 1 / 4 = _
    have hd : 0 < 4 + 4 * -(signal b u - 1 / 2) := by linarith
    rw [neg_sub, sub_div' hp.ne', div_sub' hp.ne', div_eq_div_iff hp.ne' hd.ne']
    ring

theorem inward_distance (b : State) (u : Intensity) :
    band (posterior (system β h0 h1) b u (!(outward b u))) = 0 := by
  unfold band outward
  rw [bayes]
  apply max_eq_left
  apply sub_nonpos.mpr
  rw [abs_le]
  obtain ⟨hl,hr⟩ := signal_bounds b u
  by_cases h : 1 / 2 ≤ signal b u
  · rw [decide_eq_true h]
    have hp : 0 < 3 - 2 * signal b u := by linarith
    have hk : 1 / 4 ≤ readout false (signal b u) :=
      (le_div_iff₀ hp).mpr (by linarith)
    have hj : readout false (signal b u) ≤ 3 / 4 :=
      (div_le_iff₀ hp).mpr (by linarith)
    change -(1 / 4) ≤ readout false (signal b u) - 1 / 2 ∧
      readout false (signal b u) - 1 / 2 ≤ 1 / 4
    constructor <;> linarith
  · rw [decide_eq_false h]
    have hp : 0 < 1 + 2 * signal b u := by linarith
    have hk : 1 / 4 ≤ readout true (signal b u) :=
      (le_div_iff₀ hp).mpr (by linarith)
    have hj : readout true (signal b u) ≤ 3 / 4 :=
      (div_le_iff₀ hp).mpr (by linarith)
    change -(1 / 4) ≤ readout true (signal b u) - 1 / 2 ∧
      readout true (signal b u) - 1 / 2 ≤ 1 / 4
    constructor <;> linarith

/-- Relabel the more probable reading as true to compare asymmetric
predictions with the same uniform reference. -/
def orient (p : FiniteLaw Bool) (i : Bool) : FiniteLaw Bool where
  mass y := p (if y then i else !i)
  nonneg y := p.nonneg _
  sum_one := by cases i <;> simpa [Fintype.sum_bool, add_comm] using p.sum_one

theorem orient_risk (p : FiniteLaw Bool) (i : Bool) :
    finiteKL (orient p i) FiniteLaw.uniform = finiteKL p FiniteLaw.uniform := by
  cases i <;> simp [finiteKL, orient, FiniteLaw.uniform, add_comm]

theorem ordered_risk (p q : FiniteLaw Bool) (hp : ∀ y, 0 < p y)
    (hl : 1 / 2 ≤ p true) (h : p true ≤ q true) :
    finiteKL p FiniteLaw.uniform ≤ finiteKL q FiniteLaw.uniform := by
  apply sub_nonneg.mp
  rw [kl_tangent p q hp]
  refine add_nonneg (finiteKL_nonneg _ _)
    (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log (hp false) ?_)))
  rw [false_mass]
  linarith

theorem stage_mono {b c : State} {u v : Intensity} (h : radius b u ≤ radius c v) :
    (process (system β h0 h1)).stage b u ≤ (process (system β h0 h1)).stage c v := by
  rw [stage_kl, stage_kl, ← orient_risk _ (outward b u),
    ← orient_risk (report _ c v) (outward c v)]
  apply add_le_add_left
  apply ordered_risk
  · exact fun y ↦ report_pos (system β h0 h1) b u (if y then outward b u else !(outward b u))
  · change 1 / 2 ≤ report (system β h0 h1) b u (outward b u)
    rw [outward_mass, weight]
    linarith [radius_nonneg b u]
  · change report (system β h0 h1) b u (outward b u) ≤ report (system β h0 h1) c v (outward c v)
    rw [outward_mass, outward_mass]
    exact weight_mono h

/-- A value ordered by band distance is constant on the entire central
interval and agrees on reflected beliefs. -/
def Ordered (V : State → ℝ) : Prop := ∀ b c, band b ≤ band c → V b ≤ V c

def continuation (V : State → ℝ) (b : State) (u : Intensity) : ℝ :=
  ∑ y, report (system β h0 h1) b u y * V (posterior (system β h0 h1) b u y)

theorem pair_sum (p : FiniteLaw Bool) (f : Bool → ℝ) (i : Bool) :
    ∑ y, p y * f y = p i * f i + (1 - p i) * f (!i) := by
  cases i <;> simp [false_mass, add_comm]

theorem continuation_eq (V : State → ℝ) (b : State) (u : Intensity) :
    continuation β h0 h1 V b u =
      weight (radius b u) * V (posterior (system β h0 h1) b u (outward b u)) +
      (1 - weight (radius b u)) * V (posterior (system β h0 h1) b u (!(outward b u))) := by
  unfold continuation
  rw [pair_sum _ (fun y ↦ V (posterior (system β h0 h1) b u y)) (outward b u), outward_mass]

theorem continuation_mono {V : State → ℝ} (hV : Ordered V)
    {b c : State} {u v : Intensity} (h : radius b u ≤ radius c v) :
    continuation β h0 h1 V b u ≤ continuation β h0 h1 V c v := by
  rw [continuation_eq, continuation_eq]
  have hw : weight (radius b u) ∈ Set.Icc (0:ℝ) 1 := by
    rw [← outward_mass β h0 h1]
    exact FiniteLaw.mass_mem_Icc _ _
  have hh := hV (posterior (system β h0 h1) b u (outward b u))
    (posterior (system β h0 h1) c v (outward c v))
    (by rw [outward_distance, outward_distance]; exact excess_mono (radius_nonneg b u) h)
  have hl := hV (posterior (system β h0 h1) b u (!(outward b u)))
    (posterior (system β h0 h1) c v (!(outward c v)))
    (by rw [inward_distance, inward_distance])
  have hd := hV (posterior (system β h0 h1) c v (!(outward c v)))
    (posterior (system β h0 h1) c v (outward c v))
    (by rw [inward_distance]; exact le_max_left _ _)
  refine (add_le_add (mul_le_mul_of_nonneg_left hh hw.1)
    (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hw.2))).trans ?_
  linarith only [mul_nonneg (sub_nonneg.mpr (weight_mono h)) (sub_nonneg.mpr hd)]

open FEPComposed.DiscountedControl (Q backup Policy rollout feedback)

theorem Q_mono {V : State → ℝ} (hV : Ordered V)
    {b c : State} {u v : Intensity} (h : radius b u ≤ radius c v) :
    Q (process (system β h0 h1)) V b u ≤ Q (process (system β h0 h1)) V c v :=
  add_le_add (stage_mono β h0 h1 h)
    (mul_le_mul_of_nonneg_left (continuation_mono β h0 h1 hV h) h0)

/-- All ordered continuations preserve the immediate KL lower bound. -/
theorem regret {V : State → ℝ} (hV : Ordered V) (b : State) (u : Intensity) :
    finiteKL (report (system β h0 h1) b u) (report (system β h0 h1) b (myopic b)) ≤
      Q (process (system β h0 h1)) V b u - Q (process (system β h0 h1)) V b (myopic b) := by
  refine (myopic_regret β h0 h1 b u).trans ?_
  have hc := mul_le_mul_of_nonneg_left
    (continuation_mono β h0 h1 hV (radius_min b u)) h0
  unfold Q backup
  change _ ≤ _ + β * continuation β h0 h1 V b u - (_ + β * continuation β h0 h1 V b (myopic b))
  linarith only [hc]

theorem unique_choice {V : State → ℝ} (hV : Ordered V) (b : State) (u : Intensity)
    (h : Q (process (system β h0 h1)) V b u ≤
      Q (process (system β h0 h1)) V b (myopic b)) : u = myopic b := by
  have hc := mul_le_mul_of_nonneg_left
    (continuation_mono β h0 h1 hV (radius_min b u)) h0
  apply (myopic_unique β h0 h1 b u).mp
  refine le_antisymm ?_ (myopic_min β h0 h1 b u)
  unfold Q backup at h
  change (process (system β h0 h1)).stage b u + β * continuation β h0 h1 V b u ≤
    (process (system β h0 h1)).stage b (myopic b) +
      β * continuation β h0 h1 V b (myopic b) at h
  linarith only [h, hc]

theorem selected {V : C(State, ℝ)} (hV : Ordered V) (b : State) :
    select (process (system β h0 h1)) (regular _) V b = myopic b := by
  apply unique_choice β h0 h1 hV
  rw [← bellman_eq]
  exact bellman_le _ _ _ _ _

theorem preserves {V : C(State, ℝ)} (hV : Ordered V) :
    Ordered (bellman (process (system β h0 h1)) (regular _) V) := by
  intro b c h
  rw [bellman_eq, bellman_eq, selected β h0 h1 hV, selected β h0 h1 hV]
  apply Q_mono β h0 h1 hV
  unfold radius
  rw [displacement, displacement]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

def horizon (n : ℕ) : C(State, ℝ) :=
  (bellman (process (system β h0 h1)) (regular _))^[n] 0

theorem horizon_ordered (n : ℕ) : Ordered (horizon β h0 h1 n) := by
  induction n with
  | zero => exact fun _ _ _ ↦ le_rfl
  | succ n ih =>
    unfold horizon
    rw [Function.iterate_succ_apply']
    exact preserves β h0 h1 ih

theorem value_ordered : Ordered (cost (system β h0 h1)) := by
  intro b c h
  have ht := iterate_tendsto (process (system β h0 h1)) (regular _) 0
  exact le_of_tendsto_of_tendsto'
    ((continuous_eval_const b).continuousAt.tendsto.comp ht)
    ((continuous_eval_const c).continuousAt.tendsto.comp ht)
    (fun n ↦ horizon_ordered β h0 h1 n b c h)

/-- There are n future decisions after this action. -/
theorem finite_unique (n : ℕ) (b : State) (u : Intensity) :
    Q (process (system β h0 h1)) (horizon β h0 h1 n) b u =
      horizon β h0 h1 (n+1) b ↔ u = myopic b := by
  have hs := horizon_ordered β h0 h1 n
  have he : horizon β h0 h1 (n+1) b =
      Q (process (system β h0 h1)) (horizon β h0 h1 n) b (myopic b) := by
    unfold horizon at hs ⊢
    rw [Function.iterate_succ_apply', bellman_eq, selected β h0 h1 hs]
  rw [he]
  exact ⟨fun h ↦ unique_choice β h0 h1 hs b u h.le, fun h ↦ by rw [h]⟩

/-- Finite-horizon replanning is the same feedback at every history. -/
theorem finite_feedback (n : ℕ) :
    finitePolicy (process (system β h0 h1)) (regular _) 0 n = feedback myopic := by
  funext h b
  exact selected β h0 h1 (horizon_ordered β h0 h1 (n - (h.length + 1))) b

theorem finite_cost (n : ℕ) (b : State) :
    rollout (process (system β h0 h1)) (feedback myopic) 0 n [] b =
      horizon β h0 h1 n b := by
  rw [← finite_feedback β h0 h1 n]
  exact finite_attains _ _ 0 n n [] b (by simp)

/-- The same formula is optimal for every discount in [0,1). -/
theorem stationary_feedback : act (system β h0 h1) = myopic := by
  funext b
  exact selected β h0 h1 (value_ordered β h0 h1) b

theorem discounted_unique (b : State) (u : Intensity) :
    score (system β h0 h1) (cost (system β h0 h1)) b u = cost (system β h0 h1) b ↔
      u = myopic b := by
  have h := FEPComposed.BeliefControl.attained (system β h0 h1) b
  rw [stationary_feedback, score_eq] at h
  rw [score_eq, h]
  exact ⟨fun e ↦ unique_choice β h0 h1 (value_ordered β h0 h1) b u e.le,
    fun e ↦ by rw [e]⟩

theorem continuous_feedback : Continuous myopic := by
  have h : Continuous (act (system 0 le_rfl zero_lt_one)) := by
    apply continuous_act
    intro b u hu
    rw [stationary_feedback]
    exact (discounted_unique 0 le_rfl zero_lt_one b u).mp hu
  rwa [stationary_feedback] at h

theorem optimal_limit (b : State) :
    Tendsto (fun n ↦ rollout (process (system β h0 h1)) (feedback myopic) 0 n [] b)
      atTop (𝓝 (cost (system β h0 h1) b)) := by
  rw [← stationary_feedback β h0 h1]
  exact achieves _ b

/-- Irrespective of later actions, a wrong initial action costs at least
its immediate EFE gap at every positive horizon. -/
theorem finite_penalty (π : Policy State Intensity Bool) (b : State) (n : ℕ) :
    let M := process (system β h0 h1)
    M.stage b (π [] b) - M.stage b (myopic b) ≤
      rollout M π 0 (n+1) [] b - rollout M (feedback myopic) 0 (n+1) [] b := by
  intro M
  have ho := horizon_ordered β h0 h1 n
  have hc := mul_le_mul_of_nonneg_left
    (continuation_mono β h0 h1 ho (radius_min b (π [] b))) h0
  have hq : Q M (horizon β h0 h1 n) b (π [] b) ≤ rollout M π 0 (n+1) [] b := by
    rw [rollout]
    exact sub_nonpos.mp ((FEPComposed.DiscountedControl.backup_sub_le M b (π [] b) _ _ 0
      (fun y ↦ sub_nonpos.mpr (iterate_le_rollout M (regular _) π 0 n [(b,π [] b,y)]
        (M.update b (π [] b) y)))).trans_eq (mul_zero _))
  have he : rollout M (feedback myopic) 0 (n+1) [] b =
      Q M (horizon β h0 h1 n) b (myopic b) :=
    (finite_cost β h0 h1 (n+1) b).trans
      ((finite_unique β h0 h1 n b (myopic b)).mpr rfl).symm
  rw [he]
  refine le_trans ?_ (sub_le_sub hq le_rfl)
  unfold Q backup
  change _ ≤ M.stage b (π [] b) + β * continuation β h0 h1 (horizon β h0 h1 n) b (π [] b) -
    (M.stage b (myopic b) + β * continuation β h0 h1 (horizon β h0 h1 n) b (myopic b))
  linarith only [hc]

/-- The first-action lower bound persists against arbitrary history policies
in the infinite discounted objective. -/
theorem policy_penalty (π : Policy State Intensity Bool) (b : State) :
    let M := process (system β h0 h1)
    ∃ r : ℝ, Tendsto (fun n ↦ rollout M π 0 n [] b) atTop (𝓝 r) ∧
      M.stage b (π [] b) - M.stage b (myopic b) ≤ r - cost (system β h0 h1) b := by
  intro M
  obtain ⟨r, _, ht⟩ := competes (system β h0 h1) π b
  refine ⟨r, ht, ge_of_tendsto (ht.sub (optimal_limit β h0 h1 b)) ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  cases n with
  | zero => omega
  | succ n => exact finite_penalty β h0 h1 π b n

/-- Equality of limiting costs forces the same first command. This makes
no claim about the competitor's actions at unreachable histories. -/
theorem policy_strict (π : Policy State Intensity Bool) (b : State)
    (hne : π [] b ≠ myopic b) :
    ∃ r : ℝ, Tendsto (fun n ↦ rollout (process (system β h0 h1)) π 0 n [] b) atTop (𝓝 r) ∧
      cost (system β h0 h1) b < r := by
  obtain ⟨r,ht,h⟩ := policy_penalty β h0 h1 π b
  have hs := lt_of_le_of_ne (myopic_min β h0 h1 b (π [] b))
    (fun he ↦ hne ((myopic_unique β h0 h1 b (π [] b)).mp he.symm))
  exact ⟨r, ht, sub_pos.mp ((sub_pos.mpr hs).trans_le h)⟩

end

end FEPComposed.NonlinearFeedback
