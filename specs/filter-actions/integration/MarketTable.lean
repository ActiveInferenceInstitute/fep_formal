import SensorTable

/-!
# Finite memory for joint sensing and signed exposure

After initialization the device reads only the reports. The same table
chooses both the sensing intensity and the signed position. A uniform
bound holds on each realized position error. The cost comparison is in
expectation and includes both the sensing objective and the fee-adjusted
round-trip loss. Table entries can be real and depend on a bias optimizer.
-/

namespace FilterActions.MarketTable

open FEPComposed FEPComposed.AverageControl FEPComposed.ContinuousGate
open FEPComposed.DiscountedControl (Policy)
open FEPComposed.MarketSensor
open FilterActions.BeliefTable FilterActions.MemorySensor
open FilterActions.SensorTable (radius error balance start centered_bound error_limit)
open Filter
open scoped Topology

noncomputable section

abbrev Act := Intensity × ℝ
abbrev Device (n : ℕ) := Table (Fin (n+1)) Act Bool

variable (f w : ℝ)

def device (k : State → Intensity) (n : ℕ) (hn : 0 < n) : Device n :=
  BeliefTable.compile (joint f w) (point n hn) (index n) (paired f k)

theorem joint_contract (b c : State) (a : Act) (y : Bool) :
    dist ((joint f w).update b a y) ((joint f w).update c a y) ≤ 30/49 * dist b c :=
  contract w b c a.1 y

theorem size_error (hf : 0 ≤ f) (b c : State) :
    MarketHedge.loss f (mass b) (MarketHedge.position f (mass c)) - MarketHedge.net f (mass b)
      ≤ dist b c ^ 2 := by
  rw [SensorStability.belief_dist, sq_abs]
  exact MarketHedge.forecast_gap f (mass b) (mass c) hf

variable (hf : 0 ≤ f) (hw : 0 ≤ w)

include hf hw in
theorem local_cost (v : State → ℝ) (k : State → Intensity) (b c : State) :
    step (joint f w) v b (paired f k c) ≤
      step (reduced f w) v b (k c) + w * dist b c ^ 2 := by
  rw [joint, MarketControl.step_gap]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (size_error f hf b c) hw)

include hf in
theorem certificate {g : ℝ} {v : State → ℝ} {k : State → Intensity}
    (hv : LipschitzWith (bound w hw) v) (P : Solution (reduced f w) g v k)
    (n : ℕ) (hn : 0 < n) :
    Certificate (device f w k n hn) (joint f w)
      (fun b j ↦ dist b (point n hn j) ≤ radius n) v (g + error w (bound w hw) n) := by
  apply certify _ _ _ _ (30/49) _ _ (by norm_num) (balance n).le
    (round_bound n hn) (joint_contract f w)
  intro b c h
  apply (local_cost f w hf hw v k b c).trans
  have ht := feedback_error _ (stable f w hf hw) hv P b c
  have hl := mul_le_mul_of_nonneg_left h
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (bound w hw).coe_nonneg)
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h 2) hw
  unfold error
  linarith only [ht, hl, hs]

/-- The true posterior is tracked only to evaluate the table. Its index
transition uses the old index and the report alone. -/
def evolve {n : ℕ} (T : Device n) (s : State × Fin (n+1)) (y : Bool) :
    State × Fin (n+1) :=
  ((joint f w).update s.1 (T.action s.2) y, T.next s.2 y)

theorem report_index {n : ℕ} (T : Device n) (s : State × Fin (n+1)) (ys : List Bool) :
    (ys.foldl (evolve f w T) s).2 = run T s.2 ys := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih => exact ih (evolve f w T s y)

theorem track (k : State → Intensity) (n : ℕ) (hn : 0 < n)
    (s : State × Fin (n+1)) (hs : dist s.1 (point n hn s.2) ≤ radius n) (ys : List Bool) :
    let z := ys.foldl (evolve f w (device f w k n hn)) s
    dist z.1 (point n hn z.2) ≤ radius n := by
  induction ys generalizing s with
  | nil => exact hs
  | cons y ys ih =>
    let a := (device f w k n hn).action s.2
    let c := (joint f w).update (point n hn s.2) a y
    apply ih (evolve f w (device f w k n hn) s y)
    exact (dist_triangle _ c _).trans ((add_le_add
      ((joint_contract f w _ _ a y).trans (mul_le_mul_of_nonneg_left hs (by norm_num)))
      (round_bound n hn c)).trans_eq (balance n))

include hf in
/-- If the true posterior is sufficiently far from the two fee thresholds
the table agrees with the exact decision to trade or stay flat. -/
theorem pathwise (k : State → Intensity) (n : ℕ) (hn : 0 < n)
    (b : State) (ys : List Bool) :
    let T := device f w k n hn
    let x := mass (ys.foldl (evolve f w T) (b, index n b)).1
    let q := (T.action (run T (index n b) ys)).2
    |q - MarketHedge.position f x| ≤ radius n ∧
    MarketHedge.loss f x q - MarketHedge.net f x ≤ radius n ^ 2 ∧
    (|2*x - 1| + 2*radius n ≤ f → q = 0) ∧
    (f + 2*radius n < |2*x - 1| → q ≠ 0) := by
  intro T x q
  let s : State × Fin (n+1) := (b, index n b)
  let z := ys.foldl (evolve f w T) s
  let c := point n hn z.2
  have h : dist z.1 c ≤ radius n := track f w k n hn s (start n hn b) ys
  have he : q = MarketHedge.position f (mass c) := by
    have hi : z.2 = run T (index n b) ys := report_index f w T s ys
    unfold q
    rw [← hi]
    rfl
  have hm : |x - mass c| ≤ radius n := by rw [SensorStability.belief_dist] at h; exact h
  have ha : |(2*x - 1) - (2*mass c - 1)| ≤ 2*radius n := by
    rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hm zero_le_two
  have hr := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans ha)
  rw [he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (MarketHedge.position_lipschitz f _ _ hf).trans ((abs_sub_comm _ _).trans_le hm)
  · exact (size_error f hf z.1 c).trans (pow_le_pow_left₀ dist_nonneg h 2)
  · intro hlo
    exact MarketHedge.flat f _ (by linarith only [hlo,hr.1])
  · intro hhi hzero
    linarith only [hhi, hr.2, (MarketHedge.no_trade f _ hf).mp hzero]

include hw in
/-- Repricing an exposure of size at most one half increases its step
cost by at most half the positive fee change, scaled by the loss weight. -/
theorem step_fee (d : ℝ) (v : State → ℝ) (b : State) (a : Act) (ha : |a.2| ≤ 1/2) :
    step (joint d w) v b a ≤ step (joint f w) v b a + w * max 0 (d - f) / 2 := by
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul (le_max_right 0 (d - f)) ha (abs_nonneg _) (le_max_left _ _)) hw
  simp only [step, expect, joint, MarketControl.joint, MarketHedge.loss]
  linarith only [hh]

include hw in
/-- The comparison policy need not have bounded positions. For its lower
bound, first optimize the exposure at the actual fee, which is bounded.
The nominal optimality inequality then applies at that exposure. -/
theorem lower_fee (d : ℝ) (hd : 0 ≤ d) {g : ℝ} {v : State → ℝ} {l : State → Act}
    (S : Solution (joint f w) g v l) (b : State) (a : Act) :
    (g - w * max 0 (f - d) / 2) + v b ≤ step (joint d w) v b a := by
  let u : Act := (a.1, MarketHedge.position d (mass b))
  have h := step_fee d w hw f v b u (MarketHedge.position_bound d _ hd (mass_mem b))
  have hp : step (joint d w) v b u ≤ step (joint d w) v b a := by
    rw [joint, MarketControl.step_gap, MarketControl.step_gap]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub (MarketHedge.minimum d _ _ hd) le_rfl) hw)
  linarith only [S.optimal b u, h, hp]

include hf hw in
theorem reprice {g : ℝ} {v : State → ℝ} {k : State → Intensity}
    (n : ℕ) (hn : 0 < n)
    (C : Certificate (device f w k n hn) (joint f w)
      (fun b j ↦ dist b (point n hn j) ≤ radius n) v g) (d : ℝ) :
    Certificate (device f w k n hn) (joint d w)
      (fun b j ↦ dist b (point n hn j) ≤ radius n) v (g + w * max 0 (d - f) / 2) := by
  refine ⟨C.invariant, ?_⟩
  intro b i hi
  apply (step_fee f w hw d v b ((device f w k n hn).action i)
    (MarketHedge.position_bound f _ hf (mass_mem (point n hn i)))).trans
  exact (add_le_add (C.bound b i hi) le_rfl).trans_eq (add_right_comm _ _ _)

include hf in
/-- A table designed for a nominal fee works at any nonnegative settlement
fee. The two one-sided errors sum to half the absolute difference times
the loss weight. No redesign or observation of the settlement is needed. -/
theorem robust_memory :
    let K : ℝ := bound w hw
    ∃ T : ∀ n : ℕ, 0 < n → Device n, ∀ n hn b t,
      let π : Policy State Act Bool := control (T n hn) (index n b)
      (∀ d : ℝ, 0 ≤ d → ∀ σ, total (joint d w) π t b - total (joint d w) σ t b ≤
        t * (error w K n + w * |f - d| / 2) + K) ∧
      |total (joint f w) π t b - t * value f w| ≤ t * error w K n + K := by
  let K := bound w hw
  obtain ⟨v,g,k,hz,hv,P⟩ := continuous_solution f w hf hw SensorLimit.center
  obtain ⟨_,_,Q⟩ := solved f w hf hw
  have he := unique_gain P SensorLimit.center Q
  have S : Solution (joint f w) g v (paired f k) :=
    MarketControl.transfer NonlinearAverage.plant mass f w hf hw P
  have hL (b : State) := (abs_le.mp (centered_bound K v hz hv b)).1
  have hR (b : State) := (abs_le.mp (centered_bound K v hz hv b)).2
  refine ⟨device f w k, ?_⟩
  intro n hn b t
  have H := certificate f w hf hw hv P n hn
  let π : Policy State Act Bool := control (device f w k n hn) (index n b)
  have hb := start n hn b
  constructor
  · intro d hd σ
    have hu := total_bound (reprice f w hf hw n hn H d) (index n b) b hb _ hL t
    have hl := lower (joint d w) _ _ _ hR (lower_fee f w hw d hd S) σ t b
    have he : max 0 (f - d) + max 0 (d - f) = |f - d| := by
      rcases le_total f d with he | he
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]
        ring
      rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg (by linarith),
        add_zero]
    rw [← he]
    linarith only [hu, hl]
  rw [abs_le, ← he]
  have h₁ := lower _ _ _ _ hR S.optimal π t b
  have h₂ := total_bound H (index n b) b hb _ hL t
  have h₃ : 0 ≤ (t:ℝ) * error w K n := by
    unfold error radius
    positivity
  constructor <;> linarith only [h₁,h₂,h₃,hL b,hR b]

include hf in
/-- One controller per resolution competes with every full-history
strategy at every horizon. The same error covers the optimal average. -/
theorem finite_memory :
    let K : ℝ := bound w hw
    ∃ T : ∀ n : ℕ, 0 < n → Device n, ∀ n hn b t,
      let π : Policy State Act Bool := control (T n hn) (index n b)
      (∀ σ, total (joint f w) π t b - total (joint f w) σ t b ≤ t * error w K n + K) ∧
      |total (joint f w) π t b - t * value f w| ≤ t * error w K n + K := by
  obtain ⟨T, hT⟩ := robust_memory f w hf hw
  refine ⟨T, fun n hn b t ↦ ⟨?_, (hT n hn b t).2⟩⟩
  simpa only [sub_self, abs_zero, mul_zero, zero_div, add_zero] using (hT n hn b t).1 f hf

include hw in
/-- Table entries may be chosen for the fee in effect at the start of
each run. The convergence rate needs no upper bound on those fees. -/
theorem uniform_refinement :
    ∃ T : ∀ f : ℝ, 0 ≤ f → ∀ n : ℕ, 0 < n → Device n,
      ∀ (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) (N t : ℕ → ℕ) (hp : ∀ k, 0 < N k),
      Tendsto N atTop atTop → Tendsto t atTop atTop → ∀ b : ℕ → State,
      Tendsto (fun j ↦ dist (average (joint (F j) w)
        (control (T (F j) (hF j) (N j) (hp j)) (index (N j) (b j))) (b j) (t j))
          (value (F j) w)) atTop (𝓝 0) := by
  choose T hT using fun (f : ℝ) (hf : 0 ≤ f) ↦ finite_memory f w hf hw
  refine ⟨T, ?_⟩
  intro F hF N t hp hN ht b
  let K : ℝ := bound w hw
  have hc := ((error_limit w K).comp hN).add
    ((tendsto_const_div_atTop_nhds_zero_nat K).comp ht)
  rw [add_zero] at hc
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) _ hc
  filter_upwards [ht.eventually (eventually_gt_atTop (0:ℕ))] with j hj
  have hr : (0:ℝ) < t j := by exact_mod_cast hj
  rw [Real.dist_eq, average, div_sub' hr.ne', abs_div, abs_of_pos hr, div_le_iff₀ hr]
  apply (hT (F j) (hF j) (N j) (hp j) (b j) (t j)).2.trans
  simp only [Function.comp_apply]
  field_simp
  linarith

include hf hw in
theorem simultaneous_limit :
    ∃ T : ∀ n : ℕ, 0 < n → Device n, ∀ (N t : ℕ → ℕ) (hp : ∀ k, 0 < N k),
      Tendsto N atTop atTop → Tendsto t atTop atTop → ∀ b : ℕ → State,
      Tendsto (fun j ↦ average (joint f w)
        (control (T (N j) (hp j)) (index (N j) (b j))) (b j) (t j))
          atTop (𝓝 (value f w)) := by
  obtain ⟨T, hT⟩ := uniform_refinement w hw
  refine ⟨T f hf, ?_⟩
  intro N t hp hN ht b
  rw [tendsto_iff_dist_tendsto_zero]
  exact hT (fun _ ↦ f) (fun _ ↦ hf) N t hp hN ht b

end

end FilterActions.MarketTable
