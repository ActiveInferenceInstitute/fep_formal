module
public import FepSketches.compositions.vanishing_discount
public import FepSketches.compositions.gain_bounds

@[expose] public section

/-!
# From stability of filtering to average-cost control

The hypotheses concern the stage and the *report-weighted* next value
for a fixed action. The latter bound accounts for changes in the report
probabilities. These local inequalities certify a common Lipschitz
constant for all finite iterations and every discount. No restart,
recurrence of a particular belief, or convergence of selectors is used.
-/

namespace FEPComposed.AverageLimit

open FEPComposed.DiscountedControl (Model Q feedback Policy)
open FEPComposed.CompactControl FEPComposed.VanishingDiscount
open Filter
open scoped Topology NNReal

noncomputable section

variable {B U Y : Type*} [MetricSpace B] [Fintype Y] (M : Model B U Y)

/-- K can for example be taken as L/(1-r) when 0 ≤ r < 1. -/
structure Stable (L r K : ℝ≥0) : Prop where
  budget : (L:ℝ) + r * (K:ℝ) ≤ K
  stage : ∀ b c a, |M.stage b a - M.stage c a| ≤ L * dist b c
  filter : ∀ (v : B → ℝ), LipschitzWith K v → ∀ b c a,
    |AverageControl.expect M v b a - AverageControl.expect M v c a| ≤
      r * (K:ℝ) * dist b c

variable {L r K : ℝ≥0} (S : Stable M L r K)

include S in
theorem Q_lipschitz (v : B → ℝ) (hv : LipschitzWith K v) (b c : B) (a : U) :
    |Q M v b a - Q M v c a| ≤ K * dist b c := by
  change |(M.stage b a + M.discount * AverageControl.expect M v b a) -
    (M.stage c a + M.discount * AverageControl.expect M v c a)| ≤ _
  rw [add_sub_add_comm, ← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg M.nonneg]
  have h := (mul_le_of_le_one_left (abs_nonneg _) M.lt_one.le).trans (S.filter v hv b c a)
  apply (add_le_add (S.stage b c a) h).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right S.budget dist_nonneg

variable [TopologicalSpace U] [CompactSpace U] [Nonempty U] (R : Regular M)

include S in
theorem preserves (v : C(B, ℝ)) (hv : LipschitzWith K v) :
    LipschitzWith K (bellman M R v) := by
  have h (b c : B) : bellman M R v b - bellman M R v c ≤ K * dist b c := by
    rw [bellman_eq M R v c]
    exact (sub_le_sub (bellman_le M R v b _) le_rfl).trans
      ((le_abs_self _).trans (Q_lipschitz M S v hv b c _))
  apply LipschitzWith.of_dist_le_mul
  intro b c
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨h b c, by rw [dist_comm]; exact h c b⟩

include S in
theorem finite_bound (n : ℕ) : LipschitzWith K ((bellman M R)^[n] 0) := by
  induction n with
  | zero =>
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (0:ℝ) 0 ≤ _
    rw [dist_self]
    exact mul_nonneg K.coe_nonneg dist_nonneg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact preserves M S R _ ih

variable [CompactSpace B]

include S in
theorem value_bound : LipschitzWith K (value M R) := by
  have ht (b : B) := ((continuous_eval_const b).tendsto _).comp (iterate_tendsto M R 0)
  apply LipschitzWith.of_dist_le_mul
  intro b c
  exact le_of_tendsto ((ht b).dist (ht c))
    (Eventually.of_forall fun n ↦ (finite_bound M S R n).dist_le_mul b c)

include S in
theorem uniform_bound (d : ℝ) (hd : 0 ≤ d) (hl : d < 1) :
    LipschitzWith K (discounted M R d hd hl) :=
  value_bound (reprice M d hd hl)
    (show Stable (reprice M d hd hl) L r K from ⟨S.budget, S.stage, S.filter⟩)
    (regular_reprice M R d hd hl)

omit [TopologicalSpace U] [CompactSpace U] [Nonempty U] in
theorem implement (h : C(B, ℝ)) (g : ℝ) (H : Solution M h g) :
    ∃ f, AverageControl.Solution M g h f := by
  choose f hf ha using H
  refine ⟨f, ⟨‖h‖, fun b ↦ ?_⟩, ha, hf⟩
  simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h b

include S R in
/-- The local regularity conditions imply existence of a bounded bias
and a stationary controller solving the average-cost optimality equation. -/
theorem solve (origin : B) :
    ∃ (h : C(B, ℝ)) (g : ℝ) (f : B → U),
      h origin = 0 ∧ LipschitzWith K h ∧ AverageControl.Solution M g h f := by
  let d := fun n : ℕ ↦ (n:ℝ)/(n+1)
  have hd (n : ℕ) : 0 ≤ d n := by unfold d; positivity
  have hl (n : ℕ) : d n < 1 :=
    (div_lt_one (by positivity : (0:ℝ) < n+1)).mpr (by linarith)
  obtain ⟨h,g,_,_,_,_,hz,hk,hs⟩ := solution_subsequence M R origin K d hd hl
    (tendsto_natCast_div_add_atTop 1) (fun n ↦ uniform_bound M S R _ _ _)
  obtain ⟨f,hf⟩ := implement M h g hs
  exact ⟨h,g,f,hz,hk,hf⟩

theorem uniform_error (h : C(B, ℝ)) (g : ℝ) (f : B → U)
    (H : AverageControl.Solution M g h f)
    (d : ℝ) (hd : 0 ≤ d) (hl : d < 1) (b : B) :
    |(1-d)*discounted M R d hd hl b - g| ≤ 2*(1-d)*‖h‖ :=
  GainBounds.gain_error (reprice M d hd hl) (regular_reprice M R d hd hl) g h f
    ⟨H.bounded,H.optimal,H.achieves⟩ b

/-- The entire normalized value sequence converges, even with a moving
initial belief. This conclusion is stronger than subsequence convergence. -/
theorem gain_limit (h : C(B, ℝ)) (g : ℝ) (f : B → U)
    (H : AverageControl.Solution M g h f)
    (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) (hl : ∀ n, d n < 1)
    (ht : Tendsto d atTop (𝓝 1)) (b : ℕ → B) :
    Tendsto (fun n ↦ (1-d n)*discounted M R (d n) (hd n) (hl n) (b n)) atTop (𝓝 g) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht' := (((tendsto_const_nhds (x := (1:ℝ))).sub ht).const_mul 2).mul_const ‖h‖
  rw [sub_self, mul_zero, zero_mul] at ht'
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ht'
  rw [Real.dist_eq]
  exact uniform_error M R h g f H _ _ _ _

include S R in
theorem optimal_control (origin : B) :
    ∃ (g : ℝ) (f : B → U),
      (∀ b, Tendsto (AverageControl.average M (feedback f) b) atTop (𝓝 g)) ∧
      (∀ b r, r < g → ∀ᶠ n : ℕ in atTop, ∀ π : Policy B U Y,
        r < AverageControl.average M π b n) ∧
      (∀ (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) (hl : ∀ n, d n < 1),
        Tendsto d atTop (𝓝 1) → ∀ b : ℕ → B, Tendsto
          (fun n ↦ (1-d n)*discounted M R (d n) (hd n) (hl n) (b n)) atTop (𝓝 g)) := by
  obtain ⟨h,g,f,_,_,hs⟩ := solve M S R origin
  exact ⟨g,f,AverageControl.optimal_average hs,AverageControl.all_histories hs,
    gain_limit M R h g f hs⟩

end

end FEPComposed.AverageLimit
