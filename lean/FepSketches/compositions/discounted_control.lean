module
public import FepSketches.controlled_markov
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# Discounted control on a finite belief chart

A belief index determines the stage cost and the predictive law for each
action. A report selects the next index. Actions need not be finite, but
each one-step optimization must attain its minimum. Costs may have either
sign. A uniform stage bound is used only for convergence of arbitrary
history-dependent policy costs.
-/

namespace FEPComposed.DiscountedControl

open FEP Finset Filter
open scoped Topology NNReal

noncomputable section

/-- The update may be arbitrary on reports of probability zero. -/
structure Model (B U Y : Type*) [Fintype Y] where
  observation : B → U → FiniteLaw Y
  update : B → U → Y → B
  stage : B → U → ℝ
  discount : ℝ
  nonneg : 0 ≤ discount
  lt_one : discount < 1

variable {B U Y : Type*} [Fintype Y] (M : Model B U Y)

/-- Discount an arbitrary report-indexed continuation. -/
def backup (b : B) (a : U) (k : Y → ℝ) : ℝ :=
  M.stage b a + M.discount * ∑ y, M.observation b a y * k y

def Q (v : B → ℝ) (b : B) (a : U) : ℝ :=
  backup M b a (fun y ↦ v (M.update b a y))

def Attained : Prop := ∀ v : B → ℝ, ∀ b, ∃ a, ∀ u, Q M v b a ≤ Q M v b u

theorem finite_attained [Fintype U] [Nonempty U] : Attained M :=
  fun v b ↦ ControlledMarkov.exists_finite_minimizer (Q M v b)

variable (H : Attained M)

def select (v : B → ℝ) (b : B) : U := Classical.choose (H v b)

def bellman (v : B → ℝ) (b : B) : ℝ := Q M v b (select M H v b)

theorem bellman_le (v : B → ℝ) (b : B) (a : U) :
    bellman M H v b ≤ Q M v b a :=
  Classical.choose_spec (H v b) a

/-- A common one-sided error bound passes through a normalized predictive law. -/
theorem backup_sub_le (b : B) (a : U) (v w : Y → ℝ) (r : ℝ)
    (h : ∀ y, v y - w y ≤ r) :
    backup M b a v - backup M b a w ≤ M.discount * r := by
  unfold backup
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ M.nonneg
  calc
    _ ≤ ∑ y, M.observation b a y * r := by
      apply sum_le_sum
      intro y _
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (h y) ((M.observation b a).nonneg y)
    _ = r := by rw [← sum_mul, (M.observation b a).sum_one, one_mul]

theorem backup_dist (b : B) (a : U) (v w : Y → ℝ) (r : ℝ)
    (h : ∀ y, dist (v y) (w y) ≤ r) :
    dist (backup M b a v) (backup M b a w) ≤ M.discount * r := by
  simp only [Real.dist_eq, abs_sub_le_iff] at h ⊢
  exact ⟨backup_sub_le M b a v w r (fun y ↦ (h y).1),
    backup_sub_le M b a w v r (fun y ↦ (h y).2)⟩

variable [Fintype B]

theorem Q_dist (v w : B → ℝ) (b : B) (a : U) :
    dist (Q M v b a) (Q M w b a) ≤ M.discount * dist v w :=
  backup_dist M b a _ _ _ (fun y ↦ dist_le_pi_dist v w (M.update b a y))

theorem bellman_sub_le (v w : B → ℝ) (b : B) :
    bellman M H v b - bellman M H w b ≤ M.discount * dist v w := by
  have h := Q_dist M v w b (select M H w b)
  rw [Real.dist_eq] at h
  exact (sub_le_sub (bellman_le M H v b (select M H w b)) le_rfl).trans
    ((le_abs_self _).trans h)

/-- The metric on B → ℝ is the finite supremum metric. -/
theorem contraction :
    ContractingWith (⟨M.discount, M.nonneg⟩ : ℝ≥0) (bellman M H) := by
  refine ⟨M.lt_one, LipschitzWith.of_dist_le_mul ?_⟩
  intro v w
  apply (dist_pi_le_iff (mul_nonneg M.nonneg dist_nonneg)).mpr
  intro b
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨bellman_sub_le M H v w b, by
    rw [dist_comm v w]
    exact bellman_sub_le M H w v b⟩

def optimalValue : B → ℝ := (contraction M H).fixedPoint (bellman M H)

def stationary : B → U := select M H (optimalValue M H)

theorem fixed : bellman M H (optimalValue M H) = optimalValue M H :=
  (contraction M H).fixedPoint_isFixedPt

theorem unique (v : B → ℝ) (h : bellman M H v = v) : v = optimalValue M H :=
  (contraction M H).fixedPoint_unique h

theorem stationary_eq (b : B) :
    optimalValue M H b = Q M (optimalValue M H) b (stationary M H b) :=
  congrFun (fixed M H).symm b

theorem optimal_le (b : B) (a : U) :
    optimalValue M H b ≤ Q M (optimalValue M H) b a :=
  (congrFun (fixed M H).symm b).trans_le (bellman_le M H _ b a)

/-- The bound uses only a trial value and one backup. -/
theorem residual_bound (v : B → ℝ) :
    dist v (optimalValue M H) ≤ dist v (bellman M H v) / (1 - M.discount) :=
  (contraction M H).dist_fixedPoint_le v

theorem iterate_bound (v : B → ℝ) (n : ℕ) :
    dist ((bellman M H)^[n] v) (optimalValue M H) ≤
      dist v (bellman M H v) * M.discount ^ n / (1 - M.discount) :=
  (contraction M H).apriori_dist_iterate_fixedPoint_le v n

theorem iterate_tendsto (v : B → ℝ) :
    Tendsto (fun n ↦ (bellman M H)^[n] v) atTop (𝓝 (optimalValue M H)) :=
  (contraction M H).tendsto_iterate_fixedPoint v

/-- A deterministic policy sees the chronological sequence of previous
belief indices, actions and reports, and the current belief index. -/
abbrev Policy (B U Y : Type*) := List (B × U × Y) → B → U

def feedback (f : B → U) : Policy B U Y := fun _ b ↦ f b

/-- Expected discounted loss for n stages and terminal cost v. Each
branch carries its own history, even when two updates reach the same index. -/
def rollout (π : Policy B U Y) (v : B → ℝ) :
    ℕ → List (B × U × Y) → B → ℝ
  | 0, _, b => v b
  | n+1, h, b =>
    let a := π h b
    backup M b a (fun y ↦ rollout π v n (h ++ [(b,a,y)]) (M.update b a y))

omit [Fintype B] in
/-- Finite-horizon optimality holds against policies retaining all reports. -/
theorem iterate_le_rollout (π : Policy B U Y) (v : B → ℝ) (n : ℕ)
    (h : List (B × U × Y)) (b : B) :
    (bellman M H)^[n] v b ≤ rollout M π v n h b := by
  induction n generalizing h b with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', rollout]
    apply (bellman_le M H _ _ (π h b)).trans
    apply sub_nonpos.mp
    exact (backup_sub_le M b (π h b) _ _ 0
      (fun y ↦ sub_nonpos.mpr (ih (h ++ [(b,π h b,y)]) (M.update b (π h b) y)))).trans_eq
      (mul_zero _)

def finitePolicy (v : B → ℝ) (n : ℕ) : Policy B U Y := fun h b ↦
  select M H ((bellman M H)^[n - (h.length + 1)] v) b

omit [Fintype B] in
/-- A countdown policy attains the finite optimum at every remaining depth. -/
theorem finite_attains (v : B → ℝ) (n k : ℕ) (h : List (B × U × Y)) (b : B)
    (hk : h.length + k = n) :
    rollout M (finitePolicy M H v n) v k h b = (bellman M H)^[k] v b := by
  induction k generalizing h b with
  | zero => rfl
  | succ k ih =>
    rw [rollout, Function.iterate_succ_apply']
    have ha : finitePolicy M H v n h b = select M H ((bellman M H)^[k] v) b := by
      unfold finitePolicy
      rw [show n - (h.length + 1) = k by omega]
    simp only [ha]
    unfold bellman Q
    congr 1
    funext y
    apply ih
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem rollout_dist (π : Policy B U Y) (v w : B → ℝ) (n : ℕ)
    (h : List (B × U × Y)) (b : B) :
    dist (rollout M π v n h b) (rollout M π w n h b) ≤ dist v w * M.discount ^ n := by
  induction n generalizing h b with
  | zero => simpa only [rollout, pow_zero, mul_one] using dist_le_pi_dist v w b
  | succ n ih =>
    rw [rollout, rollout, pow_succ', mul_left_comm (dist v w)]
    exact backup_dist M b (π h b) _ _ _
      (fun y ↦ ih (h ++ [(b,π h b,y)]) (M.update b (π h b) y))

/-- At the infinite-horizon selector the terminal value exactly compensates
for the omitted tail, independently of the truncation depth. -/
theorem stationary_tail (n : ℕ) (h : List (B × U × Y)) (b : B) :
    rollout M (feedback (stationary M H)) (optimalValue M H) n h b = optimalValue M H b := by
  induction n generalizing h b with
  | zero => rfl
  | succ n ih =>
    rw [rollout]
    simp only [ih, feedback]
    exact (stationary_eq M H b).symm

theorem stationary_bound (v : B → ℝ) (n : ℕ) (h : List (B × U × Y)) (b : B) :
    dist (rollout M (feedback (stationary M H)) v n h b) (optimalValue M H b) ≤
      dist v (optimalValue M H) * M.discount ^ n := by
  have ht := rollout_dist M (feedback (stationary M H)) v (optimalValue M H) n h b
  rwa [stationary_tail] at ht

/-- Stationary optimality requires no uniform bound over the action space. -/
theorem stationary_tendsto (b : B) :
    Tendsto (fun n ↦ rollout M (feedback (stationary M H)) 0 n [] b) atTop
      (𝓝 (optimalValue M H b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one M.nonneg M.lt_one).const_mul
    (dist (0 : B → ℝ) (optimalValue M H))
  rw [mul_zero] at ht
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ stationary_bound M H 0 n [] b) ht

/-- The lower bound is uniform over *all* competitors at a given depth.
No limit or boundedness hypothesis is imposed on their costs. -/
theorem eventually_lower (b : B) (r : ℝ) (hr : r < optimalValue M H b) :
    ∀ᶠ n : ℕ in atTop, ∀ π : Policy B U Y, r < rollout M π 0 n [] b := by
  have ht := (tendsto_pi_nhds.mp (iterate_tendsto M H 0)) b
  filter_upwards [ht.eventually (lt_mem_nhds hr)] with n hn
  exact fun π ↦ lt_of_lt_of_le hn (iterate_le_rollout M H π 0 n [] b)

theorem policy_limit (π : Policy B U Y) (b : B) (r : ℝ)
    (h : Tendsto (fun n ↦ rollout M π 0 n [] b) atTop (𝓝 r)) :
    optimalValue M H b ≤ r :=
  le_of_tendsto_of_tendsto' (tendsto_pi_nhds.mp (iterate_tendsto M H 0) b) h
    (fun n ↦ iterate_le_rollout M H π 0 n [] b)

omit [Fintype B] in
/-- The same residual estimate can be used along all histories of a
single policy. Costs of unselected actions play no role. -/
theorem rollout_increment (π : Policy B U Y) (v : B → ℝ) (C : ℝ)
    (hC : ∀ h b, dist (v b) (Q M v b (π h b)) ≤ C)
    (n : ℕ) (h : List (B × U × Y)) (b : B) :
    dist (rollout M π v n h b) (rollout M π v (n+1) h b) ≤ C * M.discount ^ n := by
  induction n generalizing h b with
  | zero =>
    rw [pow_zero, mul_one]
    exact hC h b
  | succ n ih =>
    rw [rollout, rollout, pow_succ', mul_left_comm C]
    exact backup_dist M b (π h b) _ _ _
      (fun y ↦ ih (h ++ [(b,π h b,y)]) (M.update b (π h b) y))

/-- A fixed terminal cost cannot change a finite limiting policy cost. -/
theorem remove_terminal (π : Policy B U Y) (v : B → ℝ) (b : B) (r : ℝ)
    (hr : Tendsto (fun n ↦ rollout M π v n [] b) atTop (𝓝 r)) :
    Tendsto (fun n ↦ rollout M π 0 n [] b) atTop (𝓝 r) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one M.nonneg M.lt_one).const_mul
    (dist (0 : B → ℝ) v)
  rw [mul_zero] at ht
  have hd := squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ rollout_dist M π 0 v n [] b) ht
  have hl := hd.add (tendsto_iff_dist_tendsto_zero.mp hr)
  rw [add_zero] at hl
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle _ (rollout M π v n [] b) _) hl)

/-- Substituting the optimal tail makes each extra decision contribute
a nonnegative expected disadvantage. -/
theorem optimal_tail_mono (π : Policy B U Y) (h : List (B × U × Y)) (b : B) :
    Monotone (fun n ↦ rollout M π (optimalValue M H) n h b) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing h b with
  | zero => exact optimal_le M H b (π h b)
  | succ n ih =>
    rw [rollout, rollout]
    apply sub_nonpos.mp
    exact (backup_sub_le M b (π h b) _ _ 0
      (fun y ↦ sub_nonpos.mpr (ih (h ++ [(b,π h b,y)]) (M.update b (π h b) y)))).trans_eq
      (mul_zero _)

/-- Even without a stage bound, discounted partial expected costs either
diverge to positive infinity or converge to a finite cost. The finite
limit is bounded below by taking the policy's first action, then optimizing. -/
theorem policy_dichotomy (π : Policy B U Y) (b : B) :
    Tendsto (fun n ↦ rollout M π 0 n [] b) atTop atTop ∨
      ∃ r : ℝ, Q M (optimalValue M H) b (π [] b) ≤ r ∧
        Tendsto (fun n ↦ rollout M π 0 n [] b) atTop (𝓝 r) := by
  let f := fun n ↦ rollout M π (optimalValue M H) n [] b
  have hm : Monotone f := optimal_tail_mono M H π [] b
  by_cases hb : BddAbove (Set.range f)
  · exact Or.inr ⟨_, le_ciSup hb 1,
      remove_terminal M π _ b _ (tendsto_atTop_ciSup hm hb)⟩
  left
  apply tendsto_atTop.2
  intro r
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := not_bddAbove_iff.mp hb (r + dist (optimalValue M H) 0)
  filter_upwards [eventually_ge_atTop k] with n hn
  have hd := (rollout_dist M π (optimalValue M H) 0 n [] b).trans
    (mul_le_of_le_one_right dist_nonneg (pow_le_one₀ M.nonneg M.lt_one.le))
  rw [Real.dist_eq] at hd
  have hi := hk.trans_le (hm hn)
  unfold f at hi
  linarith only [hi, (le_abs_self _).trans hd]

/-- Policy evaluation with a certified tail. The terminal cost v is an
approximation device. The limiting policy cost uses zero terminal cost. -/
theorem rollout_limit (π : Policy B U Y) (v : B → ℝ) (C : ℝ)
    (hC : ∀ h b, dist (v b) (Q M v b (π h b)) ≤ C) (b : B) :
    ∃ r : ℝ, Tendsto (fun n ↦ rollout M π 0 n [] b) atTop (𝓝 r) ∧
      ∀ n : ℕ, dist (rollout M π v n [] b) r ≤ C * M.discount ^ n / (1 - M.discount) := by
  have step := fun n ↦ rollout_increment M π v C hC n [] b
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric M.discount C M.lt_one step)
  refine ⟨r, ?_, dist_le_of_le_geometric_of_tendsto M.discount C M.lt_one step hr⟩
  exact remove_terminal M π v b r hr

/-- A uniform absolute stage bound gives convergence and a truncation
bound for every history-dependent policy, simultaneously. -/
theorem bounded_policy (C : ℝ) (hC : ∀ b a, |M.stage b a| ≤ C)
    (π : Policy B U Y) (b : B) :
    ∃ r : ℝ, optimalValue M H b ≤ r ∧
      Tendsto (fun n ↦ rollout M π 0 n [] b) atTop (𝓝 r) ∧
      ∀ n : ℕ, dist (rollout M π 0 n [] b) r ≤ C * M.discount ^ n / (1 - M.discount) := by
  have hb : ∀ h b, dist ((0 : B → ℝ) b) (Q M 0 b (π h b)) ≤ C := by
    intro h b
    simpa [Real.dist_eq, Q, backup] using hC b (π h b)
  obtain ⟨r, hr, he⟩ := rollout_limit M π 0 C hb b
  exact ⟨r, policy_limit M H π b r hr, hr, he⟩

/-- A greedy policy from an approximate value is certified directly by
its Bellman residual, without a uniform bound on the full action space. -/
theorem greedy_performance (v : B → ℝ) (b : B) :
    ∃ r : ℝ, Tendsto (fun n ↦ rollout M (feedback (select M H v)) 0 n [] b) atTop (𝓝 r) ∧
      optimalValue M H b ≤ r ∧
      r - optimalValue M H b ≤
        2 * M.discount * dist v (bellman M H v) / (1 - M.discount) := by
  have hb : ∀ (h : List (B × U × Y)) b, dist (v b) (Q M v b (feedback (select M H v) h b)) ≤
      dist v (bellman M H v) := fun _ b ↦ dist_le_pi_dist v (bellman M H v) b
  obtain ⟨r, hr, he⟩ := rollout_limit M (feedback (select M H v)) v _ hb b
  refine ⟨r, hr, policy_limit M H _ b r hr, ?_⟩
  have hfirst := he 1
  change dist (bellman M H v b) r ≤ _ at hfirst
  have hsecond := (dist_le_pi_dist _ _ b).trans (iterate_bound M H v 1)
  change dist (bellman M H v b) (optimalValue M H b) ≤ _ at hsecond
  rw [pow_one, dist_comm] at hfirst
  rw [pow_one] at hsecond
  calc
    _ ≤ dist r (optimalValue M H b) := by rw [Real.dist_eq]; exact le_abs_self _
    _ ≤ _ := (dist_triangle _ (bellman M H v b) _).trans (add_le_add hfirst hsecond)
    _ = _ := by ring

end

end FEPComposed.DiscountedControl
