module
public import FepSketches.compositions.discounted_control
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-!
# Discounted control with compact belief and action spaces

The report alphabet is finite. Continuity of the stage cost, report
probabilities and updates gives a continuous optimal value even when the
pointwise choice of a minimizing action has ties. Expected costs are
defined by finite branching from a fixed starting belief.
-/

namespace FEPComposed.CompactControl

open FEPComposed.DiscountedControl Filter
open scoped Topology NNReal

noncomputable section

variable {B U Y : Type*} [TopologicalSpace B] [TopologicalSpace U] [Fintype Y]
    (M : Model B U Y)

/-- Regularity on belief-action pairs, including updates at null reports. -/
structure Regular : Prop where
  stage : Continuous (fun p : B × U ↦ M.stage p.1 p.2)
  observation : ∀ y, Continuous (fun p : B × U ↦ M.observation p.1 p.2 y)
  update : ∀ y, Continuous (fun p : B × U ↦ M.update p.1 p.2 y)

variable (R : Regular M)

include R in
theorem continuous_Q (v : C(B, ℝ)) :
    Continuous (fun z : B × U ↦ Q M v z.1 z.2) := by
  unfold Q backup
  apply R.stage.add
  apply continuous_const.mul
  exact continuous_finsetSum _ fun y _ ↦
    (R.observation y).mul (v.continuous.comp (R.update y))

variable [CompactSpace U] [Nonempty U]

/-- Minimizing a jointly continuous objective over the same compact action
space at every belief preserves continuity. -/
def bellman (v : C(B, ℝ)) : C(B, ℝ) where
  toFun b := sInf (Q M v b '' Set.univ)
  continuous_toFun := isCompact_univ.continuous_sInf (f := Q M v) (continuous_Q M R v)

theorem attained (v : C(B, ℝ)) (b : B) :
    ∃ a, bellman M R v b = Q M v b a ∧ ∀ u, Q M v b a ≤ Q M v b u := by
  have h : Continuous (Q M v b) := (continuous_Q M R v).comp (Continuous.prodMk_right b)
  obtain ⟨a, _, ha, hmin⟩ :=
    isCompact_univ.exists_sInf_image_eq_and_le Set.univ_nonempty h.continuousOn
  exact ⟨a, ha, fun u ↦ hmin u (Set.mem_univ u)⟩

def select (v : C(B, ℝ)) (b : B) : U := Classical.choose (attained M R v b)

theorem bellman_eq (v : C(B, ℝ)) (b : B) :
    bellman M R v b = Q M v b (select M R v b) :=
  (Classical.choose_spec (attained M R v b)).1

theorem bellman_le (v : C(B, ℝ)) (b : B) (a : U) :
    bellman M R v b ≤ Q M v b a :=
  (bellman_eq M R v b).trans_le ((Classical.choose_spec (attained M R v b)).2 a)

variable [CompactSpace B]

omit [TopologicalSpace U] [CompactSpace U] [Nonempty U] in
theorem Q_dist (v w : C(B, ℝ)) (b : B) (a : U) :
    dist (Q M v b a) (Q M w b a) ≤ M.discount * dist v w :=
  backup_dist M b a _ _ _ (fun y ↦ ContinuousMap.dist_apply_le_dist (M.update b a y))

theorem bellman_sub_le (v w : C(B, ℝ)) (b : B) :
    bellman M R v b - bellman M R w b ≤ M.discount * dist v w := by
  have h := Q_dist M v w b (select M R w b)
  rw [Real.dist_eq] at h
  rw [bellman_eq M R w b]
  exact (sub_le_sub (bellman_le M R v b _) le_rfl).trans ((le_abs_self _).trans h)

/-- The Bellman map contracts the sup distance on continuous values. -/
theorem contraction :
    ContractingWith (⟨M.discount, M.nonneg⟩ : ℝ≥0) (bellman M R) := by
  refine ⟨M.lt_one, LipschitzWith.of_dist_le_mul ?_⟩
  intro v w
  apply (ContinuousMap.dist_le (mul_nonneg M.nonneg dist_nonneg)).mpr
  intro b
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨bellman_sub_le M R v w b, by
    rw [dist_comm v w]
    exact bellman_sub_le M R w v b⟩

def value : C(B, ℝ) := (contraction M R).fixedPoint (bellman M R)

def stationary : B → U := select M R (value M R)

theorem fixed : bellman M R (value M R) = value M R :=
  (contraction M R).fixedPoint_isFixedPt

theorem unique (v : C(B, ℝ)) (h : bellman M R v = v) : v = value M R :=
  (contraction M R).fixedPoint_unique h

theorem stationary_eq (b : B) :
    value M R b = Q M (value M R) b (stationary M R b) :=
  (congrArg (fun f : C(B, ℝ) ↦ f b) (fixed M R).symm).trans (bellman_eq M R _ b)

theorem optimal_le (b : B) (a : U) :
    value M R b ≤ Q M (value M R) b a :=
  (congrArg (fun f : C(B, ℝ) ↦ f b) (fixed M R).symm).trans_le (bellman_le M R _ b a)

theorem residual_bound (v : C(B, ℝ)) :
    dist v (value M R) ≤ dist v (bellman M R v) / (1 - M.discount) :=
  (contraction M R).dist_fixedPoint_le v

theorem iterate_bound (v : C(B, ℝ)) (n : ℕ) :
    dist ((bellman M R)^[n] v) (value M R) ≤
      dist v (bellman M R v) * M.discount ^ n / (1 - M.discount) :=
  (contraction M R).apriori_dist_iterate_fixedPoint_le v n

theorem iterate_tendsto (v : C(B, ℝ)) :
    Tendsto (fun n ↦ (bellman M R)^[n] v) atTop (𝓝 (value M R)) :=
  (contraction M R).tendsto_iterate_fixedPoint v

/-- A unique optimal action at each belief makes the feedback continuous.
The graph is the zero set of the continuous optimality gap. -/
theorem stationary_continuous
    (uniq : ∀ b a, Q M (value M R) b a = value M R b → a = stationary M R b) :
    Continuous (stationary M R) := by
  apply continuous_of_isClosed_graph
  have he : (stationary M R).graph =
      {p : B × U | Q M (value M R) p.1 p.2 = value M R p.1} := by
    ext ⟨b, a⟩
    change stationary M R b = a ↔ Q M (value M R) b a = value M R b
    exact ⟨fun ha ↦ ha ▸ (stationary_eq M R b).symm, fun ha ↦ (uniq b a ha).symm⟩
  rw [he]
  exact isClosed_eq (continuous_Q M R _) ((value M R).continuous.comp continuous_fst)

omit [CompactSpace B] in
theorem iterate_le_rollout (π : Policy B U Y) (v : C(B, ℝ)) (n : ℕ)
    (h : List (B × U × Y)) (b : B) :
    (bellman M R)^[n] v b ≤ rollout M π v n h b := by
  induction n generalizing h b with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', rollout]
    apply (bellman_le M R _ _ (π h b)).trans
    exact sub_nonpos.mp ((backup_sub_le M b (π h b) _ _ 0
      (fun y ↦ sub_nonpos.mpr (ih (h ++ [(b,π h b,y)]) (M.update b (π h b) y)))).trans_eq
      (mul_zero _))

def finitePolicy (v : C(B, ℝ)) (n : ℕ) : Policy B U Y := fun h b ↦
  select M R ((bellman M R)^[n - (h.length + 1)] v) b

omit [CompactSpace B] in
theorem finite_attains (v : C(B, ℝ)) (n k : ℕ) (h : List (B × U × Y)) (b : B)
    (hk : h.length + k = n) :
    rollout M (finitePolicy M R v n) v k h b = (bellman M R)^[k] v b := by
  induction k generalizing h b with
  | zero => rfl
  | succ k ih =>
    rw [rollout, Function.iterate_succ_apply', bellman_eq]
    have ha : finitePolicy M R v n h b = select M R ((bellman M R)^[k] v) b := by
      unfold finitePolicy
      rw [show n - (h.length + 1) = k by omega]
    simp only [ha]
    unfold Q
    congr 1
    funext y
    apply ih
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- The truncated stationary policy has exactly the optimal value if
the omitted tail is priced at that value. -/
theorem stationary_tail (n : ℕ) (h : List (B × U × Y)) (b : B) :
    rollout M (feedback (stationary M R)) (value M R) n h b = value M R b := by
  induction n generalizing h b with
  | zero => rfl
  | succ n ih =>
    rw [rollout]
    simp only [ih, feedback]
    exact (stationary_eq M R b).symm

omit [TopologicalSpace U] [CompactSpace U] [Nonempty U] in
theorem terminal_bound (π : Policy B U Y) (v w : C(B, ℝ)) (n : ℕ)
    (h : List (B × U × Y)) (b : B) :
    dist (rollout M π v n h b) (rollout M π w n h b) ≤ dist v w * M.discount ^ n := by
  induction n generalizing h b with
  | zero =>
    simpa only [rollout, pow_zero, mul_one] using
      (ContinuousMap.dist_apply_le_dist (f := v) (g := w) b)
  | succ n ih =>
    rw [rollout, rollout, pow_succ', mul_left_comm (dist v w)]
    exact backup_dist M b (π h b) _ _ _
      (fun y ↦ ih (h ++ [(b,π h b,y)]) (M.update b (π h b) y))

theorem stationary_tendsto (b : B) :
    Tendsto (fun n ↦ rollout M (feedback (stationary M R)) 0 n [] b) atTop
      (𝓝 (value M R b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one M.nonneg M.lt_one).const_mul
    (dist 0 (value M R))
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ht
  have hd := terminal_bound M (feedback (stationary M R)) 0 (value M R) n [] b
  rw [stationary_tail] at hd
  exact hd

/-- An arbitrary history policy cannot beat the optimal stationary value. -/
theorem policy_limit (π : Policy B U Y) (b : B) (r : ℝ)
    (h : Tendsto (fun n ↦ rollout M π 0 n [] b) atTop (𝓝 r)) :
    value M R b ≤ r := by
  have ht := (continuous_eval_const b).continuousAt.tendsto.comp (iterate_tendsto M R 0)
  exact le_of_tendsto_of_tendsto' ht h (fun n ↦ iterate_le_rollout M R π 0 n [] b)

/-- A single finite stage bound covers every policy. Actions are selected
pointwise at the finitely many branches of each finite history tree. -/
def stageBound : ℝ := ‖(⟨fun p : B × U ↦ M.stage p.1 p.2, R.stage⟩ : C(B × U, ℝ))‖

theorem policy_cost (π : Policy B U Y) (b : B) :
    ∃ r : ℝ, value M R b ≤ r ∧
      Tendsto (fun n ↦ rollout M π 0 n [] b) atTop (𝓝 r) ∧
      ∀ n : ℕ, dist (rollout M π 0 n [] b) r ≤ stageBound M R * M.discount^n / (1-M.discount) := by
  have hb : ∀ h b, dist ((0 : B → ℝ) b) (Q M 0 b (π h b)) ≤ stageBound M R := by
    intro h b
    have hnorm : ‖M.stage b (π h b)‖ ≤ stageBound M R :=
      ContinuousMap.norm_coe_le_norm
        (⟨fun p : B × U ↦ M.stage p.1 p.2, R.stage⟩ : C(B × U, ℝ)) (b, π h b)
    simpa [Real.dist_eq, Real.norm_eq_abs, Q, backup] using hnorm
  have step := fun n ↦ rollout_increment M π 0 _ hb n [] b
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric M.discount _ M.lt_one step)
  exact ⟨r, policy_limit M R π b r hr, hr,
    dist_le_of_le_geometric_of_tendsto M.discount _ M.lt_one step hr⟩

end

end FEPComposed.CompactControl
