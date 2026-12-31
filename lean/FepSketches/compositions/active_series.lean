module
public import FepSketches.compositions.multivariate_filter
public import FepSketches.compositions.vector_control
public import FepSketches.compositions.discounted_efe
public import FepSketches.compositions.continuous_gate

@[expose] public section

/-!
# Continuous feedback for a stream of joint readings

The decision comprises a real intervention probability and an unrestricted
vector prediction of the current latent features. The executed mode is
observed. The environment depends on the mode, not the prediction. The
objective adds a vector loss and actuator charge to the mode-conditioned
catalog EFE. The forecast risk depends on the belief and therefore affects
the value of acquiring better future observations.
-/

namespace FEPComposed.ActiveSeries

open FEP FEP.TemporalInference FEPComposed.DiscountedControl
open FEPComposed.DiscountedEFE FEPComposed.ContinuousGate
open FEPComposed.MultivariateFilter FEPComposed.VectorControl
open Finset Filter
open scoped Topology

noncomputable section

abbrev Action (I : Type*) := Intensity × (I → ℝ)

structure Task (B S Y I : Type*) [Fintype S] [Fintype Y] [Fintype I] where
  chart : Chart B Bool S Y
  feature : S → I → ℝ
  weight : I → I → ℝ
  positive : Positive weight
  reference : B → ℝ
  cost : ℝ
  cost_pos : 0 < cost
  discount : ℝ
  nonneg : 0 ≤ discount
  lt_one : discount < 1

variable {B S Y I : Type*} [Fintype S] [Fintype Y] [Fintype I]
  (D : Task B S Y I)

def base : Model B Bool Y := process D.chart D.discount D.nonneg D.lt_one

def gate : Model B Intensity (Bool × Y) := control (base D) D.cost D.reference

def joint : Model B (Action I) (Bool × Y) where
  observation b a := (gate D).observation b a.1
  update b a := (gate D).update b a.1
  stage b a := (gate D).stage b a.1 + risk (D.chart.belief b) D.feature D.weight a.2
  discount := D.discount
  nonneg := D.nonneg
  lt_one := D.lt_one

def decision (v : B → ℝ) (b : B) : Action I :=
  (pick (base D) D.cost D.reference v b, mean (D.chart.belief b) D.feature)

theorem separate (v : B → ℝ) (b : B) (a : Action I) :
    Q (joint D) v b a =
      Q (gate D) v b a.1 + risk (D.chart.belief b) D.feature D.weight a.2 := by
  simp only [Q, backup, joint]
  rw [add_right_comm]
  rfl

/-- A joint lower bound on the cost of changing either continuous coordinate. -/
theorem penalty (v : B → ℝ) (b : B) (a : Action I) :
    Q (joint D) v b (decision D v b) +
      D.cost * ((a.1:ℝ) - (decision D v b).1)^2 +
      quad D.weight (a.2 - (decision D v b).2) ≤ Q (joint D) v b a := by
  rw [separate, separate]
  unfold decision gate
  linarith only [advantage (base D) D.cost D.reference D.cost_pos v b a.1,
    regret (D.chart.belief b) D.feature D.weight a.2]

theorem minimizes (v : B → ℝ) (b : B) (a : Action I) :
    Q (joint D) v b (decision D v b) ≤ Q (joint D) v b a :=
  le_trans (le_add_of_nonneg_right (mul_nonneg D.cost_pos.le (sq_nonneg _)))
    ((le_add_of_nonneg_right (quad_nonneg D.weight D.positive _)).trans (penalty D v b a))

theorem attained : Attained (joint D) := fun v b ↦ ⟨decision D v b, minimizes D v b⟩

theorem unique_decision (v : B → ℝ) (b : B) (a : Action I)
    (h : ∀ u, Q (joint D) v b a ≤ Q (joint D) v b u) : a = decision D v b := by
  have hg := penalty D v b a
  have hq := quad_nonneg D.weight D.positive (a.2 - (decision D v b).2)
  have hp := mul_nonneg D.cost_pos.le (sq_nonneg ((a.1:ℝ) - (decision D v b).1))
  apply Prod.ext
  · apply Subtype.ext
    by_contra hn
    have ht := mul_pos D.cost_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    linarith only [hg, hq, ht, h (decision D v b)]
  · by_contra hn
    have ht := D.positive _ (sub_ne_zero.mpr hn)
    linarith only [hg, hp, ht, h (decision D v b)]

/-- Covariance remains in the stage optimum and can affect earlier choices. -/
theorem reduced_backup (v : B → ℝ) (b : B) :
    bellman (joint D) (attained D) v b =
      bellman (gate D) (attains (base D) D.cost D.reference D.cost_pos) v b +
        ∑ i, ∑ j, D.weight i j * cov (D.chart.belief b) D.feature i j := by
  have h := unique_decision D v b (select (joint D) (attained D) v b)
    (bellman_le _ _ _ _)
  have k := only_minimum (base D) D.cost D.reference D.cost_pos v b
    (select (gate D) (attains (base D) D.cost D.reference D.cost_pos) v b)
    (bellman_le _ _ _ _)
  unfold bellman
  rw [h, k, separate, risk_decomposition]
  simp [decision, quad]

/-- The chart is consistent with the joint observation of mode and report.
In particular the zero-probability mode at saturation imposes no conditioning. -/
theorem joint_bayes (b : B) (a : Action I) (i : Bool) (y : Y) (s : S) :
    D.chart.belief ((joint D).update b a (i,y)) s *
      (joint D).observation b a (i,y) =
      (if i then (a.1:ℝ) else 1-a.1) *
        ((D.chart.world.transition i).predictive (D.chart.belief b) s *
          D.chart.world.likelihood s y) := by
  change D.chart.belief (D.chart.update b i y) s *
    ((if i then (a.1:ℝ) else 1-a.1) * (base D).observation b i y) = _
  rw [mul_left_comm, ← reconstruction D.chart D.discount D.nonneg D.lt_one]
  rfl

variable [Fintype B]

def value : B → ℝ := optimalValue (joint D) (attained D)

/-- This closed-form feedback is the stationary optimum among policies
with arbitrary memory, not just a minimizer of an undiscounted stage. -/
theorem stationary_decision :
    stationary (joint D) (attained D) = decision D (value D) := by
  funext b
  exact unique_decision D _ b _ (bellman_le (joint D) (attained D) (value D) b)

theorem achieves (b : B) :
    Tendsto (fun n ↦ rollout (joint D) (feedback (decision D (value D))) 0 n [] b)
      atTop (𝓝 (value D b)) := by
  rw [← stationary_decision]
  exact stationary_tendsto (joint D) (attained D) b

theorem competitor (π : Policy B (Action I) (Bool × Y)) (b : B) :
    Tendsto (fun n ↦ rollout (joint D) π 0 n [] b) atTop atTop ∨
      ∃ r : ℝ, value D b +
        D.cost * (((π [] b).1:ℝ) - (decision D (value D) b).1)^2 +
        quad D.weight ((π [] b).2 - (decision D (value D) b).2) ≤ r ∧
        Tendsto (fun n ↦ rollout (joint D) π 0 n [] b) atTop (𝓝 r) := by
  rcases policy_dichotomy (joint D) (attained D) π b with h | ⟨r, hr, ht⟩
  · exact Or.inl h
  have he : value D b = Q (joint D) (value D) b (decision D (value D) b) := by
    rw [← stationary_decision]
    exact stationary_eq _ (attained D) b
  refine Or.inr ⟨r, ?_, ht⟩
  conv_lhs => lhs; lhs; rw [he]
  exact (penalty _ _ _ _).trans hr

theorem certified_intensity (v : B → ℝ) (b : B) :
    |((decision D v b).1:ℝ) - (decision D (value D) b).1| ≤
      D.discount * (dist v (bellman (joint D) (attained D) v) / (1-D.discount)) / D.cost :=
  (sensitivity (base D) D.cost D.reference D.cost_pos v (value D) b).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (residual_bound (joint D) (attained D) v) D.nonneg)
        D.cost_pos.le)

/-- Conditioning first on the leading block then on its residual gives
exactly the next control vector of the stationary solution. -/
theorem split_action {X Z : Type*} [Fintype X] [Fintype Z]
    (P : Task B S (X × Z) I) (b : B) (i : Bool) (x : X) (z : Z)
    (fallback : S → FiniteLaw Z) :
    let p := P.chart.belief b
    let T := P.chart.world.transition i
    let K := P.chart.world.likelihood
    let q := forwardFilter p T (firstSensor K) x
      (first_possible p T K x z ((P.chart.support b).outcome_pos i (x,z)))
    ∃ h : 0 < (residualSensor K x fallback).predictive q z,
      (stationary (joint P) (attained P) (P.chart.update b i (x,z))).2 =
        mean ((residualSensor K x fallback).posterior q z h) P.feature := by
  obtain ⟨h, he⟩ := split_filter (P.chart.belief b) (P.chart.world.transition i)
    P.chart.world.likelihood x z fallback ((P.chart.support b).outcome_pos i (x,z))
  refine ⟨h, ?_⟩
  rw [stationary_decision, he]
  change mean (P.chart.belief _) _ = _
  rw [P.chart.bayes]

end

end FEPComposed.ActiveSeries
