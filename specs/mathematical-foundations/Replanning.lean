import MixtureRecovery

/-!
# Resampling an action after every reconstructed observation

The original policy and its replacement may choose different distributions
over controls at any history. Both see only their own action/report history.
The simulator maintains the original filter, even when its conditional state
law is different. Histories are stored in reverse time order.
-/

namespace FEP.Replanning
open AdaptiveRecovery PolicyTrees DecisionSufficiency MixtureRecovery PolicyStability
noncomputable section

variable {S A Y Z : Type*} [Fintype S] [Fintype A] [Fintype Y] [Fintype Z]

abbrev History (A Y : Type*) := List (A × Y)

theorem swap (p : FiniteLaw S) (u : FiniteLaw A) (f : S → A → ℝ) :
    mean p (fun x => mean u (f x)) = average u (fun a => mean p (fun x => f x a)) := by
  simp only [mean, average, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (T : A → FiniteKernel S S) (K : A → FiniteKernel S Y)
  (G : A → FiniteKernel Y Z)
  (P Q : History A Y → FiniteLaw A) (loss : History A Y → S → ℝ)

def rollout (sim : Bool) : ℕ → History A Y → FiniteLaw S → S → ℝ
  | 0, h, _, x => loss h x
  | n+1, h, p, x =>
    mean (if sim then Q h else P h) fun a =>
      let q := (T a).predictive p
      let L := if sim then decoded q (K a) (G a) else K a
      mean ((T a).row x) fun s => mean (L.row s) fun y =>
        rollout sim n ((a,y)::h) (sensedBelief q (K a) y q) s

/-- Budget for one selected action and an arbitrary bound on each continuation. -/
def conditional (c : History A Y → FiniteLaw S → ℝ) (h : History A Y)
    (p : FiniteLaw S) (a : A) : ℝ :=
  let q := (T a).predictive p
  charge q (K a) (G a) + ∑ y, (K a).predictive q y * c ((a,y)::h) (sensedBelief q (K a) y q)

def bound : ℕ → History A Y → FiniteLaw S → ℝ
  | 0, _, _ => 0
  | n+1, h, p => 1 - overlap (P h) (Q h) +
    ∑ a, min (P h a) (Q h a) * min 1 (conditional T K G (bound n) h p a)

theorem in_range (hl : ∀ h x, loss h x ∈ Set.Icc (0 : ℝ) 1)
    (sim : Bool) (n : ℕ) (h : History A Y) (p : FiniteLaw S) (x : S) :
    rollout T K G P Q loss sim n h p x ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing h p x with
  | zero => exact hl _ _
  | succ n ih =>
    rw [rollout]
    exact mean_range _ _ fun a => mean_range _ _ fun s =>
      mean_range _ _ fun y => ih _ _ s

theorem bound_range (n : ℕ) (h : History A Y) (p : FiniteLaw S) :
    bound T K G P Q n h p ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing h p with
  | zero => simp [bound]
  | succ n ih =>
    rw [bound]
    have m (a : A) : 0 ≤ min (P h a) (Q h a) := le_min ((P h).nonneg a) ((Q h).nonneg a)
    constructor
    · apply add_nonneg
      · exact sub_nonneg.mpr ((Finset.sum_le_sum (s := Finset.univ) fun a _ =>
          min_le_left (P h a) (Q h a)).trans (P h).sum_one.le)
      · refine Finset.sum_nonneg fun a _ => mul_nonneg (m a) (le_min zero_le_one ?_)
        exact add_nonneg (charge_nonneg _ _ _) (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (FiniteLaw.nonneg _ _) (ih _ _).1)
    · rw [sub_add, sub_le_self_iff]
      exact sub_nonneg.mpr (Finset.sum_le_sum fun a _ =>
        mul_le_of_le_one_right (m a) (min_le_left _ _))

theorem replanning_bound (hl : ∀ h x, loss h x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (h : History A Y) (p : FiniteLaw S) :
    |mean p (rollout T K G P Q loss false n h p) -
      mean p (rollout T K G P Q loss true n h p)| ≤ bound T K G P Q n h p := by
  induction n generalizing h p with
  | zero => simp [mean, rollout, bound]
  | succ n ih =>
    let q := fun a => (T a).predictive p
    let B := fun a y => sensedBelief (q a) (K a) y (q a)
    let f := fun sim a y => rollout T K G P Q loss sim n ((a,y)::h) (B a y)
    let R := fun (sim : Bool) a => if sim then decoded (q a) (K a) (G a) else K a
    let J := fun a (L : FiniteKernel S Y) sim =>
      mean (q a) fun s => mean (L.row s) fun y => f sim a y s
    have step (sim : Bool) :
        mean p (rollout T K G P Q loss sim (n+1) h p) =
          average (if sim then Q h else P h) (fun a => J a (R sim a) sim) := by
      conv_lhs =>
        arg 2
        change fun x => rollout T K G P Q loss sim (n+1) h p x
        ext x
        rw [rollout]
      rw [swap]
      unfold average
      refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
      exact transport p (T a) _
    have range (sim : Bool) (a : A) : J a (R sim a) sim ∈ Set.Icc (0 : ℝ) 1 :=
      mean_range _ _ fun s => mean_range _ _ fun _ =>
        in_range T K G P Q loss hl sim n _ _ s
    rw [step, step, bound]
    refine overlap_bound (P h) (Q h) _ _ (conditional T K G (bound T K G P Q n) h p)
      (range false) (range true) ?_
    intro a
    rw [abs_sub_comm]
    refine (abs_sub_le _ (J a (K a) true) _).trans (add_le_add
      (single (q a) (K a) (G a) (f true a)
        (fun y s => in_range T K G P Q loss hl true n _ _ s)) ?_)
    change |J a (K a) true - J a (K a) false| ≤
      ∑ y, (K a).predictive (q a) y * bound T K G P Q n ((a,y)::h) (B a y)
    unfold J
    rw [disintegrate (q a) (K a) (f true a), disintegrate (q a) (K a) (f false a),
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (((K a).predictive (q a)).nonneg y), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (ih _ _) (((K a).predictive (q a)).nonneg y)

end
end FEP.Replanning
