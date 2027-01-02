import FiniteMAP
import FepSketches.policy_tree

/-! Two decisions with a report in between. All terms use the same count units.
Fees are already scaled by the common denominator. Cost rows may be zero. -/

namespace FEP.ExactControl

open FEP.FiniteMAP FEP.PolicyTrees

variable {A Y : Type}

structure Problem (A Y : Type) where
  first : A
  rest : List A
  reports : List Y
  fee : A → Nat
  cost : A → Y → A → Nat

namespace Problem

variable (p : Problem A Y)

def score (a : A) : Nat :=
  p.fee a + observedLoss (p.cost a) p.first p.rest p.reports

def initial : A := minimumAction p.score p.first p.rest

def respond (a : A) (y : Y) : A :=
  minimumAction (p.cost a y) p.first p.rest

/-- Produce a depth-two tree with executable report-dependent branches. -/
def plan : PolicyTree A Y 2 :=
  (p.initial, fun y => (p.respond p.initial y, fun _ => PUnit.unit))

def bill (t : PolicyTree A Y 2) : Nat :=
  p.fee t.1 + total (fun y => p.cost t.1 y (t.2 y).1) p.reports

def Allowed (t : PolicyTree A Y 2) : Prop :=
  t.1 ∈ p.first :: p.rest ∧ ∀ y ∈ p.reports, (t.2 y).1 ∈ p.first :: p.rest

theorem plan_allowed : p.Allowed p.plan :=
  ⟨minimumAction_mem _ _ _, fun _ _ => minimumAction_mem _ _ _⟩

theorem bill_plan : p.bill p.plan = p.score p.initial := rfl

/-- Compare against every admissible contingent plan, including a different
first action. The supplied list determines multiplicity and the tie order. -/
theorem plan_optimal (t : PolicyTree A Y 2) (h : p.Allowed t) :
    p.bill p.plan ≤ p.bill t := by
  rw [bill_plan]
  exact Nat.le_trans (minimumAction_le p.score p.first p.rest h.1)
    (Nat.add_le_add_left
      (observedLoss_le_policy (p.cost t.1) p.first p.rest p.reports
        (fun y => (t.2 y).1) h.2) _)

def certified : {t : PolicyTree A Y 2 // p.Allowed t ∧ ∀ u, p.Allowed u → p.bill t ≤ p.bill u} :=
  ⟨p.plan, p.plan_allowed, p.plan_optimal⟩

end Problem

/-- The paid sensor wins against two units of unavoidable loss. -/
def sensor (price : Nat) : Problem Bool Bool where
  first := false
  rest := [true]
  reports := [false, true]
  fee a := if a then price else 0
  cost a y b := if a then (if y == b then 0 else 3) else 1

#guard (sensor 1).certified.val.1 == true
#guard ((sensor 1).certified.val.2 false).1 == false
#guard ((sensor 1).certified.val.2 true).1 == true
#guard (sensor 1).bill (sensor 1).certified.val == 1
#guard (sensor 2).certified.val.1 == false
#guard (sensor 3).certified.val.1 == false
#guard ({sensor 1 with reports := []} : Problem Bool Bool).certified.val.1 == false

end FEP.ExactControl
