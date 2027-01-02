import ExactControl

/-! Deterministic error certificates for a two-step decision. Estimated and
realized costs have the same units. Reports may repeat. No independence
or probabilistic calibration assumption enters the comparison. -/

namespace FEP.ExactControl

open FEP.FiniteMAP FEP.PolicyTrees

namespace Problem

variable {A Y : Type} {p q : Problem A Y} {f g : Nat} {d e : Y → Nat}

/-- Only the listed actions and reports require bounds. Use a separate
certificate in each direction to allow asymmetric estimation errors. -/
structure Upper (p q : Problem A Y) (feeError : Nat) (err : Y → Nat) : Prop where
  menu : p.first :: p.rest = q.first :: q.rest
  rows : p.reports = q.reports
  fee : ∀ a ∈ p.first :: p.rest, p.fee a ≤ q.fee a + feeError
  cost : ∀ a ∈ p.first :: p.rest, ∀ y ∈ p.reports, ∀ b ∈ p.first :: p.rest,
    p.cost a y b ≤ q.cost a y b + err y

def budget (p : Problem A Y) (feeError : Nat) (err : Y → Nat) : Nat :=
  feeError + total err p.reports

theorem Upper.transport (h : Upper p q f d) {t : PolicyTree A Y 2}
    (ht : p.Allowed t) : q.Allowed t := by
  unfold Allowed
  rw [← h.menu, ← h.rows]
  exact ht

theorem Upper.bill_le (h : Upper p q f d) (t : PolicyTree A Y 2) (ht : p.Allowed t) :
    p.bill t ≤ q.bill t + p.budget f d := by
  have rows := total_le_add_error (fun y => p.cost t.1 y (t.2 y).1)
    (fun y => q.cost t.1 y (t.2 y).1) d p.reports
    (fun y hy => h.cost _ ht.1 y hy _ (ht.2 y hy))
  unfold bill budget
  rw [← h.rows, Nat.add_add_add_comm (q.fee t.1)]
  exact Nat.add_le_add (h.fee _ ht.1) rows

/-- Deploy the plan chosen under p and pay actual costs under q.
One error allowance applies to the deployed plan and one to its competitor. -/
theorem deployment_regret (up : Upper p q f d) (down : Upper q p g e)
    (t : PolicyTree A Y 2) (ht : q.Allowed t) :
    q.bill p.plan ≤ q.bill t + (p.budget f d + q.budget g e) := by
  have compare := Nat.le_trans (p.plan_optimal t (down.transport ht))
    (up.bill_le t (down.transport ht))
  rw [← Nat.add_assoc]
  exact Nat.le_trans (down.bill_le _ (up.transport p.plan_allowed))
    (Nat.add_le_add_right compare _)

/-- Check every competing first action using nominal scores alone. -/
def marginCheck [DecidableEq A] (p : Problem A Y) (allowance : Nat) : Bool :=
  let chosen := p.initial
  let threshold := p.score chosen + allowance
  (p.first :: p.rest).all fun a => decide (a = chosen ∨ threshold < p.score a)

/-- A strict nominal margin protects the root decision. The second
decision can still change after observing a report. -/
theorem initial_stable [DecidableEq A] (up : Upper p q f d) (down : Upper q p g e)
    (pass : p.marginCheck (q.budget g e + p.budget f d) = true) :
    q.initial = p.initial := by
  have allowed := down.transport q.plan_allowed
  have best : p.score q.initial ≤ p.bill q.plan :=
    Nat.add_le_add_left (observedLoss_le_policy (p.cost q.initial) p.first p.rest p.reports
      (fun y => (q.plan.2 y).1) allowed.2) _
  have upper := Nat.le_trans best (deployment_regret down up _ p.plan_allowed)
  have test := List.all_eq_true.mp pass q.initial allowed.1
  exact (of_decide_eq_true test).resolve_right (Nat.not_lt_of_ge upper)

end Problem

namespace StabilityExample

/-- A nominal tie and a one-unit fee change in each direction.
Both problems retain a report-dependent second decision. -/
def quote (actual : Bool) : Problem Bool Bool where
  first := false
  rest := [true]
  reports := [false, true]
  fee a := if actual then (if a then 0 else 2) else 1
  cost _ y b := if y == b then 0 else 3

theorem fee_shift (x y : Bool) : Problem.Upper (quote x) (quote y) 1 (fun _ => 0) := by
  -- Opposite directions are the only distinct quotes in this model.
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro a _
    cases x <;> cases y <;> cases a <;> decide
  · intro a _ z _ b _
    exact Nat.le_refl _

/-- Equality in the regret bound is attainable. At equality in the
margin comparison, the first decision really can change. -/
theorem tight :
    (quote true).bill (quote false).plan = (quote true).bill (quote true).plan + 2 ∧
    (quote true).initial ≠ (quote false).initial ∧
    (quote true).score false = (quote true).score true + 2 := by decide

#guard (quote true).marginCheck 1
#guard !(quote true).marginCheck 2
#guard !(quote false).marginCheck 0
#guard (sensor 1).marginCheck 0
#guard !(sensor 2).marginCheck 0
#guard ({sensor 1 with reports := [false, true, false]} : Problem Bool Bool).budget
  2 (fun y => if y then 3 else 1) == 7

end StabilityExample
end FEP.ExactControl
