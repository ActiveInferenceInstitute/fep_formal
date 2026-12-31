import Init

/-!
A common transition model can implement two different observation schedules.
The statements are parametric in the cost type, including real values and
fixed-point integers. We assume only a binary addition operation. No property
of a norm, optimizer or stochastic kernel is used.
-/
namespace FEP.PolicyTiming

universe u v w

variable {S : Type u} {A : Type v} {V : Type w} [Add V] [Zero V]
variable (step : S → A → S) (cost : S → V)

def before : S → List A → V
  | _, [] => 0
  | s, a :: rest => cost s + before (step s a) rest

def after : S → List A → V
  | _, [] => 0
  | s, a :: rest => cost (step s a) + after (step s a) rest

def finish : S → List A → S
  | s, [] => s
  | s, a :: rest => finish (step s a) rest

/-- A shift of the observation window replaces just the initial cost
with the terminal cost. This identity even holds without commutativity. -/
theorem endpoint (assoc : ∀ x y z : V, (x + y) + z = x + (y + z))
    (lz : ∀ x : V, 0 + x = x) (rz : ∀ x : V, x + 0 = x)
    (as : List A) (s : S) :
    before step cost s as + cost (finish step s as) = cost s + after step cost s as := by
  induction as generalizing s with
  | nil =>
    change 0 + cost s = cost s + 0
    rw [lz, rz]
  | cons a rest ih =>
    change (cost s + before step cost (step s a) rest) + cost (finish step (step s a) rest) =
      cost s + (cost (step s a) + after step cost (step s a) rest)
    rw [assoc, ih]

/-- Every terminal action in the same nonempty cylinder has the same score. -/
theorem terminal_tie (pre : List A) (s : S) (a b : A) :
    before step cost s (pre ++ [a]) = before step cost s (pre ++ [b]) := by
  induction pre generalizing s with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg (fun z => cost s + z) (ih (step s x))

/-- A strict improvement at the last action is impossible for this schedule. -/
theorem no_strict_terminal_gain [LT V] (irr : ∀ x : V, ¬ x < x)
    (pre : List A) (s : S) (a b : A) :
    ¬ before step cost s (pre ++ [a]) < before step cost s (pre ++ [b]) := by
  rw [terminal_tie step cost pre s a b]
  exact irr _

/-- For the successor schedule, universal terminal indifference is equivalent
to equality of next-state costs over actions at each possible starting state. -/
theorem after_tie_iff (rz : ∀ x : V, x + 0 = x) :
    (∀ (pre : List A) (s : S) (a b : A),
        after step cost s (pre ++ [a]) = after step cost s (pre ++ [b])) ↔
    ∀ (s : S) (a b : A), cost (step s a) = cost (step s b) := by
  constructor
  · intro h s a b
    have eq := h [] s a b
    change cost (step s a) + 0 = cost (step s b) + 0 at eq
    rwa [rz, rz] at eq
  · intro h pre s a b
    induction pre generalizing s with
    | nil => exact congrArg (fun z => z + 0) (h s a b)
    | cons x xs ih =>
      exact congrArg (fun z => cost (step s x) + z) (ih (step s x))

theorem schedules_differ :
    after (fun _ a : Nat => a) id 0 [0] ≠ after (fun _ a : Nat => a) id 0 [1] := by
  decide


/-- Score a prefix once. Only its final state matters for extending it. -/
theorem after_append (assoc : ∀ x y z : V, (x + y) + z = x + (y + z))
    (lz : ∀ x : V, 0 + x = x) (s : S) (xs ys : List A) :
    after step cost s (xs ++ ys) =
      after step cost s xs + after step cost (finish step s xs) ys := by
  induction xs generalizing s with
  | nil => exact (lz _).symm
  | cons a xs ih =>
    change cost (step s a) + after step cost (step s a) (xs ++ ys) =
      (cost (step s a) + after step cost (step s a) xs) +
        after step cost (finish step (step s a) xs) ys
    rw [ih, assoc]

/-- In additive natural cost units a prefix cancels even at a nonzero tolerance.
The inequality is inclusive, including at an exact tie. -/
theorem terminal_approx_iff (loss : S → Nat) (s : S) (xs : List A) (a b : A) (tol : Nat) :
    after step loss s (xs ++ [a]) ≤ after step loss s (xs ++ [b]) + tol ↔
    loss (step (finish step s xs) a) ≤ loss (step (finish step s xs) b) + tol := by
  rw [after_append step loss Nat.add_assoc Nat.zero_add,
      after_append step loss Nat.add_assoc Nat.zero_add, Nat.add_assoc]
  exact Nat.add_le_add_iff_left

/-- If a symmetry preserves the score table, equivariance forces the selected
action to be fixed. No minimality or probability assumption is needed. -/
theorem selector_fixed {W : Type w} (pick : (A → W) → A) (rename : A → A) (g : A → W)
    (stable : (fun x => g (rename x)) = g)
    (equivariant : ∀ f, pick (fun x => f (rename x)) = rename (pick f)) :
    rename (pick g) = pick g := by
  exact (equivariant g).symm.trans (congrArg pick stable)

end FEP.PolicyTiming
