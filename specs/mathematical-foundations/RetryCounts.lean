import Std

/-!
# Integer certificate for the half-reliable retry test

Each reset episode contributes one of three categories. Their numerators
over 40 are (30, 8, 2) and (30, 5, 5). Among k visible retries,
j of them echo command zero. The threshold ratio is 2^35 / 5^15. No floating
point or compiled decision procedure enters these calculations.

This module checks the closed integer enumeration and threshold inequalities.
Interpreting these sums as probabilities for the raw process, including
the multinomial multiplicities and sufficient statistic, is proved
in RetryDecision.
-/
namespace FEP.RetryCounts

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def through (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (f 0) (fun i x => x + f (i+1)) n

def copies (n k j : Nat) : Nat :=
  (fact n / (fact k * fact (n-k))) * (fact k / (fact j * fact (k-j)))

def numerator (n k j : Nat) (candidate : Bool) : Nat :=
  copies n k j * 30^(n-k) * (if candidate then 8^j * 2^(k-j) else 5^k)

def tally (n : Nat) (candidate : Bool) (select : Nat → Nat → Bool) : Nat :=
  through n fun k => through k fun j =>
    if select (8^j * 2^(k-j) * 5^15) (5^k * 2^35) then numerator n k j candidate else 0

def above (n : Nat) (candidate : Bool) := tally n candidate (fun a b => decide (b < a))

def tied (n : Nat) (candidate : Bool) := tally n candidate (fun a b => a == b)

/-- Conditional acceptance at the threshold is coinTop / coinBottom. -/
def coinTop (n : Nat) := 40^n - 10 * above n false
def coinBottom (n : Nat) := 10 * tied n false

def accepted (n : Nat) (candidate : Bool) :=
  above n candidate * coinBottom n + tied n candidate * coinTop n

def denominator (n : Nat) := 40^n * coinBottom n

def valid (n : Nat) : Prop :=
  tally n true (fun _ _ => true) = 40^n ∧
  tally n false (fun _ _ => true) = 40^n ∧
  0 < coinTop n ∧ coinTop n ≤ coinBottom n ∧ 0 < denominator n ∧
  10 * accepted n false = denominator n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem below : valid 63 ∧ 10 * accepted 63 true < 9 * denominator 63 ∧
    8965605 * denominator 63 ≤ 10000000 * accepted 63 true ∧
    10000000 * accepted 63 true < 8965615 * denominator 63 := by
  unfold valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem above_target : valid 64 ∧ 9 * denominator 64 ≤ 10 * accepted 64 true ∧
    9003575 * denominator 64 ≤ 10000000 * accepted 64 true ∧
    10000000 * accepted 64 true < 9003585 * denominator 64 := by
  unfold valid
  decide +kernel

end FEP.RetryCounts
