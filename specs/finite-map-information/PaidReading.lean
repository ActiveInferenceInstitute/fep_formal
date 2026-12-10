import ReadingSchedule

/-!
# Paying for a finite schedule of truthful erasure readings

At each history a policy reports a bit or purchases the next offered sensor.
Purchases incur a price at either truth. A bought reading is fresh conditional
on that same truth. Reports incur loss only for a mistake. All prices and
penalties use a common integer unit, so rational prices can be represented
by clearing their denominators.
-/

namespace FEP.FiniteMAP.PaidReading

open ReadingSchedule

structure Offer where
  sensor : Sensor
  price : Nat

/-- A purchase may use a different subtree for each of blank, false, and true. -/
inductive Policy : Nat → Type where
  | report {n} (a : Bool) : Policy n
  | buy {n} (blank zero one : Policy n) : Policy (n+1)

/-- Remaining product of conditional ticket denominators. -/
def scale : List Offer → Nat
  | [] => 1
  | o :: os => o.sensor.tickets * scale os

theorem scale_pos (os : List Offer) : 0 < scale os := by
  induction os with
  | nil => decide
  | cons o os ih => exact Nat.mul_pos o.sensor.positive ih

/-- A branch has unnormalized prior weights p for false and q for true. -/
def mistake (penalty : Bool → Nat) (p q : Nat) (a : Bool) : Nat :=
  if a then p * penalty false else q * penalty true

def stopCost (penalty : Bool → Nat) (os : List Offer) (p q : Nat) : Nat :=
  min (p * penalty false) (q * penalty true) * scale os

def purchaseCost (o : Offer) (os : List Offer) (p q : Nat) : Nat :=
  (p + q) * o.price * scale (o :: os)

/-- Total cost in common ticket units. To obtain expected cost divide by
(p+q) times the schedule scale when the starting weight is positive. -/
def score (penalty : Bool → Nat) : (os : List Offer) → Nat → Nat → Policy os.length → Nat
  | [], p, q, .report a => mistake penalty p q a
  | o :: os, p, q, .report a => mistake penalty p q a * scale (o :: os)
  | o :: os, p, q, .buy blank zero one =>
      purchaseCost o os p q +
        score penalty os (p * o.sensor.blank false) (q * o.sensor.blank true) blank +
        score penalty os (p * (o.sensor.tickets - o.sensor.blank false)) 0 zero +
        score penalty os 0 (q * (o.sensor.tickets - o.sensor.blank true)) one

private theorem score_report (penalty : Bool → Nat) (os : List Offer) (p q : Nat) (a : Bool) :
    score penalty os p q (.report a) = mistake penalty p q a * scale os := by
  cases os <;> simp [score, scale]

def bestReport (penalty : Bool → Nat) (p q : Nat) : Bool :=
  decide (p * penalty false < q * penalty true)

private theorem bestReport_cost (penalty : Bool → Nat) (p q : Nat) :
    mistake penalty p q (bestReport penalty p q) = min (p * penalty false) (q * penalty true) := by
  by_cases h : p * penalty false < q * penalty true
  · simp [mistake, bestReport, h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [mistake, bestReport, h, Nat.min_eq_right (Nat.le_of_not_gt h)]

/-- Bellman value. A reveal can be reported immediately with zero remaining
loss. Only the blank branch needs another optimal stopping decision. -/
def value (penalty : Bool → Nat) : List Offer → Nat → Nat → Nat
  | [], p, q => stopCost penalty [] p q
  | o :: os, p, q => min (stopCost penalty (o :: os) p q)
      (purchaseCost o os p q + value penalty os (p * o.sensor.blank false) (q * o.sensor.blank true))

def continueCost (penalty : Bool → Nat) (o : Offer) (os : List Offer) (p q : Nat) : Nat :=
  purchaseCost o os p q + value penalty os (p * o.sensor.blank false) (q * o.sensor.blank true)

/-- Stop on a tie. On a purchase, a revealed bit is reported immediately. -/
def optimal (penalty : Bool → Nat) : (os : List Offer) → Nat → Nat → Policy os.length
  | [], p, q => .report (bestReport penalty p q)
  | o :: os, p, q => if stopCost penalty (o :: os) p q ≤ continueCost penalty o os p q then
      .report (bestReport penalty p q)
    else .buy (optimal penalty os (p * o.sensor.blank false) (q * o.sensor.blank true)) (.report false) (.report true)

theorem horizon_zero (penalty : Bool → Nat) (p q : Nat) :
    value penalty [] p q = min (p * penalty false) (q * penalty true) := by simp [value, stopCost, scale]

theorem bellman (penalty : Bool → Nat) (o : Offer) (os : List Offer) (p q : Nat) :
    value penalty (o :: os) p q =
      min (stopCost penalty (o :: os) p q) (continueCost penalty o os p q) := rfl

/-- Lower bound for every deterministic history-dependent policy, including
policies that continue to pay even after a reveal. -/
theorem value_le_score (penalty : Bool → Nat) (os : List Offer) (p q : Nat) (policy : Policy os.length) :
    value penalty os p q ≤ score penalty os p q policy := by
  induction os generalizing p q with
  | nil =>
    cases policy with
    | report a => cases a <;> simp [horizon_zero, score, mistake] <;> omega
  | cons o os ih =>
    cases policy with
    | report a =>
      refine Nat.le_trans (Nat.min_le_left _ _) ?_
      rw [score_report]
      unfold stopCost
      apply Nat.mul_le_mul_right
      cases a <;> simp [mistake] <;> omega
    | buy blank zero one =>
      apply Nat.le_trans (Nat.min_le_right _ _)
      have h := ih (p * o.sensor.blank false) (q * o.sensor.blank true) blank
      simp only [score]
      omega

theorem optimal_attains (penalty : Bool → Nat) (os : List Offer) (p q : Nat) :
    score penalty os p q (optimal penalty os p q) = value penalty os p q := by
  induction os generalizing p q with
  | nil => simp [optimal, score, bestReport_cost, horizon_zero]
  | cons o os ih =>
    rw [bellman]
    simp only [optimal]
    split
    next h => rw [Nat.min_eq_left h, score_report, bestReport_cost, stopCost]
    next h =>
      rw [Nat.min_eq_right (Nat.le_of_not_ge h)]
      simp [score, score_report, mistake, continueCost, ih]

/-- Randomizing at the outset over a finite list of policies cannot beat
the Bellman value. Nonnegative weights need not sum to one; the bound
includes the total weight on the left. -/
theorem value_le_mixture (penalty : Bool → Nat) (os : List Offer) (p q : Nat)
    (mix : List (Nat × Policy os.length)) :
    total (fun entry => entry.1) mix * value penalty os p q ≤
      total (fun entry => entry.1 * score penalty os p q entry.2) mix := by
  induction mix with
  | nil => simp [total]
  | cons entry rest ih =>
    simp only [total, Nat.add_mul] at *
    exact Nat.add_le_add (Nat.mul_le_mul_left entry.1 (value_le_score penalty os p q entry.2)) ih

/-- Equality of the stop and continue costs certifies two optimal initial
actions: report now, or buy and use optimal continuation after a blank. -/
theorem both_attain_at_tie (penalty : Bool → Nat) (o : Offer) (os : List Offer) (p q : Nat)
    (h : stopCost penalty (o :: os) p q = continueCost penalty o os p q) :
    score penalty (o :: os) p q (.report (bestReport penalty p q)) = value penalty (o :: os) p q ∧
      score penalty (o :: os) p q
        (.buy (optimal penalty os (p * o.sensor.blank false) (q * o.sensor.blank true))
          (.report false) (.report true)) = value penalty (o :: os) p q := by
  rw [bellman, ← h, Nat.min_self]
  constructor
  · rw [score_report, bestReport_cost, stopCost]
  · rw [h]
    simp [score, score_report, mistake, optimal_attains, continueCost]

namespace HalfErasure

def offer (k : Nat) : Offer where
  sensor := ⟨2, fun _ => 1, by decide, fun _ => by decide⟩
  price := k

/-- k is the fee and u the mistake penalty in common currency units. -/
def fairValue (k u n : Nat) : Nat :=
  value (fun _ => u) (List.replicate n (offer k)) 1 1

private theorem scale_replicate (k n : Nat) : scale (List.replicate n (offer k)) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, scale, ih, Nat.pow_succ]
    exact Nat.mul_comm 2 _

private theorem stop_eq (k u n : Nat) :
    stopCost (fun _ => u) (List.replicate n (offer k)) 1 1 = u * 2^n := by
  simp [stopCost, scale_replicate]

private theorem more_eq (k u n : Nat) :
    continueCost (fun _ => u) (offer k) (List.replicate n (offer k)) 1 1 =
      (4*k) * 2^n + fairValue k u n := by
  change 2 * k * (2 * scale (List.replicate n (offer k))) + fairValue k u n = _
  rw [scale_replicate]
  change 2 * k * (2 * 2^n) + _ = (2 * 2) * k * 2^n + _
  ac_rfl

private theorem fair_le_stop (k u n : Nat) : fairValue k u n ≤ u * 2^n := by
  calc
    _ ≤ _ := value_le_score (fun _ => u) (List.replicate n (offer k)) 1 1 (.report false)
    _ = _ := by simp [score_report, mistake, scale_replicate]

/-- For k ≥ u/4 the fixed report already attains the optimum at every
horizon. The denominator at horizon n is 2·2^n, so the risk is u/2. -/
theorem expensive_value (k u : Nat) (h : u ≤ 4*k) (n : Nat) :
    fairValue k u n = u * 2^n := by
  induction n with
  | zero => simp [fairValue, horizon_zero]
  | succ n ih =>
    unfold fairValue
    rw [List.replicate_succ, bellman, more_eq, ih]
    have hs := stop_eq k u (n+1)
    rw [List.replicate_succ] at hs
    rw [hs, Nat.pow_succ, ← Nat.mul_assoc]
    apply Nat.min_eq_left
    have := Nat.mul_le_mul_right (2^n) h
    omega

/-- When four times the fee is at most the mistake loss, buying until
the first reveal or the horizon attains the optimum. The normalized value
is 2k(1−2⁻ⁿ) + u/(2·2ⁿ), including the tie and the empty horizon. -/
theorem cheap_value (k u : Nat) (h : 4*k ≤ u) (n : Nat) :
    fairValue k u n = u + (4*k) * (2^n - 1) := by
  induction n with
  | zero => simp [fairValue, horizon_zero]
  | succ n ih =>
    have hs := stop_eq k u (n+1)
    rw [List.replicate_succ] at hs
    have choose : 4*k * 2^n + fairValue k u n ≤ u * (2^n * 2) := by
      have := fair_le_stop k u n
      have := Nat.mul_le_mul_right (2^n) h
      rw [← Nat.mul_assoc]
      omega
    unfold fairValue
    rw [List.replicate_succ, bellman, more_eq, hs, Nat.pow_succ, Nat.min_eq_right choose, ih]
    have hp : 0 < 2^n := Nat.pow_pos (by decide)
    have split : 2^n * 2 - 1 = 2^n + (2^n - 1) := by omega
    rw [split, Nat.mul_add]
    omega

/-- For positive horizons, buying is strictly better than stopping exactly
when four times the fee is below the unit of mistake loss. -/
theorem buy_iff (k u n : Nat) :
    continueCost (fun _ => u) (offer k) (List.replicate n (offer k)) 1 1 <
      stopCost (fun _ => u) (offer k :: List.replicate n (offer k)) 1 1 ↔ 4*k < u := by
  have hs := stop_eq k u (n+1)
  rw [List.replicate_succ] at hs
  rw [more_eq, hs, Nat.pow_succ, ← Nat.mul_assoc]
  constructor
  · intro hb
    by_cases h : 4*k < u
    · exact h
    · have hi : u ≤ 4*k := by omega
      rw [expensive_value k u hi n] at hb
      have := Nat.mul_le_mul_right (2^n) hi
      omega
  · intro h
    have hi := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^n)
    have := fair_le_stop k u n
    omega

/-- When u = 4k the two initial actions have exactly the same optimal continuation value. -/
theorem tie_at_quarter (k n : Nat) :
    continueCost (fun _ => 4*k) (offer k) (List.replicate n (offer k)) 1 1 =
      stopCost (fun _ => 4*k) (offer k :: List.replicate n (offer k)) 1 1 := by
  have hs := stop_eq k (4*k) (n+1)
  rw [List.replicate_succ] at hs
  rw [more_eq, expensive_value _ _ (Nat.le_refl _) _, hs, Nat.pow_succ, ← Nat.mul_assoc]
  omega

/-- Above the break-even fee, purchasing is strictly worse even when
the remaining horizon permits optimal continuation after a blank. -/
theorem stop_strict (k u n : Nat) (h : u < 4*k) :
    stopCost (fun _ => u) (offer k :: List.replicate n (offer k)) 1 1 <
      continueCost (fun _ => u) (offer k) (List.replicate n (offer k)) 1 1 := by
  have hs := stop_eq k u (n+1)
  rw [List.replicate_succ] at hs
  rw [more_eq, expensive_value _ _ (Nat.le_of_lt h) _, hs, Nat.pow_succ, ← Nat.mul_assoc]
  have := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^n)
  omega

end HalfErasure

/-- Convert ticket costs to expected currency units. A positive prior mass
and a positive number of price ticks per currency unit are required. -/
def expected (os : List Offer) (p q ticks : Nat) (_ : 0 < p + q) (_ : 0 < ticks) (amount : Nat) : Rat :=
  (amount : Rat) / (((p + q) * scale os * ticks : Nat) : Rat)

/-- A comparison policy that purchases after every blank until the schedule
runs out, stops on a reveal, and minimizes mistake loss at the horizon. -/
def untilReveal (penalty : Bool → Nat) : (os : List Offer) → Nat → Nat → Policy os.length
  | [], p, q => .report (bestReport penalty p q)
  | o :: os, p, q => .buy
      (untilReveal penalty os (p * o.sensor.blank false) (q * o.sensor.blank true))
      (.report false) (.report true)

namespace Examples

/-- One eighth of one currency unit per purchase, and one currency unit per mistake. -/
theorem fair_eighth :
    let risk := fun n =>
      expected (List.replicate n (HalfErasure.offer 1)) 1 1 8 (by decide) (by decide)
        (HalfErasure.fairValue 1 8 n)
    [risk 0, risk 1, risk 2, risk 3] = [1/2, 3/8, 5/16, 9/32] := by decide +kernel

/-- This sensor blanks with probability 1/4 at false and 3/4 at true. -/
def asymmetric (k : Nat) : Offer where
  sensor := ⟨4, fun t => if t then 3 else 1, by decide, fun t => by cases t <;> decide⟩
  price := k

/-- With prior counts 4:1 the first blank still favors false. Two blanks
favor true. The one- and two-opportunity prices for strict improvement are
respectively u/20 and u/9 in the same units as the mistake cost u. -/
theorem lookahead_thresholds (k u : Nat) :
    (continueCost (fun _ => u) (asymmetric k) [] 4 1 <
        stopCost (fun _ => u) [asymmetric k] 4 1 ↔ 20*k < u) ∧
    (continueCost (fun _ => u) (asymmetric k) [asymmetric k] 4 1 <
        stopCost (fun _ => u) [asymmetric k, asymmetric k] 4 1 ↔ 9*k < u) := by
  change ((4 + 1) * k * 4 + min (4 * u) (3 * u) * 1 < min (4 * u) (1 * u) * 4 ↔ 20*k < u) ∧
    ((4 + 1) * k * 16 + min (min (4 * u) (3 * u) * 4) ((4 + 3) * k * 4 +
      min (4 * u) (9 * u) * 1) < min (4 * u) (1 * u) * 16 ↔ 9*k < u)
  rw [Nat.min_eq_right (show 3*u ≤ 4*u by omega), Nat.min_eq_left (show 4*u ≤ 9*u by omega),
    Nat.min_eq_right (show 1*u ≤ 4*u by omega)]
  constructor
  · constructor <;> intro hlt <;> omega
  · by_cases h : 3*u * 4 ≤ (4+3)*k*4 + 4*u*1
    · rw [Nat.min_eq_left h]
      constructor <;> intro hlt <;> omega
    · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]
      constructor <;> intro hlt <;> omega

/-- At fee 1/12, stopping wins with one opportunity even though purchasing
wins with two. The second purchase is made after a blank. -/
theorem lookahead_reversal :
    let o := asymmetric 1
    let loss := fun _ : Bool => 12
    expected [o] 4 1 12 (by decide) (by decide) (value loss [o] 4 1) = 1/5 ∧
      expected [o] 4 1 12 (by decide) (by decide) (continueCost loss o [] 4 1) = 7/30 ∧
      expected [o,o] 4 1 12 (by decide) (by decide) (value loss [o,o] 4 1) = 13/80 ∧
      continueCost loss o [] 4 3 < stopCost loss [o] 4 3 := by decide +kernel

/-- At fee 1/16 under a fair prior, buying until reveal at maximum depths
0 to 4 gives the five costs below. With four opportunities the Bellman
policy stops on three blanks instead of purchasing the fourth reading. -/
theorem interior_stop :
    let o := asymmetric 1
    let loss := fun _ : Bool => 16
    let capped := fun n =>
      let os := List.replicate n o
      expected os 1 1 16 (by decide) (by decide) (score loss os 1 1 (untilReveal loss os 1 1))
    [capped 0, capped 1, capped 2, capped 3, capped 4] = [1/2, 3/16, 1/8, 31/256, 33/256] ∧
      expected (List.replicate 4 o) 1 1 16 (by decide) (by decide)
        (value loss (List.replicate 4 o) 1 1) = 31/256 ∧
      stopCost loss [o] 1 27 < continueCost loss o [] 1 27 := by decide +kernel

end Examples

#print axioms scale_pos
#print axioms horizon_zero
#print axioms bellman
#print axioms value_le_score
#print axioms optimal_attains
#print axioms value_le_mixture
#print axioms both_attain_at_tie
#print axioms HalfErasure.expensive_value
#print axioms HalfErasure.cheap_value
#print axioms HalfErasure.buy_iff
#print axioms HalfErasure.tie_at_quarter
#print axioms HalfErasure.stop_strict
#print axioms Examples.fair_eighth
#print axioms Examples.lookahead_thresholds
#print axioms Examples.lookahead_reversal
#print axioms Examples.interior_stop

end FEP.FiniteMAP.PaidReading
