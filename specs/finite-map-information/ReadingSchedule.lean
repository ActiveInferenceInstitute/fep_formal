import FiniteMAP

/-!
# Optimal decisions after a finite schedule of faithful erasure sensors

A sensor has two conditional blank counts, one for each hidden bit, and a
common positive ticket denominator. Each nonblank report reveals the bit.
Conditional independence multiplies the ticket counts in an ordered history.
Only the all-blank history can contribute to optimal loss, even if neither
the conditional rates nor the costs of the two mistakes agree.
-/

namespace FEP.FiniteMAP.ReadingSchedule

abbrev Reading := Option Bool

structure Sensor where
  tickets : Nat
  blank : Bool → Nat
  positive : 0 < tickets
  bounded : ∀ t, blank t ≤ tickets

def Sensor.count (s : Sensor) (t : Bool) : Reading → Nat
  | none => s.blank t
  | some r => if r = t then s.tickets - s.blank t else 0

/-- All ordered histories, including conflicting reports with zero tickets. -/
def histories : Nat → List (List Reading)
  | 0 => [[]]
  | n+1 =>
    let tail := histories n
    tail.map (none :: ·) ++ tail.map (some false :: ·) ++ tail.map (some true :: ·)

/-- Conditional mass in product-ticket units for an observed history. -/
def count : List Sensor → Bool → List Reading → Nat
  | [], _, [] => 1
  | s :: ss, t, r :: rs => s.count t r * count ss t rs
  | _, _, _ => 0

private theorem total_map {X Y : Type} (f : Y → Nat) (g : X → Y) (xs : List X) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs <;> simp_all [total]

/-- The sum over all histories at each truth has the common product denominator. -/
theorem count_total (ss : List Sensor) (t : Bool) :
    total (count ss t) (histories ss.length) = (ss.map Sensor.tickets).prod := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.length_cons, histories, total_append, total_map, count, List.map_cons, List.prod_cons]
    simp only [Nat.mul_comm (s.count t _), total_mul_right, ih]
    rw [← Nat.mul_add, ← Nat.mul_add]
    have h := s.bounded t
    have hsum : s.count t none + s.count t (some false) + s.count t (some true) = s.tickets := by
      cases t <;> simpa [Sensor.count] using Nat.add_sub_of_le h
    rw [hsum, Nat.mul_comm]

private def ambiguity (ss : List Sensor) (p q : Nat) : Nat :=
  total (fun h => min (p * count ss false h) (q * count ss true h)) (histories ss.length)

private theorem ambiguity_formula (ss : List Sensor) (p q : Nat) :
    ambiguity ss p q =
      min (p * (ss.map (fun s => s.blank false)).prod)
        (q * (ss.map (fun s => s.blank true)).prod) := by
  induction ss generalizing p q with
  | nil => simp [ambiguity, histories, total, count]
  | cons s ss ih =>
    have step : ambiguity (s :: ss) p q = ambiguity ss (p * s.blank false) (q * s.blank true) := by
      simp [ambiguity, histories, total_append, total_map, count, Sensor.count, total_zero,
        Nat.mul_assoc]
    rw [step, ih]
    simp [Nat.mul_assoc]

private theorem attained_min (f : Bool → Nat) :
    f (minimumAction f false [true]) = min (f false) (f true) := by
  apply Nat.le_antisymm
  · exact Nat.le_min.mpr ⟨minimumAction_le f false [true] (by decide : false ∈ [false, true]),
      minimumAction_le f false [true] (by decide : true ∈ [false, true])⟩
  · cases minimumAction f false [true]
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_right _ _

/-- Conditional count loss from reporting either bit. A mistake at truth `t`
costs `penalty t`. The empirical normalization is the sum of the two prior
weights times the product of the sensor denominators. -/
def reportCost (ss : List Sensor) (prior penalty : Bool → Nat) (h : List Reading) (a : Bool) : Nat :=
  rowLoss [false, true] (fun t r => if t = r then 0 else penalty t)
    (fun t => prior t * count ss t h) a

/-- Likelihood of an ordered transcript consisting entirely of blanks. -/
theorem count_blanks (ss : List Sensor) (t : Bool) :
    count ss t (List.replicate ss.length none) = (ss.map (fun s => s.blank t)).prod := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [List.replicate_succ, count, Sensor.count, ih]

/-- An all-blank transcript can change the optimal report when the two
truths have different erasure probabilities. Equality permits either report. -/
theorem report_false_after_blanks_iff (ss : List Sensor) (prior penalty : Bool → Nat) :
    reportCost ss prior penalty (List.replicate ss.length none) false ≤
      reportCost ss prior penalty (List.replicate ss.length none) true ↔
    (prior true * penalty true) * (ss.map (fun s => s.blank true)).prod ≤
      (prior false * penalty false) * (ss.map (fun s => s.blank false)).prod := by
  simp [reportCost, rowLoss, total, count_blanks, Nat.mul_right_comm]

theorem optimal_loss (ss : List Sensor) (prior penalty : Bool → Nat) :
    observedLoss (reportCost ss prior penalty) false [true] (histories ss.length) =
      min ((prior false * penalty false) * (ss.map (fun s => s.blank false)).prod)
        ((prior true * penalty true) * (ss.map (fun s => s.blank true)).prod) := by
  rw [← ambiguity_formula]
  unfold observedLoss ambiguity
  simp only [attained_min]
  congr 1
  funext h
  simp [reportCost, rowLoss, total, Nat.mul_right_comm, Nat.min_comm]

/-- A fixed sensor used independently any number of times. At horizon zero
both powers are one, recovering the optimal fixed report. -/
theorem optimal_loss_repeat (s : Sensor) (n : Nat) (prior penalty : Bool → Nat) :
    observedLoss (reportCost (List.replicate n s) prior penalty) false [true] (histories n) =
      min ((prior false * penalty false) * s.blank false ^ n)
        ((prior true * penalty true) * s.blank true ^ n) := by
  simpa using optimal_loss (List.replicate n s) prior penalty

#print axioms count_total
#print axioms count_blanks
#print axioms report_false_after_blanks_iff
#print axioms optimal_loss
#print axioms optimal_loss_repeat

end FEP.FiniteMAP.ReadingSchedule
