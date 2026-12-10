import FiniteMAP

/-!
# Two erasure reports with a specified dependence

Given either value of a fair hidden bit, an instrument reports it faithfully
or erases it. The law of the two erasure indicators is the same at both truths.
Both readings have the same erasure marginal. Three nonnegative ticket counts
encode the entire coupling, with the same count for each of the two mixed masks.
-/

namespace FEP.FiniteMAP.ErasureCoupling

structure Masks where
  bothErased : Nat
  oneOrder : Nat
  bothRead : Nat

namespace Masks

def tickets (c : Masks) : Nat := c.bothErased + 2 * c.oneOrder + c.bothRead

def erased (c : Masks) : Nat := c.bothErased + c.oneOrder

abbrev Reading := Option Bool

def readings : List Reading := [none, some false, some true]

def pairs : List (Reading × Reading) :=
  readings.flatMap fun x => readings.map fun y => (x, y)

/-- Conditional tickets for the ordered readings at one hidden truth. -/
def cell (c : Masks) : Reading × Reading → Bool → Nat
  | (none, none), _ => c.bothErased
  | (some x, none), t | (none, some x), t => if x = t then c.oneOrder else 0
  | (some x, some y), t => if x = t ∧ y = t then c.bothRead else 0

/-- The pair is a normalized ticket channel when the common denominator is positive. -/
theorem cell_total (c : Masks) (t : Bool) :
    total (fun xy => c.cell xy t) pairs = c.tickets := by
  cases t <;> simp [pairs, readings, cell, total, tickets] <;> omega

/-- Both coordinates have the same erased count and the same faithful reading count. -/
theorem coordinate_marginals (c : Masks) (r : Reading) (t : Bool) :
    let count := match r with
      | none => c.erased
      | some b => if b = t then c.oneOrder + c.bothRead else 0
    total (fun s => c.cell (r, s) t) readings = count ∧
      total (fun s => c.cell (s, r) t) readings = count := by
  cases r with
  | none => cases t <;> simp [cell, total, readings, erased]
  | some b => cases b <;> cases t <;> simp [cell, total, readings]

private theorem attained_min (f : Bool → Nat) :
    f (minimumAction f false [true]) = min (f false) (f true) := by
  apply Nat.le_antisymm
  · exact Nat.le_min.mpr ⟨minimumAction_le f false [true] (by decide : false ∈ [false, true]),
      minimumAction_le f false [true] (by decide : true ∈ [false, true])⟩
  · cases minimumAction f false [true]
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_right _ _

/-- Under zero-one loss the minimizing joint decision makes exactly one mistake
per both-erased ticket. The empirical denominator is twice the per-truth total. -/
theorem pair_mistakes (c : Masks) :
    observedLoss (fun xy => rowLoss [false, true] zeroOneLoss (c.cell xy)) false [true] pairs =
      c.bothErased := by
  unfold observedLoss
  simp only [attained_min]
  simp [pairs, readings, total, cell, rowLoss, zeroOneLoss]

/-- The single-reading comparator pools the second coordinate before optimizing. -/
theorem single_mistakes (c : Masks) :
    observedLoss (fun r => rowLoss [false, true] zeroOneLoss
      (fun t => total (fun s => c.cell (r, s) t) readings)) false [true] readings = c.erased := by
  unfold observedLoss
  simp only [attained_min]
  simp [readings, total, cell, rowLoss, zeroOneLoss, erased]

/-- Sharp integer form of the Fréchet bounds. Every allowable intersection count
occurs at these totals, including the endpoints. -/
theorem attainable_iff (d e b : Nat) :
    (∃ c : Masks, c.tickets = d ∧ c.erased = e ∧ c.bothErased = b) ↔
      b ≤ e ∧ 2 * e ≤ d + b := by
  constructor
  · rintro ⟨⟨both, one, read⟩, hd, he, hb⟩
    change both + 2 * one + read = d at hd
    change both + one = e at he
    change both = b at hb
    constructor <;> omega
  · rintro ⟨h₁, h₂⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h₁
    have enough : b + 2 * a ≤ d := by omega
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le enough
    exact ⟨⟨b, a, c⟩, rfl, rfl, rfl⟩

end Masks

#print axioms Masks.cell_total
#print axioms Masks.coordinate_marginals
#print axioms Masks.pair_mistakes
#print axioms Masks.single_mistakes
#print axioms Masks.attainable_iff

end FEP.FiniteMAP.ErasureCoupling
