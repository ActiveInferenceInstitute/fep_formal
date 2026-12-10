import ChannelComposition

/-!
# Optimal classification after repeated binary noise

At each step the same channel draws a fresh ticket: `keep` tickets transmit
the current label and `flip` tickets invert it. Only the final output is
observed. At depth zero the input is still available; the empty sequence has
one preserving realization. Every longer sequence preserves the input exactly
when the number of flips is even.
-/

namespace FEP.FiniteMAP.RepeatedChannel

open BinaryFourToOne (symmetric binaryCost)

/-- Counts of ticket sequences that preserve or invert the original label. -/
structure Tickets where
  kept : Nat
  flipped : Nat

/-- Append one independent transmission. Two inversions restore the input. -/
def tickets (keep flip : Nat) : Nat → Tickets
  | 0 => ⟨1, 0⟩
  | n + 1 =>
    let t := tickets keep flip n
    ⟨t.kept * keep + t.flipped * flip, t.kept * flip + t.flipped * keep⟩

/-- All ticket sequences have one of the two parities. -/
theorem ticketTotal (keep flip n : Nat) :
    (tickets keep flip n).kept + (tickets keep flip n).flipped = (keep + flip) ^ n := by
  induction n with
  | zero => simp [tickets]
  | succ n ih =>
    rw [Nat.pow_succ, ← ih]
    simp only [tickets, Nat.add_mul, Nat.mul_add]
    omega

/-- Signed excess of preserving tickets over inverting ones. Its sign
retains the distinction between even and odd depths when flips predominate. -/
theorem ticketContrast (keep flip n : Nat) :
    ((tickets keep flip n).kept : Int) - (tickets keep flip n).flipped =
      ((keep : Int) - flip) ^ n := by
  induction n with
  | zero => simp [tickets]
  | succ n ih =>
    rw [Int.pow_succ, ← ih]
    simp only [tickets, Int.natCast_add, Int.natCast_mul, Int.mul_sub, Int.sub_mul]
    omega

/-- The original channel composed with itself in observation order. -/
def iterate (keep flip : Nat) (positive : 0 < keep + flip) :
    Nat → FiniteChannel [false, true] [false, true]
  | 0 => symmetric 1 0 (by decide)
  | n + 1 => FiniteChannel.compose (iterate keep flip positive n) (symmetric keep flip positive)

private theorem positiveTotal (keep flip n : Nat) (positive : 0 < keep + flip) :
    0 < (tickets keep flip n).kept + (tickets keep flip n).flipped := by
  rw [ticketTotal]
  exact Nat.pow_pos positive

private theorem channel_ext (c d : FiniteChannel [false, true] [false, true])
    (cells : c.multiplicity = d.multiplicity) (den : c.denominator = d.denominator) : c = d := by
  cases c
  cases d
  congr

/-- Repeated composition agrees on every transition and the denominator
with a single symmetric channel carrying the effective ticket counts. -/
theorem iterate_eq_symmetric (keep flip : Nat) (positive : 0 < keep + flip) (n : Nat) :
    iterate keep flip positive n =
      symmetric (tickets keep flip n).kept (tickets keep flip n).flipped
        (positiveTotal keep flip n positive) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate, ih]
    apply channel_ext
    · funext x y
      cases x <;> cases y <;>
        simp [FiniteChannel.compose, FiniteChannel.composeMultiplicity, total, symmetric,
          tickets, Nat.add_comm]
    · change ((tickets keep flip n).kept + (tickets keep flip n).flipped) * (keep + flip) = _
      simp only [symmetric, tickets, Nat.mul_add, Nat.add_mul]
      omega

/-- Optimal mistake count on the (4,1), (1,4) observation table. Divide by
`10 * (keep + flip)^n` to obtain the error probability at depth `n`. -/
theorem optimalLoss (keep flip : Nat) (positive : 0 < keep + flip) (n : Nat) :
    observedLoss (channelCost (iterate keep flip positive n) binaryCost) false [true] [false, true] =
      2 * ((keep + flip) ^ n + 3 * min (tickets keep flip n).kept (tickets keep flip n).flipped) := by
  rw [iterate_eq_symmetric, BinaryFourToOne.optimalLoss, ticketTotal]

private theorem min_and_contrast (k f : Nat) :
    2 * min k f + ((k : Int) - f).natAbs = k + f := by
  by_cases h : f ≤ k
  · have := Int.ofNat_natAbs_of_nonneg (a := (k : Int) - f) (by omega)
    omega
  · have := Int.ofNat_natAbs_of_nonpos (a := (k : Int) - f) (by omega)
    omega

/-- Closed form without a minimum or an iteration of ticket counts. The
optimal mistake count plus its advantage over chance is half the output mass.
After normalization the advantage is `(3/10) * |1 - 2p|^n` for flip rate p. -/
theorem advantageOverChance (keep flip : Nat) (positive : 0 < keep + flip) (n : Nat) :
    observedLoss (channelCost (iterate keep flip positive n) binaryCost) false [true] [false, true] +
      3 * (((keep : Int) - flip).natAbs ^ n) = 5 * (keep + flip) ^ n := by
  rw [optimalLoss, ← Int.natAbs_pow, ← ticketContrast, ← ticketTotal]
  have := min_and_contrast (tickets keep flip n).kept (tickets keep flip n).flipped
  omega

-- Three quarter-flip stages yield 28 inversions among 64 ticket sequences.
-- The best rule makes 296 mistakes over 640 joint cases (37/80).
example : (tickets 3 1 3).flipped = 28 ∧
    observedLoss (channelCost (iterate 3 1 (by decide) 3) binaryCost) false [true] [false, true] =
      296 := by decide

-- After five certain inversions the reported label is the opposite input.
-- Reversing it restores exactly the two mistakes of the original table.
example : (tickets 0 1 5).kept = 0 ∧ (tickets 0 1 5).flipped = 1 ∧
    observedLoss (channelCost (iterate 0 1 (by decide) 5) binaryCost) false [true] [false, true] =
      2 := by decide

#print axioms ticketTotal
#print axioms ticketContrast
#print axioms iterate_eq_symmetric
#print axioms optimalLoss
#print axioms advantageOverChance

end FEP.FiniteMAP.RepeatedChannel
