import ChannelComparison

/-!
# Postprocessing order for oriented binary symmetric channels

A channel with `a` keep tickets and `b` flip tickets has crossover
`b / (a + b)`. Orient both output labels so that keeping is at least as
likely as flipping. Then one channel can simulate another exactly when its
crossover is no larger. Necessity uses the existing four-to-one guessing
problem against an arbitrary postprocessor. Sufficiency constructs a
symmetric rational witness, with a separate argument for a fair source.
Reversible output relabeling then gives the criterion for all ticket pairs.
-/

namespace FEP.FiniteMAP.BinaryChannelOrder

open BinaryFourToOne FiniteChannel

/-- Denominator of the symmetric postprocessor, expressed without division. -/
theorem witness_denominator {a b c d : Nat} (ab : b ≤ a) (cd : d ≤ c)
    (order : b * c ≤ a * d) :
    (a * c - b * d) + (a * d - b * c) = (a - b) * (c + d) := by
  have keep := Nat.sub_add_cancel (Nat.mul_le_mul ab cd)
  have flip := Nat.sub_add_cancel order
  have sum : (a - b) * (c + d) + b * (c + d) = a * (c + d) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ab]
  simp only [Nat.mul_add] at sum ⊢
  omega

/-- For a strictly informative source, the stated keep and flip tickets
give a positive postprocessor whose conditional probabilities are the target's. -/
theorem symmetric_witness {a b c d : Nat} (ab : b < a) (cd : d ≤ c)
    (sourcePos : 0 < a + b) (targetPos : 0 < c + d) (order : b * c ≤ a * d) :
    let k := a * c - b * d
    let f := a * d - b * c
    ∃ pos : 0 < k + f, ProbabilityEquivalent
      (compose (symmetric a b sourcePos) (symmetric k f pos)) (symmetric c d targetPos) := by
  let k := a * c - b * d
  let f := a * d - b * c
  have hk : k + b * d = a * c := Nat.sub_add_cancel (Nat.mul_le_mul (Nat.le_of_lt ab) cd)
  have hf : f + b * c = a * d := Nat.sub_add_cancel order
  have pos : 0 < k + f := by
    dsimp [k, f]
    rw [witness_denominator (Nat.le_of_lt ab) cd order]
    exact Nat.mul_pos (by omega) targetPos
  refine ⟨pos, ?_⟩
  have balance : a * d * k + b * d * f = a * c * f + b * c * k := by
    rw [← hf, ← hk, Nat.add_mul, Nat.add_mul]
    ac_rfl
  intro x _ y _
  change composeMultiplicity (symmetric a b sourcePos) (symmetric k f pos) x y * (c + d) =
    (if x == y then c else d) * ((a + b) * (k + f))
  cases x <;> cases y <;> simp [composeMultiplicity, symmetric, total] <;>
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at balance ⊢ <;>
    omega

/-- Exact crossover comparison for oriented channels, including the fair limit.
The witness quantified on the left can be any binary stochastic matrix. -/
theorem postprocessing_iff {a b c d : Nat} (ab : b ≤ a) (cd : d ≤ c)
    (sourcePos : 0 < a + b) (targetPos : 0 < c + d) :
    IsPostprocessing (symmetric a b sourcePos) (symmetric c d targetPos) ↔ b * c ≤ a * d := by
  constructor
  · intro h
    have risk := postprocessing_loss_le h binaryCost false [true]
    rw [optimalLoss, optimalLoss, Nat.min_eq_right ab, Nat.min_eq_right cd] at risk
    change 2 * ((a + b) + 3 * b) * (c + d) ≤ 2 * ((c + d) + 3 * d) * (a + b) at risk
    rw [Nat.mul_assoc 2, Nat.mul_assoc 2] at risk
    have unscaled := Nat.le_of_mul_le_mul_left risk (by decide)
    rw [Nat.add_mul (a + b), Nat.add_mul (c + d), Nat.mul_comm (c + d) (a + b),
      Nat.mul_assoc 3, Nat.mul_assoc 3] at unscaled
    have cross := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left unscaled) (by decide)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm d a, Nat.mul_comm d b] at cross
    omega
  · intro h
    by_cases fair : b = a
    · subst b
      have positive : 0 < a := by omega
      obtain rfl : c = d := Nat.le_antisymm (Nat.le_of_mul_le_mul_left h positive) cd
      refine ⟨symmetric 1 0 (by decide), ?_⟩
      intro x _ y _
      cases x <;> cases y <;>
        simp [compose, composeMultiplicity, symmetric, total, Nat.mul_add, Nat.mul_comm]
    · obtain ⟨pos, law⟩ := symmetric_witness (Nat.lt_of_le_of_ne ab fair) cd sourcePos targetPos h
      exact ⟨_, law⟩

/-- A fair source simulates exactly the fair targets among oriented binary
symmetric channels. The two ticket denominators may differ. -/
theorem fair_source_iff {n c d : Nat} (sourcePos : 0 < n + n)
    (targetPos : 0 < c + d) (cd : d ≤ c) :
    IsPostprocessing (symmetric n n sourcePos) (symmetric c d targetPos) ↔ c = d := by
  rw [postprocessing_iff (Nat.le_refl n) cd]
  constructor
  · intro h
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left h (by omega)) cd
  · rintro rfl
    exact Nat.le_refl _

/-- Exchanging the keep and flip counts is deterministic inversion of the output label. -/
theorem swap_witness (a b : Nat) (pos : 0 < a + b) :
    IsPostprocessing (symmetric a b pos) (symmetric b a (by omega)) := by
  refine ⟨symmetric 0 1 (by decide), ?_⟩
  intro x _ y _
  cases x <;> cases y <;> simp [compose, composeMultiplicity, symmetric, total, Nat.add_comm]

private theorem orient (a b : Nat) (pos : 0 < a + b) :
    ∃ hp : 0 < max a b + min a b,
      IsPostprocessing (symmetric a b pos) (symmetric (max a b) (min a b) hp) ∧
      IsPostprocessing (symmetric (max a b) (min a b) hp) (symmetric a b pos) := by
  by_cases h : b ≤ a
  · rw [Nat.max_eq_left h, Nat.min_eq_right h]
    have same := (postprocessing_iff h h pos pos).2 (by rw [Nat.mul_comm]; exact Nat.le_refl _)
    exact ⟨pos, same, same⟩
  · have hab : a ≤ b := by omega
    rw [Nat.max_eq_right hab, Nat.min_eq_left hab]
    exact ⟨by omega, swap_witness _ _ pos, swap_witness _ _ (by omega)⟩

private theorem oriented_sum (a b : Nat) : a + b = max a b + min a b := by
  by_cases h : b ≤ a
  · rw [Nat.max_eq_left h, Nat.min_eq_right h]
  · have hab : a ≤ b := by omega
    rw [Nat.max_eq_right hab, Nat.min_eq_left hab, Nat.add_comm]

/-- With arbitrary labels, compare the crossover probabilities after optimal
output relabeling. This includes perfectly inverted and fully noisy channels. -/
theorem postprocessing_iff_min_crossover {a b c d : Nat}
    (sourcePos : 0 < a + b) (targetPos : 0 < c + d) :
    IsPostprocessing (symmetric a b sourcePos) (symmetric c d targetPos) ↔
      min a b * (c + d) ≤ min c d * (a + b) := by
  obtain ⟨ps, orientSource, restoreSource⟩ := orient a b sourcePos
  obtain ⟨pt, orientTarget, restoreTarget⟩ := orient c d targetPos
  calc
    _ ↔ IsPostprocessing (symmetric (max a b) (min a b) ps)
          (symmetric (max c d) (min c d) pt) :=
      ⟨fun h => postprocessing_trans (postprocessing_trans restoreSource h) orientTarget,
       fun h => postprocessing_trans (postprocessing_trans orientSource h) restoreTarget⟩
    _ ↔ min a b * max c d ≤ max a b * min c d :=
      postprocessing_iff
        (Nat.le_trans (Nat.min_le_left a b) (Nat.le_max_left a b))
        (Nat.le_trans (Nat.min_le_left c d) (Nat.le_max_left c d)) ps pt
    _ ↔ _ := by
      rw [oriented_sum a b, oriented_sum c d, Nat.mul_add, Nat.mul_add,
        Nat.mul_comm (min c d) (max a b), Nat.mul_comm (min c d) (min a b)]
      exact ⟨fun h => Nat.add_le_add_right h _, Nat.le_of_add_le_add_right⟩

theorem quarter_to_three_eighths :
    IsPostprocessing (symmetric 3 1 (by decide)) (symmetric 5 3 (by decide)) :=
  (postprocessing_iff (by decide) (by decide) _ _).2 (by decide)

theorem three_eighths_not_to_quarter :
    ¬ IsPostprocessing (symmetric 5 3 (by decide)) (symmetric 3 1 (by decide)) := by
  rw [postprocessing_iff (by decide) (by decide)]
  decide

#print axioms witness_denominator
#print axioms symmetric_witness
#print axioms postprocessing_iff
#print axioms fair_source_iff
#print axioms swap_witness
#print axioms postprocessing_iff_min_crossover
#print axioms quarter_to_three_eighths
#print axioms three_eighths_not_to_quarter

end FEP.FiniteMAP.BinaryChannelOrder
