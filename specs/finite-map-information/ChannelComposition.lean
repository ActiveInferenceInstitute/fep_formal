import RandomizedDecision

/-!
# Successive rational observation channels

A ticket for the composite channel consists of a ticket from the input to an
intermediate output and a ticket from that output to the final observation.
The sum over intermediate outputs counts all such pairs. Keeping the product
denominator puts both stages' optimal losses in the same integer units.
-/

namespace FEP.FiniteMAP.FiniteChannel

variable {X Y Z Action : Type} {xs : List X} {ys : List Y} {zs : List Z}

private theorem sum_swap {I J : Type} (f : I → J → Nat) (is : List I) (js : List J) :
    total (fun i => total (f i) js) is = total (fun j => total (fun i => f i j) is) js := by
  induction is with
  | nil => simp [total, total_zero]
  | cons i is ih => simp [total, total_add_scores, ih]

private theorem sum_congr {I : Type} (is : List I) {f g : I → Nat}
    (h : ∀ i ∈ is, f i = g i) : total f is = total g is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [total, h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

/-- Count tickets that pass through each intermediate output on the way to `z`. -/
def composeMultiplicity (first : FiniteChannel xs ys) (second : FiniteChannel ys zs)
    (x : X) (z : Z) : Nat :=
  total (fun y => first.multiplicity x y * second.multiplicity y z) ys

/-- Each listed input has the product number of tickets across all final outputs. -/
theorem compose_row_sum (first : FiniteChannel xs ys) (second : FiniteChannel ys zs)
    {x : X} (hx : x ∈ xs) :
    total (composeMultiplicity first second x) zs = first.denominator * second.denominator := by
  unfold composeMultiplicity
  rw [sum_swap (fun z y => first.multiplicity x y * second.multiplicity y z) zs ys]
  calc
    _ = total (fun y => first.multiplicity x y * second.denominator) ys := by
      apply sum_congr
      intro y hy
      simp only [Nat.mul_comm (first.multiplicity x y), total_mul_right, second.row_sum y hy]
    _ = _ := by rw [total_mul_right, first.row_sum x hx]

/-- Compose in observation order: apply `first`, then `second`. -/
def compose (first : FiniteChannel xs ys) (second : FiniteChannel ys zs) :
    FiniteChannel xs zs where
  multiplicity := composeMultiplicity first second
  denominator := first.denominator * second.denominator
  denominator_pos := Nat.mul_pos first.denominator_pos second.denominator_pos
  row_sum _ hx := compose_row_sum first second hx

/-- Each final output/action pair has precisely the same unnormalized loss
under successive pushforwards and under the single composed channel. -/
theorem channelCost_compose (first : FiniteChannel xs ys) (second : FiniteChannel ys zs)
    (cost : X → Action → Nat) :
    channelCost (compose first second) cost = channelCost second (channelCost first cost) := by
  funext z a
  change total (fun x => total (fun y => first.multiplicity x y * second.multiplicity y z) ys *
    cost x a) xs = total (fun y => second.multiplicity y z *
      total (fun x => first.multiplicity x y * cost x a) xs) ys
  simp only [← total_mul_right]
  rw [sum_swap]
  apply sum_congr
  intro y _
  rw [Nat.mul_comm, ← total_mul_right]
  apply sum_congr
  intro x _
  ac_rfl

/-- The two data-processing inequalities in the product denominator's units.
Dividing by that denominator times the original positive total mass gives
the inequalities between expected losses. -/
theorem sequential_loss_bounds (first : FiniteChannel xs ys) (second : FiniteChannel ys zs)
    (cost : X → Action → Nat) (a : Action) (others : List Action) :
    let initial := observedLoss cost a others xs
    let middle := observedLoss (channelCost first cost) a others ys
    let final := observedLoss (channelCost (compose first second) cost) a others zs
    (first.denominator * second.denominator) * initial ≤ second.denominator * middle ∧
      second.denominator * middle ≤ final := by
  dsimp only
  constructor
  · rw [Nat.mul_comm first.denominator second.denominator, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (fineLoss_le_channelLoss first cost a others)
  · rw [channelCost_compose]
    exact fineLoss_le_channelLoss second _ a others

/-- Two independent 1/4 flips yield six crossovers in sixteen tickets,
or 3/8, and ten retained labels. On the four-to-one table the risk becomes
68/160 after the second channel, compared with 14/40 after the first. -/
theorem quarter_flip_twice :
    let quarter := BinaryFourToOne.symmetric 3 1 (by decide)
    let twice := compose quarter quarter
    twice.denominator = 16 ∧
      (∀ x : Bool, twice.multiplicity x (!x) * 8 = 3 * twice.denominator ∧
        twice.multiplicity x x = 10) ∧
      observedLoss (channelCost quarter BinaryFourToOne.binaryCost) false [true] [false, true] = 14 ∧
      observedLoss (channelCost twice BinaryFourToOne.binaryCost) false [true] [false, true] = 68 := by
  decide

#print axioms compose_row_sum
#print axioms channelCost_compose
#print axioms sequential_loss_bounds
#print axioms quarter_flip_twice

end FEP.FiniteMAP.FiniteChannel
