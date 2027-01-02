import FiniteMAP

/-!
# Pooling joint counts before a finite decision

A block contains the fine observations reported under one coarse label.
The block count for each truth is the sum of its counts in those rows.
Linearity identifies each action's loss on this pooled row with its fixed
loss on the whole block. Thus the optimal decision can be computed directly
from the grouped table, with the same tie behavior as blockwise minimization.
-/

namespace FEP.GroupedDecision

open FEP.FiniteMAP

variable {Truth Action : Type}

/-- Pool the joint-count rows in one block, allowing a block of total mass zero. -/
def poolCounts (block : List (Truth → Nat)) (truth : Truth) : Nat :=
  total (fun row => row truth) block

/-- Pooling preserves the entire vector of action losses, including ties. -/
theorem rowLoss_poolCounts (truths : List Truth) (loss : Truth → Action → Nat)
    (block : List (Truth → Nat)) :
    rowLoss truths loss (poolCounts block) = fixedLoss (rowLoss truths loss) block := by
  funext a
  induction block with
  | nil => simp [rowLoss, total_zero, poolCounts, fixedLoss, total]
  | cons row rows ih =>
    change total (fun t => (row t + poolCounts rows t) * loss t a) truths =
      rowLoss truths loss row a + fixedLoss (rowLoss truths loss) rows a
    simp only [Nat.add_mul]
    rw [total_add_scores]
    exact congrArg (rowLoss truths loss row a + ·) ih

/-- Observing the pooled counts means a single action may be chosen per block. -/
def groupedLoss (truths : List Truth) (loss : Truth → Action → Nat) (first : Action)
    (others : List Action) (blocks : List (List (Truth → Nat))) : Nat :=
  observedLoss (rowLoss truths loss) first others (blocks.map poolCounts)

section Comparison

variable (truths : List Truth) (loss : Truth → Action → Nat)
  (first : Action) (others : List Action) (blocks : List (List (Truth → Nat)))

/-- Minimizing on the pooled table computes the sum of blockwise fixed minima. -/
theorem groupedLoss_eq_blockwise :
    groupedLoss truths loss first others blocks = total (erasedLoss (rowLoss truths loss) first others) blocks := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    change rowLoss truths loss (poolCounts b) (minimumAction (rowLoss truths loss (poolCounts b)) first others) +
      groupedLoss truths loss first others bs = erasedLoss (rowLoss truths loss) first others b + _
    rw [rowLoss_poolCounts, ih]
    rfl

/-- Every fixed action has the same loss before and after pooling blocks. -/
theorem fixedLoss_poolBlocks :
    fixedLoss (rowLoss truths loss) (blocks.map poolCounts) =
      fixedLoss (rowLoss truths loss) blocks.flatten := by
  funext a
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    change rowLoss truths loss (poolCounts b) a + fixedLoss (rowLoss truths loss) (bs.map poolCounts) a =
      total (fun r => rowLoss truths loss r a) (b ++ bs.flatten)
    rw [rowLoss_poolCounts, ih, total_append]
    rfl

/-- The total joint mass used to normalize expected losses is invariant
under pooling. This specializes fixed-action loss preservation to unit cost. -/
theorem poolBlocks_preserves_mass :
    total (fun row => total row truths) (blocks.map poolCounts) =
      total (fun row => total row truths) blocks.flatten := by
  have h := congrFun (fixedLoss_poolBlocks truths (fun _ (_ : Unit) => 1) blocks) ()
  simpa [fixedLoss, rowLoss] using h

private theorem erasedLoss_poolBlocks :
    erasedLoss (rowLoss truths loss) first others (blocks.map poolCounts) =
      erasedLoss (rowLoss truths loss) first others blocks.flatten := by
  simp only [erasedLoss, fixedLoss_poolBlocks]

theorem fineLoss_le_groupedLoss :
    observedLoss (rowLoss truths loss) first others blocks.flatten ≤
      groupedLoss truths loss first others blocks := by
  rw [groupedLoss_eq_blockwise]
  exact fineLoss_le_coarsenedLoss _ first others blocks

theorem groupedLoss_le_erasedLoss :
    groupedLoss truths loss first others blocks ≤
      erasedLoss (rowLoss truths loss) first others blocks.flatten := by
  rw [← erasedLoss_poolBlocks truths loss first others blocks]
  exact observedLoss_le_erasedLoss _ first others _

/-- The two reductions are nonnegative by the ordering above, hence their
natural-number differences add without truncating either component. -/
theorem gains_telescope :
    let fine := observedLoss (rowLoss truths loss) first others blocks.flatten
    let grouped := groupedLoss truths loss first others blocks
    let fixed := erasedLoss (rowLoss truths loss) first others blocks.flatten
    (fixed - grouped) + (grouped - fine) = fixed - fine := by
  have h₁ := fineLoss_le_groupedLoss truths loss first others blocks
  have h₂ := groupedLoss_le_erasedLoss truths loss first others blocks
  dsimp only
  apply Nat.add_right_cancel (m := observedLoss (rowLoss truths loss) first others blocks.flatten)
  rw [Nat.add_assoc, Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂,
    Nat.sub_add_cancel (Nat.le_trans h₁ h₂)]

/-- Disclosing the fine observation improves on its block exactly when some
block lacks a common minimizing action across its rows. -/
theorem fineLoss_eq_groupedLoss_iff :
    let cost := rowLoss truths loss
    observedLoss cost first others blocks.flatten = groupedLoss truths loss first others blocks ↔
      ∀ b ∈ blocks, ∃ a ∈ first :: others,
        ∀ r ∈ b, cost r (minimumAction (cost r) first others) = cost r a := by
  dsimp only
  rw [groupedLoss_eq_blockwise]
  exact fineLoss_eq_coarsenedLoss_iff _ first others blocks

/-- A shared minimizing action for the pooled rows makes the block labels
unnecessary, even when their tie-broken optimal actions differ. -/
theorem groupedLoss_eq_erasedLoss_iff :
    let cost := rowLoss truths loss
    groupedLoss truths loss first others blocks = erasedLoss cost first others blocks.flatten ↔
      ∃ a ∈ first :: others, ∀ b ∈ blocks,
        cost (poolCounts b) (minimumAction (cost (poolCounts b)) first others) =
          cost (poolCounts b) a := by
  dsimp only
  rw [← erasedLoss_poolBlocks truths loss first others blocks]
  unfold groupedLoss
  rw [observedLoss_eq_erasedLoss_iff]
  simp

end Comparison

section Example

private def counts (x y : Nat) : Bool → Nat
  | false => x
  | true => y

private def losses (truth : Bool) (action : Fin 3) : Nat :=
  match action.val with
  | 0 => if truth then 6 else 0
  | 1 => if truth then 0 else 4
  | _ => 1

-- Labels [0, 0, 1] group the first two count rows and reveal the third.
example :
    let blocks := [[counts 5 0, counts 0 3], [counts 1 5]]
    let cost := rowLoss [false, true] losses
    total (fun r => total r [false, true]) blocks.flatten = 14 ∧
      erasedLoss cost 0 [1, 2] blocks.flatten = 14 ∧
      groupedLoss [false, true] losses 0 [1, 2] blocks = 12 ∧
      observedLoss cost 0 [1, 2] blocks.flatten = 4 := by decide

end Example

#print axioms rowLoss_poolCounts
#print axioms groupedLoss_eq_blockwise
#print axioms fixedLoss_poolBlocks
#print axioms poolBlocks_preserves_mass
#print axioms fineLoss_le_groupedLoss
#print axioms groupedLoss_le_erasedLoss
#print axioms gains_telescope
#print axioms fineLoss_eq_groupedLoss_iff
#print axioms groupedLoss_eq_erasedLoss_iff

end FEP.GroupedDecision
