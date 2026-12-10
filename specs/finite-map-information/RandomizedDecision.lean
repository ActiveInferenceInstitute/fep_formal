import FiniteMAP

/-!
# Finite decisions after a randomized observation

A channel assigns integer multiplicities to the possible outputs of each input.
Dividing every entry by the same positive denominator gives a rational
observation channel. The channel sees the input; its multiplicities are
independent of the hidden truth and the chosen action.

We factor its effect on optimal loss through deterministic grouping: make one
copy of each fine row per channel ticket, then reveal only its output. The
copies are used in the proof. Computing the output costs needs only weighted
sums of the original rows.
-/

namespace FEP.FiniteMAP

variable {Input Output Action : Type}

/-- A channel on listed input and output slots. For distinct output labels use a
duplicate-free output list. An unlisted input imposes no normalization obligation. -/
structure FiniteChannel (inputs : List Input) (outputs : List Output) where
  multiplicity : Input → Output → Nat
  denominator : Nat
  denominator_pos : 0 < denominator
  row_sum : ∀ x ∈ inputs, total (multiplicity x) outputs = denominator

variable {inputs : List Input} {outputs : List Output}

/-- Joint loss at an output, in units of one over the channel denominator.
Supply `rowLoss truths loss (counts x)` as the input cost to model a decision
problem over hidden truths. -/
def channelCost (channel : FiniteChannel inputs outputs) (cost : Input → Action → Nat)
    (y : Output) (a : Action) : Nat :=
  total (fun x => channel.multiplicity x y * cost x a) inputs

private def copies (xs : List Input) (weight : Input → Nat) : List Input :=
  xs.flatMap fun x => List.replicate (weight x) x

private theorem mem_copies {xs : List Input} {weight : Input → Nat} {x : Input} :
    x ∈ copies xs weight ↔ x ∈ xs ∧ 0 < weight x := by
  simp only [copies, List.mem_flatMap, List.mem_replicate]
  constructor
  · rintro ⟨_, hx, hpos, rfl⟩
    exact ⟨hx, Nat.pos_of_ne_zero hpos⟩
  · rintro ⟨hx, hpos⟩
    exact ⟨x, hx, Nat.ne_of_gt hpos, rfl⟩

private theorem total_copies (f weight : Input → Nat) (xs : List Input) :
    total f (copies xs weight) = total (fun x => weight x * f x) xs := by
  have rep (n : Nat) (x : Input) : total f (List.replicate n x) = n * f x := by
    induction n with
    | zero => simp [total]
    | succ n ih => simp [List.replicate_succ, total, ih, Nat.succ_mul, Nat.add_comm]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [copies, total_append, rep, ← ih, total]

private def block (channel : FiniteChannel inputs outputs) (y : Output) : List Input :=
  copies inputs fun x => channel.multiplicity x y

private theorem cost_eq_fixed (channel : FiniteChannel inputs outputs)
    (cost : Input → Action → Nat) (y : Output) :
    channelCost channel cost y = fixedLoss cost (block channel y) := by
  funext a
  exact (total_copies (fun x => cost x a) _ _).symm

/-- Summing the channel-weighted input losses gives the same risk as first
forming the output joint counts and then evaluating the original loss table. -/
theorem channelCost_rowLoss {Truth : Type} (channel : FiniteChannel inputs outputs)
    (truths : List Truth) (loss : Truth → Action → Nat) (counts : Input → Truth → Nat)
    (y : Output) (a : Action) :
    channelCost channel (fun x => rowLoss truths loss (counts x)) y a =
      rowLoss truths loss (fun t => total (fun x => channel.multiplicity x y * counts x t) inputs) a := by
  unfold channelCost rowLoss
  induction truths with
  | nil => simp [total, total_zero]
  | cons t ts ih =>
    simp only [total, Nat.mul_add, ← Nat.mul_assoc]
    rw [total_add_scores, total_mul_right, ih]

private theorem scale_sum (f : Input → Nat) (k : Input → Output → Nat)
    (xs : List Input) (ys : List Output) (d : Nat)
    (h : ∀ x ∈ xs, total (k x) ys = d) :
    total (fun y => total (fun x => k x y * f x) xs) ys = d * total f xs := by
  induction xs with
  | nil => simp [total, total_zero]
  | cons x xs ih =>
    simp only [total]
    rw [total_add_scores, total_mul_right, h x List.mem_cons_self,
        ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), Nat.mul_add]

private theorem fine_total (channel : FiniteChannel inputs outputs) (cost : Input → Action → Nat)
    (first : Action) (others : List Action) :
    observedLoss cost first others (outputs.map (block channel)).flatten =
      channel.denominator * observedLoss cost first others inputs := by
  let f := fun x => cost x (minimumAction (cost x) first others)
  have sum (ys : List Output) : total f (ys.map (block channel)).flatten =
      total (fun y => total (fun x => channel.multiplicity x y * f x) inputs) ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [total, total_append, ih, block, total_copies]
  exact (sum outputs).trans (scale_sum f channel.multiplicity inputs outputs _ channel.row_sum)

private theorem output_total (channel : FiniteChannel inputs outputs) (cost : Input → Action → Nat)
    (first : Action) (others : List Action) (ys : List Output) :
    total (erasedLoss cost first others) (ys.map (block channel)) =
      observedLoss (channelCost channel cost) first others ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change erasedLoss cost first others (block channel y) + _ = channelCost channel cost y _ + _
    rw [cost_eq_fixed, ih]
    rfl

/-- A class-independent rational channel can only increase optimal expected
loss. The denominator scales the fine risk into the output risk's count units. -/
theorem fineLoss_le_channelLoss (channel : FiniteChannel inputs outputs)
    (cost : Input → Action → Nat) (first : Action) (others : List Action) :
    channel.denominator * observedLoss cost first others inputs ≤
      observedLoss (channelCost channel cost) first others outputs := by
  rw [← fine_total channel, ← output_total channel]
  exact fineLoss_le_coarsenedLoss _ _ _ _

/-- Equality holds precisely when each output admits a single action that
minimizes all input risks in its positive channel support. Ties permit several
such actions, and an impossible output imposes no input minimization condition. -/
theorem fineLoss_eq_channelLoss_iff (channel : FiniteChannel inputs outputs)
    (cost : Input → Action → Nat) (first : Action) (others : List Action) :
    channel.denominator * observedLoss cost first others inputs =
        observedLoss (channelCost channel cost) first others outputs ↔
      ∀ y ∈ outputs, ∃ a ∈ first :: others,
        ∀ x ∈ inputs, 0 < channel.multiplicity x y →
          cost x (minimumAction (cost x) first others) = cost x a := by
  rw [← fine_total channel, ← output_total channel, fineLoss_eq_coarsenedLoss_iff]
  constructor
  · intro h y hy
    obtain ⟨a, ha, common⟩ := h (block channel y) (List.mem_map_of_mem hy)
    exact ⟨a, ha, fun _ hx hp => common _ (mem_copies.mpr ⟨hx, hp⟩)⟩
  · intro h b hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨a, ha, common⟩ := h y hy
    exact ⟨a, ha, fun _ hx => common _ (mem_copies.mp hx).1 (mem_copies.mp hx).2⟩

namespace BinaryFourToOne

/-- Joint counts for the two inputs and truths. -/
def binaryCount (input truth : Bool) : Nat := if input == truth then 4 else 1

/-- Zero–one unnormalized row losses for the count rows (4,1) and (1,4).
Each row has mass five. Observing the input gives two mistakes in ten. -/
def binaryCost (input action : Bool) : Nat :=
  if input == action then 1 else 4

theorem binaryCost_eq_rowLoss (x a : Bool) :
    binaryCost x a = rowLoss [false, true] zeroOneLoss (binaryCount x) a := by
  cases x <;> cases a <;> decide

/-- A binary symmetric channel preserves the input on `keep` tickets and
flips it on `flip` tickets. Both input rows have the same denominator. -/
def symmetric (keep flip : Nat) (positive : 0 < keep + flip) :
    FiniteChannel [false, true] [false, true] where
  multiplicity x y := if x == y then keep else flip
  denominator := keep + flip
  denominator_pos := positive
  row_sum x _ := by cases x <;> simp [total, Nat.add_comm]

/-- Total mass of the output joint table, in the same units as `optimalLoss`. -/
theorem outputMass (keep flip : Nat) (positive : 0 < keep + flip) :
    let channel := symmetric keep flip positive
    let count := fun y truth =>
      total (fun x => channel.multiplicity x y * binaryCount x truth) [false, true]
    total (fun y => total (count y) [false, true]) [false, true] = 10 * (keep + flip) := by
  simp [total, symmetric, binaryCount]
  omega

private theorem bestOfTwo (cost : Bool → Nat) :
    cost (minimumAction cost false [true]) = min (cost false) (cost true) := by
  have lo := minimumAction_le cost false [true] (a := false) (by decide)
  have hi := minimumAction_le cost false [true] (a := true) (by decide)
  cases h : minimumAction cost false [true] <;> simp_all

/-- Exact optimal loss for arbitrary keep and flip counts. The normalized
error divides this result by `10 * (keep + flip)`. Once flips become more
likely than faithful transmissions, the optimal action inverts the output. -/
theorem optimalLoss (keep flip : Nat) (positive : 0 < keep + flip) :
    observedLoss (channelCost (symmetric keep flip positive) binaryCost)
        false [true] [false, true] = 2 * ((keep + flip) + 3 * min keep flip) := by
  let cost := channelCost (symmetric keep flip positive) binaryCost
  change cost false (minimumAction (cost false) false [true]) +
      (cost true (minimumAction (cost true) false [true]) + 0) = _
  rw [bestOfTwo (cost false), bestOfTwo (cost true)]
  simp [cost, channelCost, symmetric, binaryCost, total]
  omega

/-- Exchanging the keep and flip counts relabels the two outputs. -/
theorem optimalLoss_swap (keep flip : Nat) (positive : 0 < keep + flip) :
    observedLoss (channelCost (symmetric keep flip positive) binaryCost) false [true] [false, true] =
      observedLoss (channelCost (symmetric flip keep (Nat.add_comm keep flip ▸ positive)) binaryCost)
        false [true] [false, true] := by
  simp only [optimalLoss, Nat.add_comm flip keep, Nat.min_comm flip keep]

-- Deterministic identity and inversion retain two mistakes per ten cases.
-- At equal keep and flip counts the best action makes five mistakes per ten.
theorem optimalLoss_endpoints (n : Nat) (h : 0 < n) :
    observedLoss (channelCost (symmetric n 0 (by omega)) binaryCost) false [true] [false, true] = 2 * n ∧
    observedLoss (channelCost (symmetric 0 n (by omega)) binaryCost) false [true] [false, true] = 2 * n ∧
    observedLoss (channelCost (symmetric n n (by omega)) binaryCost) false [true] [false, true] = 10 * n := by
  simp [optimalLoss]
  omega

-- With exact transmission both fine and output risk are 8/40.
-- One crossover ticket in four raises the best output risk to 14/40.
-- The output still helps: without either label the best risk is 20/40.
example :
    4 * observedLoss binaryCost false [true] [false, true] = 8 ∧
    observedLoss (channelCost (symmetric 4 0 (by decide)) binaryCost)
      false [true] [false, true] = 8 ∧
    observedLoss (channelCost (symmetric 3 1 (by decide)) binaryCost)
      false [true] [false, true] = 14 ∧
    4 * erasedLoss binaryCost false [true] [false, true] = 20 := by decide

-- A fair output coin erases all information. Equal cost in the false input
-- and a strict preference for true in the other input leave a common minimizer.
-- This noisy channel therefore preserves optimal loss for this decision problem.
private def commonCost (input action : Bool) : Nat :=
  if input then (if action then 1 else 3) else 2

example :
    minimumAction (commonCost false) false [true] = false ∧
    minimumAction (commonCost true) false [true] = true ∧
    2 * observedLoss commonCost false [true] [false, true] = 6 ∧
    observedLoss (channelCost (symmetric 1 1 (by decide)) commonCost)
      false [true] [false, true] = 6 := by decide

end BinaryFourToOne

#print axioms BinaryFourToOne.optimalLoss
#print axioms channelCost_rowLoss
#print axioms fineLoss_le_channelLoss
#print axioms fineLoss_eq_channelLoss_iff

end FEP.FiniteMAP
