import ChannelRegret
import Init.Data.Rat.Lemmas

/-!
# From joint counts to rational expected decision loss

Observation and truth slots are indexed by finite types. Each pair contributes
a rational probability obtained by dividing its integer count by the same
strictly positive table mass. The expectation sums those actual atom weights
times losses under an observation-dependent policy. Zero-count atoms and
whole zero-count rows are allowed.
-/

namespace FEP.EmpiricalRisk

open FEP.FiniteMAP

variable {n m k : Nat} {Action : Type}

/-- Every slot of a rectangular joint table contributes once to its total mass. -/
def mass (counts : Fin n → Fin m → Nat) : Nat :=
  total (fun x => total (counts x) (List.finRange m)) (List.finRange n)

structure Joint (n m : Nat) where
  counts : Fin n → Fin m → Nat
  positive : 0 < mass counts

def atomWeight (joint : Joint n m) (x : Fin n) (truth : Fin m) : Rat :=
  (joint.counts x truth : Rat) / (mass joint.counts : Rat)

/-- Evaluate a rational score at every listed slot. -/
def ratTotal {I : Type} (f : I → Rat) (xs : List I) : Rat := (xs.map f).sum

private theorem total_quotient {I : Type} (f : I → Nat) (xs : List I) (d : Nat) :
    ratTotal (fun x => (f x : Rat) / (d : Rat)) xs = (total f xs : Rat) / (d : Rat) := by
  induction xs with
  | nil => simp [ratTotal, total, Rat.div_def]
  | cons x xs ih =>
    change (f x : Rat) / d + ratTotal (fun i => (f i : Rat) / d) xs = ((f x + total f xs : Nat) : Rat) / d
    rw [ih, Rat.natCast_add, Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

private theorem invMass_pos (joint : Joint n m) : 0 < (mass joint.counts : Rat)⁻¹ :=
  Rat.inv_pos.mpr (Rat.natCast_pos.mpr joint.positive)

theorem atomWeight_nonneg (joint : Joint n m) (x : Fin n) (truth : Fin m) :
    0 ≤ atomWeight joint x truth :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (invMass_pos joint))

theorem atomWeights_sum_one (joint : Joint n m) :
    ratTotal (fun x => ratTotal (atomWeight joint x) (List.finRange m)) (List.finRange n) = 1 := by
  change ratTotal (fun x => ratTotal (fun t => (joint.counts x t : Rat) / mass joint.counts)
    (List.finRange m)) (List.finRange n) = 1
  simp only [total_quotient]
  change (mass joint.counts : Rat) / (mass joint.counts : Rat) = 1
  exact Rat.mul_inv_cancel _ (fun h => (Nat.ne_of_gt joint.positive) (Rat.natCast_eq_zero_iff.mp h))

/-- Expected loss as a sum over all joint observation/truth atoms. -/
def expectedRisk (joint : Joint n m) (loss : Fin m → Action → Nat) (policy : Fin n → Action) : Rat :=
  ratTotal (fun x => ratTotal (fun t => atomWeight joint x t * (loss t (policy x) : Rat))
    (List.finRange m)) (List.finRange n)

/-- Unnormalized action loss at each observation, using the count-based decision owner. -/
def costs (joint : Joint n m) (loss : Fin m → Action → Nat) (x : Fin n) (a : Action) : Nat :=
  rowLoss (List.finRange m) loss (joint.counts x) a

theorem expectedRisk_eq_countRisk (joint : Joint n m) (loss : Fin m → Action → Nat)
    (policy : Fin n → Action) :
    expectedRisk joint loss policy =
      (total (fun x => costs joint loss x (policy x)) (List.finRange n) : Rat) / mass joint.counts := by
  have term (x : Fin n) (t : Fin m) :
      atomWeight joint x t * (loss t (policy x) : Rat) =
        ((joint.counts x t * loss t (policy x) : Nat) : Rat) / mass joint.counts := by
    simp only [atomWeight, Rat.natCast_mul, Rat.div_def, Rat.mul_assoc]
    rw [Rat.mul_comm (mass joint.counts : Rat)⁻¹]
  unfold expectedRisk
  simp only [term, total_quotient]
  rfl

theorem fixed_expectedRisk (joint : Joint n m) (loss : Fin m → Action → Nat) (a : Action) :
    expectedRisk joint loss (fun _ => a) =
      (fixedLoss (costs joint loss) (List.finRange n) a : Rat) / mass joint.counts :=
  expectedRisk_eq_countRisk joint loss _

theorem optimal_expectedRisk (joint : Joint n m) (loss : Fin m → Action → Nat)
    (first : Action) (others : List Action) :
    expectedRisk joint loss (fun x => minimumAction (costs joint loss x) first others) =
      (observedLoss (costs joint loss) first others (List.finRange n) : Rat) / mass joint.counts :=
  expectedRisk_eq_countRisk joint loss _

theorem optimal_expectedRisk_le_policy (joint : Joint n m) (loss : Fin m → Action → Nat)
    (first : Action) (others : List Action) (policy : Fin n → Action)
    (admissible : ∀ x, policy x ∈ first :: others) :
    expectedRisk joint loss (fun x => minimumAction (costs joint loss x) first others) ≤
      expectedRisk joint loss policy := by
  rw [optimal_expectedRisk, expectedRisk_eq_countRisk, Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (observedLoss_le_policy _ first others _ policy (fun x _ => admissible x)))
    (Rat.le_of_lt (invMass_pos joint))

/-- A common positive ticket multiplier cancels when converting a loss total
and its corresponding mass to expected loss. -/
theorem ticket_scale_cancel (risk count d : Nat) (hd : 0 < d) :
    ((d * risk : Nat) : Rat) / ((d * count : Nat) : Rat) = (risk : Rat) / (count : Rat) := by
  simp only [Rat.natCast_mul, Rat.div_def]
  rw [Rat.mul_comm (d : Rat) (risk : Rat), Rat.mul_comm (d : Rat) (count : Rat),
    Rat.inv_mul_rev, ← Rat.mul_assoc, Rat.mul_assoc (risk : Rat),
    Rat.mul_inv_cancel _ (fun h => (Nat.ne_of_gt hd) (Rat.natCast_eq_zero_iff.mp h)), Rat.mul_one]

section Channel

variable (joint : Joint n m) (channel : FiniteChannel (List.finRange n) (List.finRange k))

/-- Pushing the joint counts through the channel multiplies the mass by the
number of available tickets at each input. Unit loss counts every ticket. -/
theorem mass_throughChannel :
    mass (channelCost channel joint.counts) = channel.denominator * mass joint.counts := by
  let inputMass (x : Fin n) (_ : Unit) := total (joint.counts x) (List.finRange m)
  have perOutput (y : Fin k) :
      channelCost channel inputMass y () = total (channelCost channel joint.counts y) (List.finRange m) := by
    change total (fun x => channel.multiplicity x y * total (joint.counts x) _) _ =
      total (fun t => total (fun x => channel.multiplicity x y * joint.counts x t) _) _
    simpa only [channelCost, rowLoss, Nat.mul_one] using
      (channelCost_rowLoss channel (List.finRange m) (fun _ (_ : Unit) => 1) joint.counts y ())
  change total (fun y => total (channelCost channel joint.counts y) (List.finRange m)) _ = _
  simp only [← perOutput]
  exact channel.fixedLoss_channelCost inputMass ()

/-- The output empirical joint law, normalized by its own positive mass. -/
def throughChannel : Joint k m where
  counts := channelCost channel joint.counts
  positive := (mass_throughChannel joint channel) ▸ Nat.mul_pos channel.denominator_pos joint.positive

private theorem output_costs (loss : Fin m → Action → Nat) :
    costs (throughChannel joint channel) loss = channelCost channel (costs joint loss) := by
  funext y a
  exact (channelCost_rowLoss channel (List.finRange m) loss joint.counts y a).symm

/-- Ignoring the channel output preserves the expected loss of each fixed action. -/
theorem fixedRisk_throughChannel (loss : Fin m → Action → Nat) (a : Action) :
    expectedRisk (throughChannel joint channel) loss (fun _ => a) =
      expectedRisk joint loss (fun _ => a) := by
  rw [fixed_expectedRisk, fixed_expectedRisk, output_costs, channel.fixedLoss_channelCost]
  change _ / (mass (channelCost channel joint.counts) : Rat) = _
  rw [mass_throughChannel, ticket_scale_cancel _ _ _ channel.denominator_pos]

/-- Data processing directly compares normalized empirical expectations. The
common positive output mass cancels the ticket scaling in the input bound. -/
theorem optimalRisk_le_channelRisk (loss : Fin m → Action → Nat) (first : Action) (others : List Action) :
    expectedRisk joint loss (fun x => minimumAction (costs joint loss x) first others) ≤
      expectedRisk (throughChannel joint channel) loss
        (fun y => minimumAction (costs (throughChannel joint channel) loss y) first others) := by
  rw [optimal_expectedRisk, optimal_expectedRisk, output_costs]
  let fine := observedLoss (costs joint loss) first others (List.finRange n)
  let out := observedLoss (channelCost channel (costs joint loss)) first others (List.finRange k)
  change (fine : Rat) / mass joint.counts ≤ (out : Rat) / mass (channelCost channel joint.counts)
  rw [mass_throughChannel, ← ticket_scale_cancel fine _ _ channel.denominator_pos]
  exact Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (fineLoss_le_channelLoss channel (costs joint loss) first others))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos channel.denominator_pos joint.positive))))

end Channel

section Example

-- Four-to-one observations plus an impossible third observation. The
-- rowwise rule makes two mistakes out of ten. Always predicting truth zero
-- makes five; the null row contributes neither probability nor loss.
private def exampleJoint : Joint 3 2 where
  counts x t := if x.val = 2 then 0 else if x.val = t.val then 4 else 1
  positive := by decide

example :
    atomWeight exampleJoint 2 0 = 0 ∧
      expectedRisk exampleJoint zeroOneLoss (fun _ => 0) = (1 / 2 : Rat) ∧
      expectedRisk exampleJoint zeroOneLoss
        (fun x => minimumAction (costs exampleJoint zeroOneLoss x) 0 [1]) = (1 / 5 : Rat) := by
  refine ⟨?_, ?_, ?_⟩
  · change (0 : Rat) * (mass exampleJoint.counts : Rat)⁻¹ = 0
    exact Rat.zero_mul _
  · rw [fixed_expectedRisk]
    exact ticket_scale_cancel 1 2 5 (by decide)
  · rw [optimal_expectedRisk]
    exact ticket_scale_cancel 1 5 2 (by decide)

end Example

#print axioms atomWeight_nonneg
#print axioms atomWeights_sum_one
#print axioms expectedRisk_eq_countRisk
#print axioms fixed_expectedRisk
#print axioms optimal_expectedRisk
#print axioms optimal_expectedRisk_le_policy
#print axioms ticket_scale_cancel
#print axioms mass_throughChannel
#print axioms fixedRisk_throughChannel
#print axioms optimalRisk_le_channelRisk

end FEP.EmpiricalRisk
