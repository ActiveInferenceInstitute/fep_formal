import RandomizedDecision

/-!
# Exact decision regret of a rational observation channel

A fixed action incurs the same expected loss before and after the channel.
For a rule that depends on the output, each input/output ticket instead uses
the action selected for its output. Its excess over the input's minimum is a
nonnegative integer. Summing these individual regrets explains the entire
increase in optimal loss when the fine input is hidden.
-/

namespace FEP.FiniteMAP.FiniteChannel

variable {Input Output Action : Type} {inputs : List Input} {outputs : List Output}

/-- The channel multiplies any fixed action's unnormalized loss by its ticket
denominator. With a singleton decision set all outputs share this action. -/
theorem fixedLoss_channelCost (channel : FiniteChannel inputs outputs)
    (cost : Input → Action → Nat) (a : Action) :
    fixedLoss (channelCost channel cost) outputs a = channel.denominator * fixedLoss cost inputs a := by
  symm
  exact (fineLoss_eq_channelLoss_iff channel cost a []).mpr
    (fun _ _ => ⟨a, List.mem_cons_self, fun _ _ _ => rfl⟩)

/-- The additional input loss caused by taking `a` instead of an input-optimal action. -/
def inputRegret (cost : Input → Action → Nat) (first : Action) (others : List Action)
    (x : Input) (a : Action) : Nat :=
  cost x a - cost x (minimumAction (cost x) first others)

/-- The contribution of output `y` to total regret, in channel-ticket units. -/
def outputRegret (channel : FiniteChannel inputs outputs) (cost : Input → Action → Nat)
    (first : Action) (others : List Action) (y : Output) (a : Action) : Nat :=
  total (fun x => channel.multiplicity x y * inputRegret cost first others x a) inputs

/-- Any admissible output-dependent rule pays the scaled input optimum plus
its ticket-weighted regret. Input optimality ensures the natural-number
subtraction in `inputRegret` never truncates a negative difference. -/
theorem policyLoss_eq_fine_add_regret (channel : FiniteChannel inputs outputs)
    (cost : Input → Action → Nat) (first : Action) (others : List Action)
    (report : Output → Action) (admissible : ∀ y, report y ∈ first :: others) :
    total (fun y => channelCost channel cost y (report y)) outputs =
      channel.denominator * observedLoss cost first others inputs +
        total (fun y => outputRegret channel cost first others y (report y)) outputs := by
  let best x := cost x (minimumAction (cost x) first others)
  let baseline (x : Input) (_ : Unit) := best x
  have splitCost (y : Output) (x : Input) :
      cost x (report y) = best x + inputRegret cost first others x (report y) := by
    have h := minimumAction_le (cost x) first others (admissible y)
    simp only [best, inputRegret]
    omega
  have splitOutput (y : Output) :
      channelCost channel cost y (report y) = channelCost channel baseline y () +
        outputRegret channel cost first others y (report y) := by
    unfold channelCost outputRegret
    rw [← total_add_scores]
    apply congrArg (fun f => total f inputs)
    funext x
    rw [← Nat.mul_add]
    exact congrArg (channel.multiplicity x y * ·) (splitCost y x)
  calc
    _ = total (fun y => channelCost channel baseline y () +
          outputRegret channel cost first others y (report y)) outputs :=
      congrArg (fun f => total f outputs) (funext splitOutput)
    _ = _ := by
      rw [total_add_scores]
      exact congrArg (· + _) (fixedLoss_channelCost channel baseline ())

/-- Select a minimizing action separately at each output. The gap is then
exactly the sum of the regrets that those selected actions incur on the inputs
which could produce each output. Impossible transitions have zero weight. -/
theorem optimalLossGap_eq_totalRegret (channel : FiniteChannel inputs outputs)
    (cost : Input → Action → Nat) (first : Action) (others : List Action) :
    let report := fun y => minimumAction (channelCost channel cost y) first others
    observedLoss (channelCost channel cost) first others outputs -
      channel.denominator * observedLoss cost first others inputs =
      total (fun y => outputRegret channel cost first others y (report y)) outputs := by
  dsimp only
  unfold observedLoss
  rw [policyLoss_eq_fine_add_regret channel cost first others _
    (fun y => minimumAction_mem (channelCost channel cost y) first others)]
  exact Nat.add_sub_cancel_left _ _

/-- Optimizing among fixed actions commutes with passing the data through a
channel. Normalization by the positive channel denominator recovers the same
erased-data risk as before. -/
theorem erasedLoss_channelCost (channel : FiniteChannel inputs outputs) (cost : Input → Action → Nat)
    (first : Action) (others : List Action) :
    erasedLoss (channelCost channel cost) first others outputs =
      channel.denominator * erasedLoss cost first others inputs := by
  let before := fixedLoss cost inputs
  let after := fixedLoss (channelCost channel cost) outputs
  let u := minimumAction before first others
  let v := minimumAction after first others
  have scale (a : Action) : after a = channel.denominator * before a :=
    fixedLoss_channelCost channel cost a
  change after v = channel.denominator * before u
  apply Nat.le_antisymm
  · rw [← scale]
    exact minimumAction_le after first others (minimumAction_mem before first others)
  · rw [scale]
    exact Nat.mul_le_mul_left _ (minimumAction_le before first others (minimumAction_mem after first others))

/-- The decision maker can ignore the channel output and take a fixed action. -/
theorem channelLoss_le_scaledErasedLoss (channel : FiniteChannel inputs outputs)
    (cost : Input → Action → Nat) (first : Action) (others : List Action) :
    observedLoss (channelCost channel cost) first others outputs ≤
      channel.denominator * erasedLoss cost first others inputs := by
  rw [← erasedLoss_channelCost channel cost first others]
  exact observedLoss_le_erasedLoss _ first others outputs

/-- With a quarter flip, the two output labels each account for three extra
mistakes per forty tickets. The optimum rises from 8/40 to 14/40. -/
theorem quarter_flip_regret :
    let channel := BinaryFourToOne.symmetric 3 1 (by decide)
    let cost := BinaryFourToOne.binaryCost
    let report := fun y => minimumAction (channelCost channel cost y) false [true]
    outputRegret channel cost false [true] false (report false) = 3 ∧
      outputRegret channel cost false [true] true (report true) = 3 ∧
      observedLoss (channelCost channel cost) false [true] [false, true] -
        channel.denominator * observedLoss cost false [true] [false, true] = 6 := by decide

#print axioms fixedLoss_channelCost
#print axioms policyLoss_eq_fine_add_regret
#print axioms optimalLossGap_eq_totalRegret
#print axioms erasedLoss_channelCost
#print axioms channelLoss_le_scaledErasedLoss
#print axioms quarter_flip_regret

end FEP.FiniteMAP.FiniteChannel
