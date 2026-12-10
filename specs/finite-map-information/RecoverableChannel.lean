import RandomizedDecision

/-!
# When does an output preserve every decision about its input?

Equality for a particular loss table requires a shared minimizing action at
each output. Here the decision problem may assign arbitrary costs to *input
labels themselves*. The single diagnostic task of guessing the input label
detects whether a channel preserves the optimum for all such problems.
-/

namespace FEP.FiniteMAP.FiniteChannel

variable {X Y : Type} {head : X} {tail : List X} {outputs : List Y}

/-- No two distinct listed input labels can produce the same output. -/
def SeparatesInputs (channel : FiniteChannel (head :: tail) outputs) : Prop :=
  ∀ y ∈ outputs, ∀ x ∈ head :: tail, ∀ z ∈ head :: tail,
    0 < channel.multiplicity x y → 0 < channel.multiplicity z y → x = z

/-- A deterministic decoder. An unreachable output returns the first input. -/
def decodeInput (channel : FiniteChannel (head :: tail) outputs) (y : Y) : X :=
  ((head :: tail).find? (fun x => decide (0 < channel.multiplicity x y))).getD head

/-- The decoder recovers every input on each output it can actually send. -/
theorem separates_iff_decode (channel : FiniteChannel (head :: tail) outputs) :
    channel.SeparatesInputs ↔
      ∀ y ∈ outputs, ∀ x ∈ head :: tail, 0 < channel.multiplicity x y →
        channel.decodeInput y = x := by
  constructor
  · intro sep y hy x hx hp
    unfold decodeInput
    cases h : (head :: tail).find? (fun i => decide (0 < channel.multiplicity i y)) with
    | none =>
      exact False.elim ((List.find?_eq_none.mp h x hx) (decide_eq_true hp))
    | some z =>
      have hz : decide (0 < channel.multiplicity z y) = true :=
        List.find?_some (p := fun i => decide (0 < channel.multiplicity i y)) h
      exact sep y hy z (List.mem_of_find?_eq_some h) x hx (of_decide_eq_true hz) hp
  · intro dec y hy x hx z hz hp hq
    exact (dec y hy x hx hp).symm.trans (dec y hy z hz hq)

/-- A decoder transports a fine minimizing decision to each reachable output. -/
theorem preserves_of_separates (channel : FiniteChannel (head :: tail) outputs)
    (sep : channel.SeparatesInputs) {Action : Type} (cost : X → Action → Nat)
    (first : Action) (others : List Action) :
    channel.denominator * observedLoss cost first others (head :: tail) =
      observedLoss (channelCost channel cost) first others outputs := by
  apply (fineLoss_eq_channelLoss_iff ..).mpr
  intro y hy
  refine ⟨minimumAction (cost (channel.decodeInput y)) first others,
    minimumAction_mem .., ?_⟩
  intro x hx hp
  rw [(separates_iff_decode channel).mp sep y hy x hx hp]

/-- The zero-one input guessing problem alone detects overlapping supports. -/
theorem matching_preserved_iff_separates [DecidableEq X]
    (channel : FiniteChannel (head :: tail) outputs) :
    channel.denominator * observedLoss zeroOneLoss head tail (head :: tail) =
        observedLoss (channelCost channel zeroOneLoss) head tail outputs ↔
      channel.SeparatesInputs := by
  constructor
  · intro preserved y hy x hx z hz hp hq
    obtain ⟨a, _, common⟩ := (fineLoss_eq_channelLoss_iff ..).mp preserved y hy
    have match_input (i : X) (hi : i ∈ head :: tail) (pos : 0 < channel.multiplicity i y) :
        i = a := by
      have best := minimumAction_le (zeroOneLoss i) head tail hi
      rw [common i hi pos] at best
      simpa [zeroOneLoss] using best
    exact (match_input x hx hp).trans (match_input z hz hq).symm
  · exact fun sep => preserves_of_separates channel sep zeroOneLoss head tail

/-- Universal risk preservation is equivalent to exact input recovery.
A loss table on a fixed hidden truth can give equality under weaker conditions. -/
theorem preserves_all_iff_separates [DecidableEq X]
    (channel : FiniteChannel (head :: tail) outputs) :
    (∀ (Action : Type) (cost : X → Action → Nat) (first : Action) (others : List Action),
      channel.denominator * observedLoss cost first others (head :: tail) =
        observedLoss (channelCost channel cost) first others outputs) ↔
    channel.SeparatesInputs := by
  exact ⟨fun h => (matching_preserved_iff_separates channel).mp (h X zeroOneLoss head tail),
    fun h _ => preserves_of_separates channel h⟩

/-- Both inputs prefer the same action under this cost. A fair-coin report
preserves its mean loss of 3/2, yet cannot recover the input. -/
theorem fair_coin_preserves_one_problem :
    let coin := BinaryFourToOne.symmetric 1 1 (by decide)
    let cost := fun (x a : Bool) => if a then 4 else if x then 2 else 1
    2 * observedLoss cost false [true] [false, true] =
      observedLoss (channelCost coin cost) false [true] [false, true] ∧
    ¬ coin.SeparatesInputs := by
  dsimp only
  constructor
  · decide
  · intro h
    have impossible := h false (by decide) false (by decide) true (by decide)
      (by decide) (by decide)
    cases impossible

#print axioms separates_iff_decode
#print axioms preserves_of_separates
#print axioms matching_preserved_iff_separates
#print axioms preserves_all_iff_separates
#print axioms fair_coin_preserves_one_problem

end FEP.FiniteMAP.FiniteChannel
