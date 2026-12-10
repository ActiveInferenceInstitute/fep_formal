import ChannelComposition

/-!
# Complementary sensors

The four pairs of Boolean truths each occur once. One sensor reports the
first bit, the other reports the second. After seeing a report, the agent
guesses both bits. The relative cost of the unreported bit determines which
sensor is preferable.
-/

namespace FEP.FiniteMAP.ComplementarySensors

abbrev State := Bool × Bool

private def otherStates : List State := [(false, true), (true, false), (true, true)]

/-- One case per possible truth. An action guesses a complete truth using
the same enumeration. -/
def states : List State := (false, false) :: otherStates

private theorem mem_states (s : State) : s ∈ states := by
  rcases s with ⟨x, y⟩
  cases x <;> cases y <;> decide

/-- Read one selected bit, with one ticket per input. -/
def sensor (readBit : State → Bool) : FiniteChannel states [false, true] where
  multiplicity s report := if readBit s = report then 1 else 0
  denominator := 1
  denominator_pos := by decide
  row_sum s _ := by cases readBit s <;> simp [total]

/-- Either of the nonnegative error penalties can vanish. -/
def loss (a b : Nat) (truth guess : State) : Nat :=
  (if truth.1 = guess.1 then 0 else a) + (if truth.2 = guess.2 then 0 else b)

/-- Least total loss over all four cases, using only the selected bit. -/
def sensorLoss (readBit : State → Bool) (a b : Nat) : Nat :=
  observedLoss (channelCost (sensor readBit) (loss a b)) (false, false) otherStates [false, true]

private theorem firstCost (a b : Nat) (y : Bool) (guess : State) :
    channelCost (sensor Prod.fst) (loss a b) y guess =
      (if y = guess.1 then b else 2 * a + b) := by
  rcases guess with ⟨u, v⟩
  cases u <;> cases v <;> cases y <;>
    simp [sensor, channelCost, states, otherStates, total, loss] <;> omega

private theorem secondCost (a b : Nat) (y : Bool) (guess : State) :
    channelCost (sensor Prod.snd) (loss a b) y guess =
      (if y = guess.2 then a else 2 * b + a) := by
  rcases guess with ⟨u, v⟩
  cases u <;> cases v <;> cases y <;>
    simp [sensor, channelCost, states, otherStates, total, loss] <;> omega

private theorem minimum_eq (cost : State → Nat) (target : Nat) (guess : State)
    (attains : cost guess = target) (lower : ∀ s, target ≤ cost s) :
    cost (minimumAction cost (false, false) otherStates) = target := by
  exact Nat.le_antisymm
    (attains ▸ minimumAction_le cost (false, false) otherStates (mem_states guess)) (lower _)

/-- Divide these total losses by four to get expected risks b/2 and a/2. -/
theorem optimalLosses (a b : Nat) :
    sensorLoss Prod.fst a b = 2 * b ∧ sensorLoss Prod.snd a b = 2 * a := by
  let first := channelCost (sensor Prod.fst) (loss a b)
  let second := channelCost (sensor Prod.snd) (loss a b)
  have h₁ (y : Bool) : first y (minimumAction (first y) (false, false) otherStates) = b := by
    apply minimum_eq _ _ (y, false)
    · simp [first, firstCost]
    · intro s
      simp only [first, firstCost]
      split <;> omega
  have h₂ (y : Bool) : second y (minimumAction (second y) (false, false) otherStates) = a := by
    apply minimum_eq _ _ (false, y)
    · simp [second, secondCost]
    · intro s
      simp only [second, secondCost]
      split <;> omega
  change total (fun y => first y (minimumAction (first y) (false, false) otherStates)) _ = _ ∧
    total (fun y => second y (minimumAction (second y) (false, false) otherStates)) _ = _
  simp [total, h₁, h₂, Nat.two_mul]

/-- Valuing only the first or second bit reverses the strict ranking. -/
theorem ranking_reverses :
    sensorLoss Prod.fst 1 0 < sensorLoss Prod.snd 1 0 ∧
    sensorLoss Prod.snd 0 1 < sensorLoss Prod.fst 0 1 := by
  simp [(optimalLosses 1 0).1, (optimalLosses 1 0).2,
    (optimalLosses 0 1).1, (optimalLosses 0 1).2]

/-- An output-only rational channel must reproduce every conditional target
probability. Its denominator scales each deterministic target ticket. -/
def CanPostprocess (source target : State → Bool) : Prop :=
  ∃ post : FiniteChannel [false, true] [false, true], ∀ s y,
    (FiniteChannel.compose (sensor source) post).multiplicity s y =
      post.denominator * (sensor target).multiplicity s y

private theorem composed_cell (readBit : State → Bool)
    (post : FiniteChannel [false, true] [false, true]) (s : State) (y : Bool) :
    (FiniteChannel.compose (sensor readBit) post).multiplicity s y =
      post.multiplicity (readBit s) y := by
  cases h : readBit s <;>
    simp [FiniteChannel.compose, FiniteChannel.composeMultiplicity, total, sensor, h]

/-- If two truths have identical source reports and different targets, the
same postprocessing row would assign both zero and full probability to true. -/
private theorem no_post_of_collision (source target : State → Bool) (s t : State)
    (same : source s = source t) (off : target s = false) (on : target t = true) :
    ¬ CanPostprocess source target := by
  rintro ⟨post, law⟩
  have h₀ := law s true
  have h₁ := law t true
  rw [composed_cell, same] at h₀
  rw [composed_cell] at h₁
  simp [sensor, off] at h₀
  simp [sensor, on] at h₁
  have hp := post.denominator_pos
  omega

/-- Neither bit can be obtained by randomizing the report of the other. -/
theorem noPostprocessing :
    ¬ CanPostprocess Prod.fst Prod.snd ∧ ¬ CanPostprocess Prod.snd Prod.fst := by
  exact ⟨no_post_of_collision _ _ (false, false) (false, true) rfl rfl rfl,
    no_post_of_collision _ _ (false, false) (true, false) rfl rfl rfl⟩

#print axioms optimalLosses
#print axioms ranking_reverses
#print axioms noPostprocessing

end FEP.FiniteMAP.ComplementarySensors
