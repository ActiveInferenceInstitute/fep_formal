import ChannelComparison
import ChannelRegret

/-!
# A payoff certificate that rules out a finite postprocessor

For a nonempty input roster with a uniform prior, divide each ticket payoff
by the roster length times its channel denominator to get an expected reward.
The input count is common to both scores, so the certificate only needs to
clear the two positive channel denominators.
-/

namespace FEP.FiniteMAP.FiniteChannel

variable {X Y Z : Type} {xs : List X} {ys : List Y} {zs : List Z}

/-- Payoff from reporting the target output itself, in target ticket units. -/
def identityPayoff (target : FiniteChannel xs zs) (payoff : X → Z → Nat) : Nat :=
  total (fun z => channelCost target payoff z z) zs

/-- Best payoff from a separate choice of target report at each source output,
in source ticket units. Tied reports attain the same score. -/
def sourcePayoffBound (source : FiniteChannel xs ys) (payoff : X → Z → Nat)
    (first : Z) (others : List Z) : Nat :=
  total (fun y => channelCost source payoff y (winner (channelCost source payoff y) first others)) ys

private theorem sum_le {I : Type} (is : List I) {f g : I → Nat}
    (h : ∀ i ∈ is, f i ≤ g i) : total f is ≤ total g is := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    exact Nat.add_le_add (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem equivalent_score_le {a b : FiniteChannel xs zs}
    (equiv : ProbabilityEquivalent a b) (payoff : X → Z → Nat) :
    identityPayoff b payoff * a.denominator ≤ identityPayoff a payoff * b.denominator := by
  unfold identityPayoff
  rw [← total_mul_right, ← total_mul_right]
  apply sum_le
  intro z hz
  unfold channelCost
  rw [← total_mul_right, ← total_mul_right]
  apply sum_le
  intro x hx
  apply Nat.le_of_eq
  calc
    _ = (b.multiplicity x z * a.denominator) * payoff x z := by ac_rfl
    _ = _ := by rw [← equiv x hx z hz]; ac_rfl

private theorem compose_score_le (source : FiniteChannel xs ys)
    {first : Z} {others : List Z} (post : FiniteChannel ys (first :: others))
    (payoff : X → Z → Nat) :
    identityPayoff (compose source post) payoff ≤
      post.denominator * sourcePayoffBound source payoff first others := by
  let best (y : Y) (_ : Unit) :=
    channelCost source payoff y (winner (channelCost source payoff y) first others)
  unfold identityPayoff
  rw [channelCost_compose]
  calc
    _ ≤ fixedLoss (channelCost post best) (first :: others) () := by
      apply sum_le
      intro z hz
      apply sum_le
      intro y _
      exact Nat.mul_le_mul_left _ (le_winner (channelCost source payoff y) first others hz)
    _ = _ := fixedLoss_channelCost post best ()

/-- A target report drawn by postprocessing cannot earn more than the best
source decision. The nonempty target roster is also the available report list. -/
theorem postprocessing_identityPayoff_le {source : FiniteChannel xs ys}
    {first : Z} {others : List Z} {target : FiniteChannel xs (first :: others)}
    (witness : IsPostprocessing source target) (payoff : X → Z → Nat) :
    identityPayoff target payoff * source.denominator ≤
      sourcePayoffBound source payoff first others * target.denominator := by
  obtain ⟨post, equiv⟩ := witness
  have comparison := Nat.le_trans (equivalent_score_le equiv payoff)
    (Nat.mul_le_mul_right target.denominator (compose_score_le source post payoff))
  apply Nat.le_of_mul_le_mul_left (c := post.denominator) _ post.denominator_pos
  simpa only [compose, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using comparison

/-- A strict advantage for the target's identity report certifies that no
normalized ticket postprocessor can simulate the target from the source. -/
theorem not_postprocessing_of_payoff_separation {source : FiniteChannel xs ys}
    {first : Z} {others : List Z} {target : FiniteChannel xs (first :: others)}
    (payoff : X → Z → Nat)
    (gap : sourcePayoffBound source payoff first others * target.denominator <
      identityPayoff target payoff * source.denominator) : ¬ IsPostprocessing source target :=
  fun witness => Nat.not_le_of_gt gap (postprocessing_identityPayoff_le witness payoff)

/-- Under the uniform binary prior, a correct guess pays one. The 3/8-flip
source scores at most 10/16, while the 1/4-flip target reports correctly
with probability 6/8. This matches the Python certificate in the API guide. -/
theorem three_eighths_to_quarter_certificate :
    let source := BinaryFourToOne.symmetric 5 3 (by decide)
    let target := BinaryFourToOne.symmetric 3 1 (by decide)
    let payoff := fun (x z : Bool) => if x == z then 1 else 0
    sourcePayoffBound source payoff false [true] = 10 ∧
      identityPayoff target payoff = 6 ∧ ¬ IsPostprocessing source target := by
  intro source target payoff
  refine ⟨by decide, by decide, not_postprocessing_of_payoff_separation payoff ?_⟩
  decide

#print axioms postprocessing_identityPayoff_le
#print axioms not_postprocessing_of_payoff_separation
#print axioms three_eighths_to_quarter_certificate

end FEP.FiniteMAP.FiniteChannel
