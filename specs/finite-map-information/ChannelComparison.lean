import ChannelComposition

/-!
# Comparing finite experiments by a rational postprocessor

A witness transforms the first channel's *output* into a signal with the
target channel's conditional probabilities for each listed input. Ticket
counts can use different denominators. All comparisons clear these positive
denominators, so no division or real arithmetic enters the proofs.
-/

namespace FEP.FiniteMAP.FiniteChannel

variable {X Y Z W : Type} {xs : List X} {ys : List Y} {zs : List Z} {ws : List W}

/-- Equality of the conditional probabilities on the displayed channel tables. -/
def ProbabilityEquivalent (a b : FiniteChannel xs ys) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, a.multiplicity x y * b.denominator = b.multiplicity x y * a.denominator

/-- The source channel can simulate the target using only its output and fresh randomness. -/
def IsPostprocessing (source : FiniteChannel xs ys) (target : FiniteChannel xs zs) : Prop :=
  ∃ post : FiniteChannel ys zs, ProbabilityEquivalent (compose source post) target

theorem ProbabilityEquivalent.refl (a : FiniteChannel xs ys) : ProbabilityEquivalent a a :=
  fun _ _ _ _ => rfl

theorem ProbabilityEquivalent.symm {a b : FiniteChannel xs ys} (h : ProbabilityEquivalent a b) :
    ProbabilityEquivalent b a := fun x hx y hy => (h x hx y hy).symm

theorem ProbabilityEquivalent.trans {a b c : FiniteChannel xs ys}
    (first : ProbabilityEquivalent a b) (second : ProbabilityEquivalent b c) :
    ProbabilityEquivalent a c := by
  intro x hx y hy
  apply Nat.mul_left_cancel b.denominator_pos
  calc
    _ = (a.multiplicity x y * b.denominator) * c.denominator := by ac_rfl
    _ = (b.multiplicity x y * c.denominator) * a.denominator := by rw [first x hx y hy]; ac_rfl
    _ = _ := by rw [second x hx y hy]; ac_rfl

private theorem total_congr_on {I : Type} (is : List I) {f g : I → Nat}
    (h : ∀ i ∈ is, f i = g i) : total f is = total g is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [total, h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

private theorem total_scaled {I : Type} (is : List I) {f g : I → Nat} {a b : Nat}
    (h : ∀ i ∈ is, f i * a = g i * b) : total f is * a = total g is * b := by
  rw [← total_mul_right, ← total_mul_right]
  exact total_congr_on is h

/-- Choosing an optimal action separately for each output preserves equivalence
of the ticket representations. Both sides use a common denominator. -/
theorem ProbabilityEquivalent.optimalLoss {a b : FiniteChannel xs ys} (h : ProbabilityEquivalent a b)
    {Action : Type} (cost : X → Action → Nat) (first : Action) (others : List Action) :
    observedLoss (channelCost a cost) first others ys * b.denominator =
      observedLoss (channelCost b cost) first others ys * a.denominator := by
  apply total_scaled
  intro y hy
  have scaled (u : Action) : channelCost a cost y u * b.denominator =
      channelCost b cost y u * a.denominator := by
    apply total_scaled
    intro x hx
    calc
      _ = (a.multiplicity x y * b.denominator) * cost x u := by ac_rfl
      _ = _ := by rw [h x hx y hy]; ac_rfl
  let best (p : FiniteChannel xs ys) := minimumAction (channelCost p cost y) first others
  change channelCost a cost y (best a) * b.denominator = channelCost b cost y (best b) * a.denominator
  apply Nat.le_antisymm
  · rw [← scaled]
    exact Nat.mul_le_mul_right _ (minimumAction_le _ _ _ (minimumAction_mem _ _ _))
  · rw [scaled]
    exact Nat.mul_le_mul_right _ (minimumAction_le _ _ _ (minimumAction_mem _ _ _))

/-- Every finite decision problem costs at least as much after a witnessed
postprocessing, in normalized units. For a count-derived row cost the common
input mass divides both sides as well. -/
theorem postprocessing_loss_le {source : FiniteChannel xs ys} {target : FiniteChannel xs zs}
    (h : IsPostprocessing source target) {Action : Type} (cost : X → Action → Nat)
    (first : Action) (others : List Action) :
    observedLoss (channelCost source cost) first others ys * target.denominator ≤
      observedLoss (channelCost target cost) first others zs * source.denominator := by
  obtain ⟨post, equivalence⟩ := h
  let loss := observedLoss (channelCost source cost) first others ys
  apply Nat.le_of_mul_le_mul_left (c := post.denominator) _ post.denominator_pos
  calc
    _ = (post.denominator * loss) * target.denominator := by simp only [loss, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right target.denominator
      (sequential_loss_bounds source post cost first others).2
    _ = _ := by
      rw [equivalence.optimalLoss]
      change _ * (source.denominator * post.denominator) = _
      ac_rfl

/-- If each experiment can simulate the other, every decision problem has the
same optimal risk, including when the two output carriers differ. -/
theorem mutual_postprocessing_loss_eq {a : FiniteChannel xs ys} {b : FiniteChannel xs zs}
    (ab : IsPostprocessing a b) (ba : IsPostprocessing b a)
    {Action : Type} (cost : X → Action → Nat) (first : Action) (others : List Action) :
    observedLoss (channelCost a cost) first others ys * b.denominator =
      observedLoss (channelCost b cost) first others zs * a.denominator :=
  Nat.le_antisymm (postprocessing_loss_le ab cost first others) (postprocessing_loss_le ba cost first others)

/-- Applying the same postprocessor to equivalent signal laws gives equivalent final signals. -/
theorem ProbabilityEquivalent.compose_right {a b : FiniteChannel xs ys}
    (h : ProbabilityEquivalent a b) (post : FiniteChannel ys zs) :
    ProbabilityEquivalent (compose a post) (compose b post) := by
  intro x hx z _
  change composeMultiplicity a post x z * (b.denominator * post.denominator) =
    composeMultiplicity b post x z * (a.denominator * post.denominator)
  apply total_scaled
  intro y hy
  calc
    _ = (a.multiplicity x y * b.denominator) * (post.multiplicity y z * post.denominator) := by ac_rfl
    _ = _ := by rw [h x hx y hy]; ac_rfl

/-- Consecutive witness channels compose in signal order. -/
theorem postprocessing_trans {a : FiniteChannel xs ys} {b : FiniteChannel xs zs}
    {c : FiniteChannel xs ws} (ab : IsPostprocessing a b) (bc : IsPostprocessing b c) :
    IsPostprocessing a c := by
  obtain ⟨s, hs⟩ := ab
  obtain ⟨t, ht⟩ := bc
  refine ⟨compose s t, ProbabilityEquivalent.trans ?_ ((hs.compose_right t).trans ht)⟩
  intro x _ w _
  -- Use the existing associativity of the two finite sums. Here each input's
  -- first-stage ticket vector plays the role of a cost with one dummy action.
  have assoc := congrFun (congrFun (channelCost_compose s t
    (fun y (_ : Unit) => a.multiplicity x y)) w) ()
  have entries : (compose a (compose s t)).multiplicity x w =
      (compose (compose a s) t).multiplicity x w := by
    simpa [channelCost, compose, composeMultiplicity, Nat.mul_comm] using assoc
  rw [entries]
  change _ * ((a.denominator * s.denominator) * t.denominator) =
    _ * (a.denominator * (s.denominator * t.denominator))
  rw [Nat.mul_assoc]

namespace ComparisonExamples

/-- A one-sided noise source: false stays false, while true is split equally.
Each elementary ticket is replicated `copies` times. -/
def asymmetric (copies : Nat) (positive : 0 < copies) : FiniteChannel [false, true] [false, true] where
  multiplicity x y := if x then copies else if y then 0 else 2 * copies
  denominator := 2 * copies
  denominator_pos := Nat.mul_pos (by decide) positive
  row_sum x _ := by cases x <;> simp [total, Nat.two_mul]

/-- The simulated table has four tickets per row, the target six. The source
reveals the input and the target makes mistakes with positive probability. -/
theorem asymmetric_witness :
    IsPostprocessing (BinaryFourToOne.symmetric 2 0 (by decide)) (asymmetric 3 (by decide)) := by
  refine ⟨asymmetric 1 (by decide), ?_⟩
  intro x _ y _
  cases x <;> cases y <;> decide

/-- A single binary guessing task rules out the reverse simulation. -/
theorem asymmetric_no_reverse :
    ¬ IsPostprocessing (asymmetric 3 (by decide)) (BinaryFourToOne.symmetric 2 0 (by decide)) := by
  intro h
  have impossible := postprocessing_loss_le h (zeroOneLoss (Class := Bool)) false [true]
  exact (by decide : ¬ 3 * 2 ≤ 0 * 6) impossible

/-- Inverting the reported bit converts each table to the other. One uses
four tickets per row and the other uses eight. -/
theorem relabeling_witnesses :
    let a := BinaryFourToOne.symmetric 3 1 (by decide)
    let b := BinaryFourToOne.symmetric 2 6 (by decide)
    IsPostprocessing a b ∧ IsPostprocessing b a := by
  constructor <;> refine ⟨BinaryFourToOne.symmetric 0 1 (by decide), ?_⟩ <;>
    intro x _ y _ <;> cases x <;> cases y <;> decide

end ComparisonExamples

#print axioms ProbabilityEquivalent.optimalLoss
#print axioms postprocessing_loss_le
#print axioms mutual_postprocessing_loss_eq
#print axioms postprocessing_trans
#print axioms ComparisonExamples.asymmetric_witness
#print axioms ComparisonExamples.asymmetric_no_reverse
#print axioms ComparisonExamples.relabeling_witnesses

end FEP.FiniteMAP.FiniteChannel
