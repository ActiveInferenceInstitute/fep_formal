import Std

/-!
# Finite Bayesian decisions with observed, grouped, or erased data

A row assigns each candidate class its nonnegative joint count with one
observation. The winning class maximizes correct classifications under zero-one
loss. All scores share the same normalization, so the proofs use natural
numbers and remain defined for impossible observations. Arbitrary nonnegative
integer losses allow different truth and action sets. Zero–one loss recovers
the classification counts when each class is enumerated exactly once.
-/

namespace FEP.FiniteMAP

variable {Class : Type}

/-- Select the first best element of a nonempty list using a decidable preference. -/
private def selectBest (prefer : Class → Class → Prop) [DecidableRel prefer]
    (first : Class) : List Class → Class
  | [] => first
  | next :: rest =>
    let other := selectBest prefer next rest
    if prefer first other then first else other

private theorem selectBest_mem (prefer : Class → Class → Prop) [DecidableRel prefer]
    (first : Class) (others : List Class) :
    selectBest prefer first others ∈ first :: others := by
  induction others generalizing first with
  | nil => simp [selectBest]
  | cons next rest ih =>
    simp only [selectBest]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih next)

private theorem selectBest_optimal (prefer : Class → Class → Prop) [DecidableRel prefer]
    (trans : ∀ {a b c}, prefer a b → prefer b c → prefer a c)
    (comp : ∀ a b, prefer a b ∨ prefer b a) (first : Class) (others : List Class)
    {c : Class} (hc : c ∈ first :: others) : prefer (selectBest prefer first others) c := by
  induction others generalizing first with
  | nil =>
    simp only [List.mem_singleton] at hc
    subst c
    exact (comp first first).elim id id
  | cons next rest ih =>
    simp only [selectBest]
    split
    next h =>
      rcases List.mem_cons.mp hc with rfl | ht
      · exact (comp c c).elim id id
      · exact trans h (ih next ht)
    next h =>
      rcases List.mem_cons.mp hc with rfl | ht
      · exact (comp c _).resolve_left h
      · exact ih next ht

/-- Choose a maximizer over a nonempty candidate list, breaking ties toward its head. -/
def winner (score : Class → Nat) (first : Class) (others : List Class) : Class :=
  selectBest (fun c d => score d ≤ score c) first others

theorem winner_mem (score : Class → Nat) (first : Class) (others : List Class) :
    winner score first others ∈ first :: others :=
  selectBest_mem _ _ _

theorem le_winner (score : Class → Nat) (first : Class) (others : List Class)
    {c : Class} (hc : c ∈ first :: others) :
    score c ≤ score (winner score first others) :=
  selectBest_optimal (fun c d => score d ≤ score c) (fun h₁ h₂ => Nat.le_trans h₂ h₁)
    (fun c d => Nat.le_total (score d) (score c)) first others hc

/-- Sum a score over a finite list of rows, retaining repeated observations. -/
def total {Row : Type} (score : Row → Nat) : List Row → Nat
  | [] => 0
  | row :: rows => score row + total score rows

/-- Summing the zero score contributes nothing, even for repeated rows. -/
theorem total_zero {Row : Type} (rows : List Row) : total (fun _ => 0) rows = 0 := by
  induction rows <;> simp_all [total]

/-- Total of a pointwise sum of scores. -/
theorem total_add_scores {Row : Type} (f g : Row → Nat) (rows : List Row) :
    total (fun x => f x + g x) rows = total f rows + total g rows := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, ih]
    exact Nat.add_add_add_comm _ _ _ _

/-- A common right-hand factor can be taken outside the sum. -/
theorem total_mul_right {Row : Type} (f : Row → Nat) (rows : List Row) (a : Nat) :
    total (fun x => f x * a) rows = total f rows * a := by
  induction rows with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_mul]

/-- Total of a score over concatenated lists of rows. -/
theorem total_append {Row : Type} (f : Row → Nat) (xs ys : List Row) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

private theorem total_le {Row : Type} (f g : Row → Nat) (rows : List Row)
    (h : ∀ r ∈ rows, f r ≤ g r) : total f rows ≤ total g rows := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    exact Nat.add_le_add (h r List.mem_cons_self)
      (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))

/-- Additive error on a list of rows. Each occurrence contributes its own
allowance, and bounds are needed only on rows that actually occur. -/
theorem total_le_add_error {Row : Type} (f g error : Row → Nat) (rows : List Row)
    (h : ∀ r ∈ rows, f r ≤ g r + error r) :
    total f rows ≤ total g rows + total error rows := by
  rw [← total_add_scores]
  exact total_le _ _ rows h

private theorem total_eq_iff {Row : Type} (f g : Row → Nat) (rows : List Row)
    (h : ∀ r ∈ rows, f r ≤ g r) :
    total f rows = total g rows ↔ ∀ r ∈ rows, f r = g r := by
  induction rows with
  | nil => simp [total]
  | cons r rs ih =>
    have hhead := h r List.mem_cons_self
    have htail : ∀ s ∈ rs, f s ≤ g s := fun s hs => h s (List.mem_cons_of_mem _ hs)
    have hsum := total_le f g rs htail
    constructor
    · intro heq
      change f r + total f rs = g r + total g rs at heq
      have same : f r = g r := Nat.add_right_cancel (Nat.le_antisymm
        (Nat.add_le_add_right hhead (total f rs))
        (Nat.le_trans (Nat.add_le_add_left hsum _) (Nat.le_of_eq heq.symm)))
      rw [same] at heq
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact same
      · exact (ih htail).mp (Nat.add_left_cancel heq) s hs
    · intro heq
      have hs := (ih htail).mpr fun s hs => heq s (List.mem_cons_of_mem _ hs)
      simp only [total, heq r List.mem_cons_self, hs]

/-- Joint count of correct decisions when every observation uses class `c`. -/
def fixedCorrect (rows : List (Class → Nat)) (c : Class) : Nat :=
  total (fun r => r c) rows

/-- Best attainable correct count when the observation has been erased. -/
def erasedCorrect (first : Class) (others : List Class) (rows : List (Class → Nat)) : Nat :=
  fixedCorrect rows (winner (fixedCorrect rows) first others)

/-- Attainable correct count when a MAP decision is made separately for each row. -/
def observedCorrect (first : Class) (others : List Class) (rows : List (Class → Nat)) : Nat :=
  total (fun r => r (winner r first others)) rows

/-- No observation-dependent decision among the allowed classes exceeds MAP. -/
theorem policy_le_observed {Obs : Type} (first : Class) (others : List Class)
    (observations : List Obs) (counts : Obs → Class → Nat) (report : Obs → Class)
    (h : ∀ o ∈ observations, report o ∈ first :: others) :
    total (fun o => counts o (report o)) observations ≤
      total (fun o => counts o (winner (counts o) first others)) observations :=
  total_le _ _ observations fun o ho => le_winner (counts o) first others (h o ho)

theorem erased_le_observed (first : Class) (others : List Class) (rows : List (Class → Nat)) :
    erasedCorrect first others rows ≤ observedCorrect first others rows :=
  policy_le_observed first others rows id (fun _ => winner (fixedCorrect rows) first others)
    (fun _ _ => winner_mem _ first others)

/-- Equality is equivalent to a *shared* maximizer. Tied row winners may differ
under the chosen tie-breaker even when the value of the observation is zero. -/
theorem erased_eq_observed_iff (first : Class) (others : List Class) (rows : List (Class → Nat)) :
    erasedCorrect first others rows = observedCorrect first others rows ↔
      ∃ c ∈ first :: others, ∀ r ∈ rows, r c = r (winner r first others) := by
  constructor
  · intro h
    let c := winner (fixedCorrect rows) first others
    have hc : c ∈ first :: others := winner_mem _ _ _
    refine ⟨c, hc, ?_⟩
    exact (total_eq_iff (fun r : Class → Nat => r c) (fun r => r (winner r first others))
      rows (fun r _ => le_winner r first others hc)).mp h
  · rintro ⟨c, hc, h⟩
    have heq : fixedCorrect rows c = observedCorrect first others rows :=
      (total_eq_iff _ _ rows (fun r _ => le_winner r first others hc)).mpr h
    exact Nat.le_antisymm (erased_le_observed first others rows)
      (heq ▸ le_winner (fixedCorrect rows) first others hc)

private theorem total_flatten {Row : Type} (f : Row → Nat) (blocks : List (List Row)) :
    total f blocks.flatten = total (total f) blocks := by
  induction blocks with
  | nil => rfl
  | cons b bs ih => simp [total_append, total, ih]

/-- Finely observed success is additive across a partition into blocks. -/
theorem observedCorrect_flatten (first : Class) (others : List Class)
    (blocks : List (List (Class → Nat))) :
    observedCorrect first others blocks.flatten = total (observedCorrect first others) blocks :=
  total_flatten _ blocks

/-- A deterministic coarsening groups observations into blocks. The coarsened
decision sees the block, but each finer row may have its own maximizer. -/
theorem coarsened_le_fine (first : Class) (others : List Class)
    (blocks : List (List (Class → Nat))) :
    total (erasedCorrect first others) blocks ≤ observedCorrect first others blocks.flatten := by
  rw [observedCorrect_flatten]
  exact total_le _ _ blocks fun b _ => erased_le_observed first others b

/-- Coarsening preserves optimal accuracy exactly when each block admits a
common MAP class. Different blocks can have different common classes. -/
theorem coarsened_eq_fine_iff (first : Class) (others : List Class)
    (blocks : List (List (Class → Nat))) :
    total (erasedCorrect first others) blocks = observedCorrect first others blocks.flatten ↔
      ∀ b ∈ blocks, ∃ c ∈ first :: others, ∀ r ∈ b, r c = r (winner r first others) := by
  rw [observedCorrect_flatten, total_eq_iff _ _ blocks (fun b _ => erased_le_observed first others b)]
  constructor
  · intro h b hb
    exact (erased_eq_observed_iff first others b).mp (h b hb)
  · intro h b hb
    exact (erased_eq_observed_iff first others b).mpr (h b hb)

section Decision

variable {Obs Action Truth : Type}

/-- Unnormalized conditional loss. A joint-count row indexes truths; the
loss table can have different truth and action types and asymmetric entries. -/
def rowLoss (truths : List Truth) (loss : Truth → Action → Nat)
    (counts : Truth → Nat) (action : Action) : Nat :=
  total (fun truth => counts truth * loss truth action) truths

/-- Compute the first minimizing action, including at an impossible observation. -/
def minimumAction (cost : Action → Nat) (first : Action) (others : List Action) : Action :=
  selectBest (fun a b => cost a ≤ cost b) first others

theorem minimumAction_mem (cost : Action → Nat) (first : Action) (others : List Action) :
    minimumAction cost first others ∈ first :: others := selectBest_mem _ _ _

theorem minimumAction_le (cost : Action → Nat) (first : Action) (others : List Action)
    {a : Action} (ha : a ∈ first :: others) : cost (minimumAction cost first others) ≤ cost a :=
  selectBest_optimal (fun a b => cost a ≤ cost b) Nat.le_trans
    (fun a b => Nat.le_total (cost a) (cost b)) first others ha

/-- Total loss of a fixed action, with one cost vector per observation. For
joint counts, use `fun o => rowLoss truths loss (counts o)` for `cost`. -/
def fixedLoss (cost : Obs → Action → Nat) (rows : List Obs) (action : Action) : Nat :=
  total (fun o => cost o action) rows

def erasedLoss (cost : Obs → Action → Nat) (first : Action) (others : List Action)
    (rows : List Obs) : Nat :=
  fixedLoss cost rows (minimumAction (fixedLoss cost rows) first others)

def observedLoss (cost : Obs → Action → Nat) (first : Action) (others : List Action)
    (rows : List Obs) : Nat :=
  total (fun o => cost o (minimumAction (cost o) first others)) rows

/-- The rowwise minimum attains the least total loss of any allowed policy. -/
theorem observedLoss_le_policy (cost : Obs → Action → Nat) (first : Action)
    (others : List Action) (rows : List Obs) (report : Obs → Action)
    (h : ∀ o ∈ rows, report o ∈ first :: others) :
    observedLoss cost first others rows ≤ total (fun o => cost o (report o)) rows :=
  total_le _ _ rows fun o ho => minimumAction_le (cost o) first others (h o ho)

theorem observedLoss_le_erasedLoss (cost : Obs → Action → Nat) (first : Action)
    (others : List Action) (rows : List Obs) :
    observedLoss cost first others rows ≤ erasedLoss cost first others rows :=
  observedLoss_le_policy cost first others rows (fun _ => minimumAction (fixedLoss cost rows) first others)
    (fun _ _ => minimumAction_mem _ first others)

/-- Checking a fixed action's aggregate loss against the observed optimum
decides whether that action minimizes every row, even when rows have ties. -/
theorem observedLoss_eq_fixedLoss_iff (cost : Obs → Action → Nat) (first : Action)
    (others : List Action) (rows : List Obs) {a : Action} (ha : a ∈ first :: others) :
    observedLoss cost first others rows = fixedLoss cost rows a ↔
      ∀ o ∈ rows, cost o (minimumAction (cost o) first others) = cost o a :=
  total_eq_iff _ _ rows (fun o _ => minimumAction_le (cost o) first others ha)

theorem observedLoss_eq_erasedLoss_iff (cost : Obs → Action → Nat) (first : Action)
    (others : List Action) (rows : List Obs) :
    observedLoss cost first others rows = erasedLoss cost first others rows ↔
      ∃ a ∈ first :: others, ∀ o ∈ rows, cost o (minimumAction (cost o) first others) = cost o a := by
  constructor
  · intro h
    have ha := minimumAction_mem (fixedLoss cost rows) first others
    exact ⟨_, ha, (observedLoss_eq_fixedLoss_iff cost first others rows ha).mp h⟩
  · rintro ⟨a, ha, h⟩
    have heq := (observedLoss_eq_fixedLoss_iff cost first others rows ha).mpr h
    exact Nat.le_antisymm (observedLoss_le_erasedLoss cost first others rows)
      (heq ▸ minimumAction_le (fixedLoss cost rows) first others ha)

private theorem observedLoss_flatten (cost : Obs → Action → Nat) (first : Action)
    (others : List Action) (blocks : List (List Obs)) :
    observedLoss cost first others blocks.flatten = total (observedLoss cost first others) blocks :=
  total_flatten _ blocks

/-- Observing fine rows incurs no greater loss than observing their blocks. -/
theorem fineLoss_le_coarsenedLoss (cost : Obs → Action → Nat) (first : Action)
    (others : List Action) (blocks : List (List Obs)) :
    observedLoss cost first others blocks.flatten ≤ total (erasedLoss cost first others) blocks := by
  rw [observedLoss_flatten]
  exact total_le _ _ blocks fun b _ => observedLoss_le_erasedLoss cost first others b

theorem fineLoss_eq_coarsenedLoss_iff (cost : Obs → Action → Nat) (first : Action)
    (others : List Action) (blocks : List (List Obs)) :
    observedLoss cost first others blocks.flatten = total (erasedLoss cost first others) blocks ↔
      ∀ b ∈ blocks, ∃ a ∈ first :: others,
        ∀ o ∈ b, cost o (minimumAction (cost o) first others) = cost o a := by
  rw [observedLoss_flatten, total_eq_iff _ _ blocks (fun b _ => observedLoss_le_erasedLoss cost first others b)]
  constructor
  · intro h b hb
    exact (observedLoss_eq_erasedLoss_iff cost first others b).mp (h b hb)
  · intro h b hb
    exact (observedLoss_eq_erasedLoss_iff cost first others b).mpr (h b hb)

end Decision

section ZeroOne

variable [DecidableEq Class]

def zeroOneLoss (truth action : Class) : Nat := if truth = action then 0 else 1

private theorem zeroOne_of_absent (classes : List Class) (counts : Class → Nat) {a : Class}
    (ha : a ∉ classes) : rowLoss classes zeroOneLoss counts a = total counts classes := by
  induction classes with
  | nil => rfl
  | cons c cs ih =>
    have hca : c ≠ a := fun e => ha (List.mem_cons.mpr (Or.inl e.symm))
    have htail : a ∉ cs := fun h => ha (List.mem_cons_of_mem c h)
    change counts c * zeroOneLoss c a + rowLoss cs zeroOneLoss counts a = counts c + total counts cs
    simp [zeroOneLoss, hca, ih htail]

/-- With each class counted once, the zero–one loss of reporting `a` is
exactly the joint mass outside `a`. -/
theorem zeroOne_rowLoss_add_correct (classes : List Class) (counts : Class → Nat) {a : Class}
    (hd : classes.Nodup) (ha : a ∈ classes) :
    rowLoss classes zeroOneLoss counts a + counts a = total counts classes := by
  induction classes with
  | nil => simp at ha
  | cons c cs ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hd
    change counts c * zeroOneLoss c a + rowLoss cs zeroOneLoss counts a + counts a =
      counts c + total counts cs
    by_cases hca : c = a
    · subst c
      simp [zeroOneLoss, zeroOne_of_absent cs counts hnot, Nat.add_comm]
    · have hmem : a ∈ cs := (List.mem_cons.mp ha).resolve_left (Ne.symm hca)
      simp [zeroOneLoss, hca, Nat.add_assoc, ih hnd hmem]

private theorem total_pair {Row : Type} (f g mass : Row → Nat) (rows : List Row)
    (h : ∀ r, f r + g r = mass r) :
    total f rows + total g rows = total mass rows := by
  rw [← total_add_scores, show (fun r => f r + g r) = mass from funext h]

omit [DecidableEq Class] in
private theorem min_add_max (cost correct : Class → Nat) (first : Class) (others : List Class)
    (mass : Nat) (pair : ∀ a ∈ first :: others, cost a + correct a = mass) :
    cost (minimumAction cost first others) + correct (winner correct first others) = mass := by
  have low := minimumAction_mem cost first others
  have high := winner_mem correct first others
  have h₁ := pair _ low
  have h₂ := pair _ high
  have h₃ := minimumAction_le cost first others high
  have h₄ := le_winner correct first others low
  exact Nat.le_antisymm
    (Nat.le_trans (Nat.add_le_add_right h₃ _) (Nat.le_of_eq h₂))
    (Nat.le_trans (Nat.le_of_eq h₁.symm) (Nat.add_le_add_left h₄ _))

/-- The observed minimum zero–one loss is exactly the mass minus observed
MAP successes, including at tied, null, and empty observation lists. -/
theorem zeroOne_observedLoss_add_observedCorrect (first : Class) (others : List Class)
    (hd : (first :: others).Nodup) (rows : List (Class → Nat)) :
    observedLoss (rowLoss (first :: others) zeroOneLoss) first others rows +
      observedCorrect first others rows = total (fun r => total r (first :: others)) rows :=
  total_pair _ _ _ rows fun r => min_add_max _ r first others _
    (fun _ ha => zeroOne_rowLoss_add_correct _ r hd ha)

/-- Erasing observations preserves the same complement identity for the
minimum fixed loss and the maximum fixed correct count. -/
theorem zeroOne_erasedLoss_add_erasedCorrect (first : Class) (others : List Class)
    (hd : (first :: others).Nodup) (rows : List (Class → Nat)) :
    erasedLoss (rowLoss (first :: others) zeroOneLoss) first others rows +
      erasedCorrect first others rows = total (fun r => total r (first :: others)) rows :=
  min_add_max _ _ first others _ fun a ha =>
    total_pair (fun r => rowLoss (first :: others) zeroOneLoss r a) (fun r => r a) _ rows
      (fun r => zeroOne_rowLoss_add_correct _ r hd ha)

/-- Zero–one loss reduction and MAP success improvement are the same count. -/
theorem zeroOne_loss_reduction_eq_correct_gain (first : Class) (others : List Class)
    (hd : (first :: others).Nodup) (rows : List (Class → Nat)) :
    erasedLoss (rowLoss (first :: others) zeroOneLoss) first others rows -
      observedLoss (rowLoss (first :: others) zeroOneLoss) first others rows =
      observedCorrect first others rows - erasedCorrect first others rows := by
  have h₁ := zeroOne_erasedLoss_add_erasedCorrect first others hd rows
  have h₂ := zeroOne_observedLoss_add_observedCorrect first others hd rows
  rw [← Nat.add_sub_add_right _ (erasedCorrect first others rows) _,
    h₁, ← h₂, Nat.add_sub_add_left]

/-- A fixed class attains the observed minimum zero–one loss exactly when it
attains the observed maximum correct count. This identifies all tied actions. -/
theorem zeroOne_common_action_iff (first : Class) (others : List Class)
    (hd : (first :: others).Nodup) (rows : List (Class → Nat)) {a : Class}
    (ha : a ∈ first :: others) :
    fixedLoss (rowLoss (first :: others) zeroOneLoss) rows a =
      observedLoss (rowLoss (first :: others) zeroOneLoss) first others rows ↔
      fixedCorrect rows a = observedCorrect first others rows := by
  have hp : fixedLoss (rowLoss (first :: others) zeroOneLoss) rows a + fixedCorrect rows a =
      total (fun r => total r (first :: others)) rows :=
    total_pair _ _ _ rows fun r => zeroOne_rowLoss_add_correct _ r hd ha
  have ho := zeroOne_observedLoss_add_observedCorrect first others hd rows
  rw [← ho] at hp
  constructor
  · intro h
    rw [h] at hp
    exact Nat.add_left_cancel hp
  · intro h
    rw [h] at hp
    exact Nat.add_right_cancel hp

end ZeroOne

section Examples

private def counts (whenFalse whenTrue : Nat) : Bool → Nat
  | false => whenFalse
  | true => whenTrue

-- Opposing strict winners make observing the row informative (accuracy 8/10 vs 5/10).
example : observedCorrect false [true] [counts 4 1, counts 1 4] = 8 ∧
    erasedCorrect false [true] [counts 4 1, counts 1 4] = 5 := by decide

-- The first row ties, and the null row has no mass. A common maximizer (true)
-- exists despite the first and second rows choosing different tie-broken winners.
example : winner (counts 2 2) false [true] = false ∧
    winner (counts 1 3) false [true] = true ∧
    erasedCorrect false [true] [counts 2 2, counts 1 3, counts 0 0] =
    observedCorrect false [true] [counts 2 2, counts 1 3, counts 0 0] := by decide

-- Merging the two strict-winner rows loses two correct classifications.
-- A separate singleton block retains its own decision; an empty block scores zero.
example :
    let blocks := [[counts 5 0, counts 0 2], [counts 0 3], []]
    total (erasedCorrect false [true]) blocks = 8 ∧
      observedCorrect false [true] blocks.flatten = 10 := by decide

-- Two truths, three actions: false, true, or abstain. Wrong guesses have
-- asymmetric costs of 6 and 9. Abstention costs 2 for either truth.
private def rejectLoss (truth : Bool) (action : Fin 3) : Nat :=
  match action.val with
  | 0 => if truth then 9 else 0
  | 1 => if truth then 0 else 6
  | _ => 2

example :
    let cost := rowLoss [false, true] rejectLoss
    let rows := [counts 7 3, counts 3 7]
    minimumAction (cost (counts 7 3)) 0 [1, 2] = 2 ∧
      minimumAction (cost (counts 3 7)) 0 [1, 2] = 1 ∧
      erasedLoss cost 0 [1, 2] rows = 40 ∧ observedLoss cost 0 [1, 2] rows = 38 := by decide

end Examples

#print axioms policy_le_observed
#print axioms erased_eq_observed_iff
#print axioms coarsened_le_fine
#print axioms coarsened_eq_fine_iff
#print axioms observedLoss_le_policy
#print axioms observedLoss_le_erasedLoss
#print axioms observedLoss_eq_fixedLoss_iff
#print axioms observedLoss_eq_erasedLoss_iff
#print axioms fineLoss_le_coarsenedLoss
#print axioms fineLoss_eq_coarsenedLoss_iff
#print axioms zeroOne_observedLoss_add_observedCorrect
#print axioms zeroOne_erasedLoss_add_erasedCorrect
#print axioms zeroOne_loss_reduction_eq_correct_gain
#print axioms zeroOne_common_action_iff

end FEP.FiniteMAP
