import ActionTrace

/-!
# Robust backward induction with observation-dependent decisions

The reference planner and the perturbed planner can have different belief
spaces. The same observation may lead to different beliefs. A relation
need only match children reached with positive perturbed probability.
Each endpoint of the interval optimizes separately at each child.
-/

namespace FilterActions.Planning

open FEP FEP.ControlledMarkov FEP.FiniteMarkovDynamics FEP.VariationalDuality Finset

variable {B C A Y : Type*} [Fintype B] [Fintype C] [Fintype A] [Fintype Y] [Nonempty A]

/-- The action has n additional decisions after it. -/
noncomputable def Q (M : SophisticatedEFEModel B A Y) (n : ℕ) (b : B) (a : A) : ℝ :=
  M.stageEFE n b a +
    expectation (M.observationLaw b a) (fun y ↦ sophisticatedEFEValue M n (M.update b a y))

theorem optimal (M : SophisticatedEFEModel B A Y) (n : ℕ) (b : B) (a : A) :
    Q M n b (sophisticatedEFEAction M n b) ≤ Q M n b a :=
  sophisticatedEFEAction_le M n b a

theorem attained (M : SophisticatedEFEModel B A Y) (n : ℕ) (b : B) :
    sophisticatedEFEValue M (n+1) b = Q M n b (sophisticatedEFEAction M n b) :=
  sophisticatedEFEValue_succ M n b

theorem strict_choice (M : SophisticatedEFEModel B A Y) (n : ℕ) (b : B) (a : A)
    (h : ∀ r, r ≠ a → Q M n b a < Q M n b r) :
    sophisticatedEFEAction M n b = a := by
  by_contra hne
  exact (not_lt_of_ge (optimal M n b a)) (h _ hne)

variable (M : SophisticatedEFEModel B A Y) (N : SophisticatedEFEModel C A Y)

/-- Signed change with the reference continuation held fixed. This is
available from stage data and the reference solution alone. -/
noncomputable def drift (n : ℕ) (b : B) (c : C) (a : A) : ℝ :=
  N.stageEFE n c a - M.stageEFE n b a +
    (expectation (N.observationLaw c a) (fun y ↦ sophisticatedEFEValue M n (M.update b a y)) -
     expectation (M.observationLaw b a) (fun y ↦ sophisticatedEFEValue M n (M.update b a y)))

/-- An alternative to computing the signed drift exactly. A common shift
of all reference continuations costs nothing in the TV penalty. -/
theorem drift_bounds (n : ℕ) (b : B) (c : C) (a : A) {l u lo hi : ℝ}
    (hs : N.stageEFE n c a - M.stageEFE n b a ∈ Set.Icc l u)
    (hv : ∀ y, sophisticatedEFEValue M n (M.update b a y) ∈ Set.Icc lo hi) :
    let charge := (hi - lo) * totalVariation (M.observationLaw b a) (N.observationLaw c a)
    drift M N n b c a ∈ Set.Icc (l - charge) (u + charge) := by
  have h := abs_le.mp (PolicyMargins.score_bound (M.observationLaw b a)
    (N.observationLaw c a) _ hv)
  unfold drift
  constructor <;> linarith [hs.1, hs.2, h.1, h.2]

abbrev Offset (B C A : Type*) := ℕ → B → C → A → ℝ

/-- Pass the previous endpoint's deviation through the new observation law. -/
noncomputable def backup (δ : Offset B C A) (n : ℕ) (W : B → C → ℝ)
    (b : B) (c : C) (a : A) : ℝ :=
  Q M n b a + δ n b c a + expectation (N.observationLaw c a) (fun y ↦
    W (M.update b a y) (N.update c a y) - sophisticatedEFEValue M n (M.update b a y))

noncomputable def envelope (δ : Offset B C A) : ℕ → B → C → ℝ
  | 0, _, _ => 0
  | n+1, b, c =>
    let f := backup M N δ n (envelope δ n) b c
    f (finiteArgmin f)

noncomputable def endpoint (δ : Offset B C A) (n : ℕ) :=
  backup M N δ n (envelope M N δ n)

theorem exact_backup (n : ℕ) (b : B) (c : C) (a : A) :
    backup M N (drift M N) n (fun _ ↦ sophisticatedEFEValue N n) b c a =
      Q N n c a := by
  simp only [backup, drift, Q, expectation, mul_sub, sum_sub_distrib]
  ring

theorem backup_mono (n : ℕ) (b : B) (c : C) (a : A)
    {δ ε : Offset B C A} {W U : B → C → ℝ}
    (h : δ n b c a ≤ ε n b c a)
    (child : ∀ y, 0 < N.observationLaw c a y →
      W (M.update b a y) (N.update c a y) ≤ U (M.update b a y) (N.update c a y)) :
    backup M N δ n W b c a ≤ backup M N ε n U b c a := by
  apply add_le_add (add_le_add_right h _)
  apply sum_le_sum
  intro y _
  rcases (N.observationLaw c a).nonneg y |>.eq_or_lt with hz | hz
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (child y hz) _) hz.le

/-- A local proof obligation at each matched node. The bound does not
involve the perturbed value function or the perturbed optimizer. -/
structure Comparison (R : ℕ → B → C → Prop) (l u : Offset B C A) : Prop where
  close : ∀ n b c, R (n+1) b c → ∀ a y, 0 < N.observationLaw c a y →
    R n (M.update b a y) (N.update c a y)
  localBounds : ∀ n b c, R (n+1) b c → ∀ a,
    drift M N n b c a ∈ Set.Icc (l n b c a) (u n b c a)

variable {M N} {R : ℕ → B → C → Prop} {l u : Offset B C A}

theorem step_bounds (h : Comparison M N R l u) (n : ℕ) (b : B) (c : C)
    (rel : R (n+1) b c)
    (ih : ∀ x z, R n x z → sophisticatedEFEValue N n z ∈
      Set.Icc (envelope M N l n x z) (envelope M N u n x z)) (a : A) :
    Q N n c a ∈ Set.Icc (endpoint M N l n b c a) (endpoint M N u n b c a) := by
  have ht := h.localBounds n b c rel a
  rw [← exact_backup M N n b c a]
  constructor
  · exact backup_mono M N n b c a ht.1 fun y hy ↦ (ih _ _ (h.close n b c rel a y hy)).1
  · exact backup_mono M N n b c a ht.2 fun y hy ↦ (ih _ _ (h.close n b c rel a y hy)).2

theorem value_bounds (h : Comparison M N R l u) (n : ℕ) (b : B) (c : C)
    (rel : R n b c) :
    sophisticatedEFEValue N n c ∈ Set.Icc (envelope M N l n b c) (envelope M N u n b c) := by
  induction n generalizing b c with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    have ht := step_bounds h n b c rel ih
    rw [attained]
    constructor
    · exact (finiteArgmin_le (endpoint M N l n b c) _).trans (ht _).1
    · exact (optimal N n c _).trans (ht (finiteArgmin (endpoint M N u n b c))).2

theorem action_bounds (h : Comparison M N R l u) (n : ℕ) (b : B) (c : C)
    (rel : R (n+1) b c) (a : A) :
    Q N n c a ∈ Set.Icc (endpoint M N l n b c a) (endpoint M N u n b c a) :=
  step_bounds h n b c rel (value_bounds h n) a

/-- No assumption of common future decisions is required. -/
theorem certify (h : Comparison M N R l u) (n : ℕ) (b : B) (c : C)
    (rel : R (n+1) b c) (a : A)
    (sep : ∀ r, r ≠ a → endpoint M N u n b c a < endpoint M N l n b c r) :
    sophisticatedEFEAction N n c = a := by
  apply strict_choice
  intro r hr
  have ht := action_bounds h n b c rel
  exact lt_of_le_of_lt (ht a).2 ((sep r hr).trans_le (ht r).1)

/-- Excess loss for forcing a first decision and then replanning. -/
theorem regret (h : Comparison M N R l u) (n : ℕ) (b : B) (c : C)
    (rel : R (n+1) b c) (a : A) :
    Q N n c a - sophisticatedEFEValue N (n+1) c ∈
      Set.Icc 0 (endpoint M N u n b c a - envelope M N l (n+1) b c) := by
  constructor
  · rw [attained]
    exact sub_nonneg.mpr (optimal N n c a)
  exact sub_le_sub (action_bounds h n b c rel a).2 (value_bounds h _ b c rel).1

/-- Exclude a rival whose best case exceeds the
upper envelope. This still works if the winner is ambiguous. -/
theorem exclude (h : Comparison M N R l u) (n : ℕ) (b : B) (c : C)
    (rel : R (n+1) b c) (a : A)
    (sep : envelope M N u (n+1) b c < endpoint M N l n b c a) :
    sophisticatedEFEAction N n c ≠ a := by
  have hv := (value_bounds h _ b c rel).2
  rw [attained] at hv
  intro ha
  rw [ha] at hv
  exact (not_lt_of_ge (action_bounds h n b c rel a).1) (hv.trans_lt sep)

/-- At exact local drift there is no relaxation, even if the two
belief spaces bear no relation beyond the common observation alphabet. -/
theorem exact_envelope (M : SophisticatedEFEModel B A Y) (N : SophisticatedEFEModel C A Y)
    (n : ℕ) (b : B) (c : C) :
    envelope M N (drift M N) n b c = sophisticatedEFEValue N n c := by
  have h : Comparison M N (fun _ _ _ ↦ True) (drift M N) (drift M N) :=
    ⟨fun _ _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hv := value_bounds h n b c trivial
  exact le_antisymm hv.1 hv.2

namespace Sensing

/-!
A static hidden bit has prior probability 1/3 of true. A guess costs its
error probability and reveals nothing. Buying the bit costs k in place of
guessing this period. The remaining guesses can then be correct. Both the
belief and action use none for the unresolved belief and the purchase,
respectively. This model supplies a decision cost to the stageEFE field.
-/

noncomputable def prior : FiniteLaw Bool where
  mass y := if y then 1 / 3 else 2 / 3
  nonneg y := by cases y <;> norm_num
  sum_one := by norm_num

noncomputable def model (k : ℝ) : SophisticatedEFEModel (Option Bool) (Option Bool) Bool where
  observationLaw b a := match a, b with
    | none, none => prior
    | none, some z => FiniteLaw.pointMass z
    | some _, _ => FiniteLaw.pointMass false
  update b a y := if a.isNone then some y else b
  stageEFE _ b a := match a, b with
    | none, _ => k
    | some z, none => if z then 2 / 3 else 1 / 3
    | some z, some t => if z = t then 0 else 1

variable (k : ℝ)

theorem paid (n : ℕ) (b : Option Bool)
    (h : ∀ z, sophisticatedEFEValue (model k) n (some z) = 0) :
    Q (model k) n b none = k := by
  unfold Q expectation; cases b <;> simp [model] at h ⊢ <;> simp [h]

theorem guess (n : ℕ) (b : Option Bool) (z : Bool) :
    Q (model k) n b (some z) = (model k).stageEFE n b (some z) +
      sophisticatedEFEValue (model k) n b := by
  simp only [Q, expectation, model, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
    ← sum_mul, FiniteLaw.sum_one, one_mul]

theorem known (hk : 0 ≤ k) (n : ℕ) (z : Bool) :
    sophisticatedEFEValue (model k) n (some z) = 0 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have hz (b : Bool) : Q (model k) n (some z) (some b) = if b = z then 0 else 1 := by
      rw [guess, ih, add_zero]
      rfl
    apply le_antisymm
    · rw [attained]
      exact (optimal _ _ _ (some z)).trans (by simp [hz])
    · rw [attained]
      cases sophisticatedEFEAction (model k) n (some z) with
      | none => rwa [paid k n _ ih]
      | some b => rw [hz]; split <;> norm_num

theorem unknown (hk : 0 ≤ k) (n : ℕ) :
    sophisticatedEFEValue (model k) n none = min ((n : ℝ) / 3) k := by
  induction n with
  | zero => simp [sophisticatedEFEValue, hk]
  | succ n ih =>
    have hf : Q (model k) n none (some false) = 1 / 3 + min ((n : ℝ) / 3) k := by
      rw [guess, ih]; rfl
    have ht : Q (model k) n none (some true) = 2 / 3 + min ((n : ℝ) / 3) k := by
      rw [guess, ih]; rfl
    have hu := paid k n none (known k hk n)
    rw [attained, Nat.cast_succ]
    apply le_antisymm
    · apply le_min
      · refine (optimal _ _ _ (some false)).trans ?_
        rw [hf]
        linarith [min_le_left ((n : ℝ) / 3) k]
      exact (optimal _ _ _ none).trans hu.le
    · have h : min (((n : ℝ) + 1) / 3) k ≤ 1 / 3 + min ((n : ℝ) / 3) k := by
        rw [add_min]
        exact le_min ((min_le_left _ _).trans (by linarith))
          ((min_le_right _ _).trans (by linarith))
      cases sophisticatedEFEAction (model k) n none with
      | none => rw [hu]; exact min_le_right _ _
      | some b => cases b <;> linarith

/-- The purchase threshold is strict, with no convention about ties. -/
theorem buy (hk : 0 ≤ k) (n : ℕ) (h : k < ((n : ℝ) + 1) / 3) :
    sophisticatedEFEAction (model k) n none = none := by
  apply strict_choice
  intro r hr
  cases r with
  | none => exact (hr rfl).elim
  | some b =>
    rw [paid k n _ (known k hk n), guess, unknown k hk]
    change k < (if b then 2 / 3 else 1 / 3) + _
    rw [add_min]
    split <;> apply lt_min <;> linarith

theorem wait (hk : 0 ≤ k) (n : ℕ) (h : ((n : ℝ) + 1) / 3 < k) :
    sophisticatedEFEAction (model k) n none = some false := by
  apply strict_choice
  intro r hr
  rw [guess, unknown k hk]
  change 1 / 3 + min ((n : ℝ) / 3) k < _
  cases r with
  | none =>
    rw [paid k n _ (known k hk n)]
    linarith [min_le_left ((n : ℝ) / 3) k]
  | some b =>
    cases b with
    | false => exact (hr rfl).elim
    | true =>
      rw [guess, unknown k hk]
      change _ < 2 / 3 + _
      linarith

theorem tie (hk : 0 ≤ k) (n : ℕ) (h : ((n : ℝ) + 1) / 3 = k) :
    Q (model k) n none none = sophisticatedEFEValue (model k) (n+1) none ∧
    Q (model k) n none (some false) = sophisticatedEFEValue (model k) (n+1) none := by
  rw [paid k n _ (known k hk n), guess, unknown k hk, unknown k hk, Nat.cast_succ,
    h, min_self, min_eq_left (by linarith : (n : ℝ) / 3 ≤ k)]
  change k = k ∧ 1 / 3 + _ = k
  exact ⟨rfl, by linarith⟩

/-- Buying a report makes the next optimal action depend on the report. -/
theorem follow_report (hk : 0 < k) (n : ℕ) (y : Bool) :
    sophisticatedEFEAction (model k) n ((model k).update none none y) = some y := by
  change sophisticatedEFEAction (model k) n (some y) = some y
  apply strict_choice
  intro r hr
  rw [guess, known k hk.le, add_zero]
  change (if y = y then (0 : ℝ) else 1) < _
  rw [ite_eq_left rfl]
  cases r with
  | none => rwa [paid k n _ (known k hk.le n)]
  | some z =>
    rw [guess, known k hk.le, add_zero]
    change 0 < if z = y then (0 : ℝ) else 1
    rw [ite_eq_right (fun h ↦ hr (congrArg some h))]
    exact zero_lt_one

end Sensing

end FilterActions.Planning
