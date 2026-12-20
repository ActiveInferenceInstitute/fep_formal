import DiscountedControl

/-!
# Full memory with complete physical reset

At each round the baseline chooses false. Its replacement independently
chooses false with probability ρ. The loss records whether all actions
were false. Even complete resets of the hidden state do not erase this loss.
-/

namespace FEP.DiscountedControl.Memory
open AdaptiveRecovery PolicyTrees Replanning MixtureRecovery DecisionSufficiency
noncomputable section

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
variable {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)

def stay (_ : History Bool Y) : FiniteLaw Bool := FiniteLaw.pointMass false

def resample (hr : ρ ∈ Set.Icc (0 : ℝ) 1) (_ : History Bool Y) : FiniteLaw Bool where
  mass a := if a then 1 - ρ else ρ
  nonneg a := by cases a <;> simp [hr.1, hr.2]
  sum_one := by simp

def alive : History Bool Y → ℝ
  | [] => 1
  | (a,_)::h => if a then 0 else alive h

omit [Fintype Y] in
theorem alive_range (h : History Bool Y) : alive h ∈ Set.Icc (0 : ℝ) 1 := by
  induction h with
  | nil => simp [alive]
  | cons x h ih =>
    rcases x with ⟨a,y⟩
    cases a <;> simp [alive, ih]

private theorem mean_const {X : Type*} [Fintype X] (p : FiniteLaw X) (x : ℝ) :
    mean p (fun _ => x) = x := by
  rw [mean, ← Finset.sum_mul, p.sum_one, one_mul]

variable (T : Bool → FiniteKernel S S) (K : Bool → FiniteKernel S Y)
  (G : Bool → FiniteKernel Y Z)

theorem survival (sim : Bool) (n : ℕ) (h : History Bool Y) (p : FiniteLaw S) (x : S) :
    rollout T K G stay (resample hρ) (fun h _ => alive h) sim n h p x =
      (if sim then ρ else 1) ^ n * alive h := by
  induction n generalizing h p x with
  | zero => simp [rollout]
  | succ n ih =>
    rw [rollout]
    simp only [ih, alive, mean_const]
    cases sim <;> simp [mean, stay, resample, FiniteLaw.pointMass]
    ring

theorem memory_gap {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (p : FiniteLaw S) :
    (1 - β) * gap T K G stay (resample hρ) (fun _ h _ => alive h) [] p β =
      β * (1 - ρ) / (1 - β * ρ) := by
  have eq (sim : Bool) : stage T K G stay (resample hρ) (fun _ h _ => alive h) [] p sim =
      (fun n : ℕ => (if sim then ρ else 1) ^ n) := by
    funext n
    simp only [stage, mean, survival, alive, mul_one, ← Finset.sum_mul, p.sum_one, one_mul]
  rw [gap, eq, eq, ← geometric_gap hβ hρ]
  have hg := summable_geometric_of_lt_one hβ.1 hβ.2
  have hg' := summable_geometric_of_lt_one (mul_nonneg hβ.1 hρ.1)
    (lt_of_le_of_lt (mul_le_of_le_one_right hβ.1 hρ.2) hβ.2)
  simp only [value, Bool.false_eq_true, ↓reduceIte, one_pow, mul_one, mul_sub,
    ← mul_pow, hg.tsum_sub hg']

def reset (_ : Bool) : FiniteKernel Bool Bool :=
  FiniteKernel.deterministic (fun _ => false)

def silent (_ : Bool) : FiniteKernel Bool Unit :=
  FiniteKernel.deterministic (fun _ => ())

def copy (_ : Bool) : FiniteKernel Unit Unit := FiniteKernel.identity

theorem reset_region : Region reset silent copy stay (resample hρ) (fun _ _ => True) ρ 0 := by
  have z (q : FiniteLaw Bool) (a : Bool) : charge q (silent a) (copy a) = 0 := by
    unfold charge
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    have he := residual_centered q (silent a) (copy a) x y
    have hd := deviation_eq q (silent a) (copy a) x y
    simp only [Fintype.sum_unique] at he hd
    rw [he, abs_zero] at hd
    linarith
  constructor
  · intro h p _
    simp [overlap, stay, FiniteLaw.pointMass, resample,
      min_eq_left (sub_nonneg.mpr hρ.2), min_eq_right hρ.2]
  · intro h p _
    simp [z]
  · intros
    trivial

theorem after_reset (f : Bool → ℝ) (sim : Bool) (n : ℕ) (h : History Bool Unit)
    (p : FiniteLaw Bool) (x : Bool) :
    rollout reset silent copy stay (resample hρ) (fun _ => f) sim (n+1) h p x = f false := by
  induction n generalizing h p x with
  | zero =>
    rw [rollout]
    simp only [rollout, mean_const]
    have step (a : Bool) : mean ((reset a).row x) f = f false := by
      simp [mean, reset, FiniteKernel.deterministic, FiniteKernel.row]
    simp only [step, mean_const]
  | succ n ih =>
    rw [rollout]
    simp only [ih, mean_const]

/-- Every time-varying state-only loss has zero discounted discrepancy. -/
theorem reset_gap (f : ℕ → Bool → ℝ) (β : ℝ) (p : FiniteLaw Bool) :
    gap reset silent copy stay (resample hρ) (fun n _ => f n) [] p β = 0 := by
  unfold gap
  apply sub_eq_zero.mpr
  apply congrArg (value β)
  funext n
  cases n with
  | zero => rfl
  | succ n => simp only [stage, mean, after_reset]

/-- The same model attains the zero-charge bound for the full history. -/
theorem sharp_reset {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (p : FiniteLaw Bool) :
    (1 - β) * |gap reset silent copy stay (resample hρ) (fun _ h _ => alive h) [] p β| =
      β * (1 - ρ) / (1 - β * ρ) := by
  have hh : 0 ≤ 1 - β * ρ :=
    sub_nonneg.mpr ((mul_le_of_le_one_right hβ.1 hρ.2).trans hβ.2.le)
  rw [← abs_of_nonneg (sub_nonneg.mpr hβ.2.le), ← abs_mul,
    memory_gap hρ reset silent copy hβ p]
  exact abs_of_nonneg (div_nonneg (mul_nonneg hβ.1 (sub_nonneg.mpr hρ.2)) hh)

end
end FEP.DiscountedControl.Memory

#print axioms FEP.DiscountedControl.summable
#print axioms FEP.DiscountedControl.tail_bound
#print axioms FEP.DiscountedControl.gap_tail
#print axioms FEP.DiscountedControl.value_gap
#print axioms FEP.DiscountedControl.stage_range
#print axioms FEP.DiscountedControl.budgets_range
#print axioms FEP.DiscountedControl.discounted_bound
#print axioms FEP.DiscountedControl.truncation
#print axioms FEP.DiscountedControl.envelope_range
#print axioms FEP.DiscountedControl.envelope_zero
#print axioms FEP.DiscountedControl.geometric_gap
#print axioms FEP.DiscountedControl.envelope_value
#print axioms FEP.DiscountedControl.bound_le_envelope
#print axioms FEP.DiscountedControl.uniform_discounted_bound

#print axioms FEP.DiscountedControl.Memory.alive_range
#print axioms FEP.DiscountedControl.Memory.survival
#print axioms FEP.DiscountedControl.Memory.memory_gap
#print axioms FEP.DiscountedControl.Memory.reset_region
#print axioms FEP.DiscountedControl.Memory.after_reset
#print axioms FEP.DiscountedControl.Memory.reset_gap
#print axioms FEP.DiscountedControl.Memory.sharp_reset
