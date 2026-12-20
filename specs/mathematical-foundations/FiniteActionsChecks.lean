import FiniteActions

/-! A three-action example in which every pair admits a common minimizer. -/

open FEP FEP.FiniteActions
namespace FiniteActionsChecks
noncomputable section

def prior : FiniteLaw (Fin 3) where
  mass _ := 1 / 3
  nonneg _ := by norm_num
  sum_one := by norm_num

def reveal : FiniteKernel (Fin 3) (Fin 3) := FiniteKernel.identity

def erase : FiniteKernel (Fin 3) Unit := FiniteKernel.deterministic (fun _ => ())

/-- Avoid selecting the state. Exactly two actions tie at each report. -/
def loss (x a : Fin 3) : ℝ := if x = a then 1 else 0

private theorem row (y a : Fin 3) :
    jointRisk loss prior reveal y a = if y = a then 1 / 3 else 0 := by
  simp [jointRisk, FiniteKernel.joint, reveal, FiniteKernel.identity,
    FiniteKernel.deterministic, prior, loss]

private theorem optimal (y a : Fin 3) (h : a ≠ y) :
    ∀ b, jointRisk loss prior reveal y a ≤ jointRisk loss prior reveal y b := by
  intro b
  rw [row, row, ite_eq_right h.symm]
  split <;> norm_num

/-- Pairwise compatibility. -/
example (i j : Fin 3) : ∃ a, (∀ b, jointRisk loss prior reveal i a ≤
      jointRisk loss prior reveal i b) ∧
    (∀ b, jointRisk loss prior reveal j a ≤ jointRisk loss prior reveal j b) := by
  have h : ∀ u v : Fin 3, ∃ a : Fin 3, a ≠ u ∧ a ≠ v := by decide
  obtain ⟨a, hi, hj⟩ := h i j
  exact ⟨a, optimal i a hi, optimal j a hj⟩

/-- There is no common minimizer for the triple. -/
example : value loss prior reveal ≠ value loss prior (erase.comp reveal) := by
  intro he
  obtain ⟨a, ha⟩ := (garbling_preserves_iff loss prior reveal erase).mp he ()
  obtain ⟨b, hb⟩ := exists_ne a
  have h := ha a (by simp [erase, FiniteKernel.deterministic]) b
  norm_num [row, hb.symm] at h

/-- The exact cost of erasing all reports is one third. -/
example : value loss prior reveal - value loss prior (erase.comp reveal) = 1 / 3 := by
  have hmin (y : Fin 3) : best (jointRisk loss prior reveal y) = 0 := by
    obtain ⟨a, ha⟩ := exists_ne y
    have h := (regret_zero_iff loss prior reveal y a).mpr (optimal y a ha)
    rw [regret, sub_eq_zero, row, ite_eq_right ha.symm] at h
    exact h.symm
  have hr (a : Fin 3) : routedRegret loss prior reveal erase () a = 1 / 3 := by
    simp [routedRegret, regret, hmin, row, erase, FiniteKernel.deterministic]
  rw [garbling_loss_eq, Fintype.sum_unique]
  obtain ⟨a, h⟩ := best_attained (routedRegret loss prior reveal erase ())
  exact h.trans (hr a)

/-- A randomized optimum splits its mass between both safe actions. -/
def avoid : FiniteKernel (Fin 3) (Fin 3) where
  mass y a := if y = a then 0 else 1 / 2
  nonneg y a := by split <;> norm_num
  sum_one y := by fin_cases y <;> norm_num [Fin.sum_univ_succ]

example : ruleRisk loss prior reveal avoid = observedRisk loss prior reveal := by
  rw [ruleRisk_eq_iff]
  intro y a h
  apply optimal
  intro he
  simp [avoid, he] at h

example (a : Fin 3) :
    jointRisk loss prior (FiniteKernel.deterministic fun _ => false) true a = 0 :=
  jointRisk_null _ _ _ _ (by simp [FiniteKernel.deterministic]) _

example {X Y : Type*} [Fintype X] [Fintype Y] (L : X → Bool → ℝ) (p : FiniteLaw X)
    (K : FiniteKernel X Y) :
    value L p K = JointRiskMargins.opposed (JointRiskMargins.gap L p K) := by
  rw [binary_value_eq, JointRiskMargins.value_eq]

open FEP.DecisionRisk

def mismatch (x a : Bool) : ℝ := if x = a then 0 else 1

/-- A fair bit and zero-one loss attain the range bound. -/
example :
    value mismatch boolFairLaw FiniteKernel.identity - value mismatch boolFairLaw eraseBit =
        (∑ x, ((1 - 0 : ℝ) / 2) *
          ∑ y, |boolFairLaw x * (FiniteKernel.identity x y - eraseBit x y)|) ∧
    value mismatch boolFairLaw FiniteKernel.identity - value mismatch boolFairLaw eraseBit =
        1 / 2 := by
  norm_num [binary_value_eq, JointRiskMargins.value_eq, JointRiskMargins.opposed,
    JointRiskMargins.gap_eq, mismatch, boolFairLaw, FiniteKernel.identity, eraseBit,
    FiniteKernel.deterministic, max_def, min_def]

end
end FiniteActionsChecks

#print axioms best_le
#print axioms best_attained
#print axioms jointRisk_null
#print axioms regret_nonneg
#print axioms regret_zero_iff
#print axioms ruleRisk_excess
#print axioms ruleRisk_eq_iff
#print axioms observedRisk_minimum
#print axioms sum_jointRisk
#print axioms value_eq
#print axioms value_nonneg
#print axioms worth_price_iff
#print axioms jointRisk_comp
#print axioms routedRegret_nonneg
#print axioms garbling_loss_eq
#print axioms value_comp_le
#print axioms garbling_preserves_iff
#print axioms value_congr
#print axioms value_sub_le_of_range
#print axioms value_eq_of_recovery
#print axioms binary_value_eq
