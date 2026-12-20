import JointRiskMargins

/-! Exact examples for asymmetric reports, ties, garbling and the fair binary case. -/

open FEP FEP.JointRiskMargins FEP.DecisionRisk
namespace JointRiskMarginsChecks
noncomputable section

def prior : FiniteLaw Bool where
  mass s := if s then 1 / 3 else 2 / 3
  nonneg s := by cases s <;> norm_num
  sum_one := by norm_num

def reading : FiniteKernel Bool Bool where
  mass s y := if s then (if y then 3 / 4 else 1 / 4) else (if y then 1 / 8 else 7 / 8)
  nonneg s y := by cases s <;> cases y <;> norm_num
  sum_one s := by cases s <;> norm_num

def loss (s u : Bool) : ℝ := if s = u then 0 else 1

example : gap loss prior reading true = -1 / 6 ∧ gap loss prior reading false = 1 / 2 := by
  norm_num [gap_eq, loss, reading, prior]

example : value loss prior reading = 1 / 6 := by
  norm_num [value_eq, opposed, gap_eq, loss, reading, prior, max_def, min_def]

example (fee : ℝ) :
    observedRisk loss prior reading + fee < blindRisk loss prior ↔ fee < 1 / 6 := by
  rw [worth_price_iff]
  norm_num [gap_eq, loss, reading, prior, max_def]
  intro h
  linarith

/-- Independent bit flips with probability one eighth destroy half the value. -/
example :
    value loss prior reading -
      value loss prior ((BinaryObservation.sensor (7 / 8) (by constructor <;> norm_num)).comp
        reading) = 1 / 12 := by
  rw [garbling_loss_eq]
  norm_num [opposed, gap_eq, loss, reading, prior, BinaryObservation.sensor, max_def, min_def]

/-- At one quarter, the positive report gives a tie. The other still favors false. -/
example :
    value loss prior ((BinaryObservation.sensor (3 / 4) (by constructor <;> norm_num)).comp
      reading) = 0 := by
  norm_num [value_eq, opposed, gap_eq, loss, reading, prior, BinaryObservation.sensor,
    FiniteKernel.comp, max_def, min_def]

example (table : Bool → Bool → ℝ) (u : Bool) :
    jointRisk table prior (FiniteKernel.deterministic fun _ => false) true u = 0 :=
  jointRisk_null _ _ _ _ (by simp [FiniteKernel.deterministic]) _

example {a b d : ℝ} (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1)
    {table : Bool → Bool → ℝ} (h : BinaryObservation.Gaps table b d) :
    value table boolFairLaw (BinaryObservation.sensor a ha) =
      max 0 ((2 * a - 1) * |d| - |b|) / 2 := by
  rw [symmetric_value_eq, BinaryObservation.value_eq ha h]

end
end JointRiskMarginsChecks

#print axioms opposed_nonneg
#print axioms opposed_pos_iff
#print axioms opposed_zero_iff
#print axioms minimum_gap
#print axioms gap_eq
#print axioms observedRisk_minimum
#print axioms jointRisk_eq
#print axioms jointRisk_null
#print axioms sum_jointRisk
#print axioms value_eq
#print axioms twice_value_eq
#print axioms value_pos_iff
#print axioms value_zero_iff
#print axioms worth_price_iff
#print axioms jointRisk_comp
#print axioms garbling_loss_eq
#print axioms value_comp_le
#print axioms garbling_preserves_iff
#print axioms symmetric_value_eq
