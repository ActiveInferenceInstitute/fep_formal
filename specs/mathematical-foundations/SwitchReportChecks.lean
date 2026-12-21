import SwitchReport

/-! Two uninformative bits whose parity reveals the state.
Turning independent bits into this pair attains the localized transfer bound. -/

open FEP FEP.DecisionRisk FEP.FiniteActions FEP.SwitchReport
open FEP.SelectiveReport (first)
namespace SwitchReportChecks
noncomputable section

def loss (x a : Bool) : ℝ := if x = a then 0 else 1

def parity (r : Bool × Bool) := xor r.1 r.2

def signal : FiniteKernel Bool (Bool × Bool) where
  mass x r := if parity r = x then 1 / 2 else 0
  nonneg _ _ := by split <;> norm_num
  sum_one x := by cases x <;> norm_num [Fintype.sum_prod_type, parity]

def noise : FiniteKernel Bool (Bool × Bool) where
  mass _ _ := 1 / 4
  nonneg _ _ := by norm_num
  sum_one _ := by norm_num [Fintype.sum_prod_type]

def second : FiniteKernel Bool Bool where
  mass x z := ∑ y, signal x (y, z)
  nonneg _ _ := Finset.sum_nonneg fun _ _ => signal.nonneg _ _
  sum_one x := by rw [Finset.sum_comm, ← Fintype.sum_prod_type, signal.sum_one]

theorem marginals (x y : Bool) :
    first signal x y = 1 / 2 ∧ second x y = 1 / 2 := by
  cases x <;> cases y <;> norm_num [first, second, signal, parity]

theorem complementary :
    value loss boolFairLaw (first signal) = 0 ∧
    value loss boolFairLaw second = 0 ∧ value loss boolFairLaw signal = 1 / 2 := by
  simp only [binary_value_eq]
  norm_num [JointRiskMargins.value, JointRiskMargins.observedRisk, JointRiskMargins.blindRisk,
    JointRiskMargins.jointRisk, Fintype.sum_prod_type, FiniteKernel.joint, boolFairLaw,
    first, second, signal, parity, loss, min_def]

theorem increment_eq (K : FiniteKernel Bool (Bool × Bool)) :
    increment loss boolFairLaw K =
      value loss boolFairLaw K - value loss boolFairLaw (first K) := by
  unfold increment value
  ring

theorem optimal :
    Bayes loss boolFairLaw (first noise) (fun _ => false) ∧
      Bayes loss boolFairLaw signal parity := by
  constructor
  · intro y
    apply sub_eq_zero.mp
    apply (regret_zero_iff loss boolFairLaw _ _ _).mpr
    intro a
    cases a <;> norm_num [jointRisk, FiniteKernel.joint, first, noise, boolFairLaw, loss]
  · rintro ⟨y, z⟩
    apply sub_eq_zero.mp
    apply (regret_zero_iff loss boolFairLaw _ _ _).mpr
    intro a
    cases y <;> cases z <;> cases a <;>
      norm_num [jointRisk, FiniteKernel.joint, signal, parity, boolFairLaw, loss]

theorem sharp :
    increment loss boolFairLaw signal - increment loss boolFairLaw noise = 1 / 2 ∧
    disagreement (mass boolFairLaw noise) (mass boolFairLaw signal)
      (liftRule (fun _ => false)) parity = 1 / 2 := by
  constructor
  · rw [increment_eq, increment_eq, complementary.1, complementary.2.2]
    simp only [binary_value_eq]
    norm_num [JointRiskMargins.value, JointRiskMargins.observedRisk, JointRiskMargins.blindRisk,
      JointRiskMargins.jointRisk, Fintype.sum_prod_type, FiniteKernel.joint, boolFairLaw,
      first, noise, loss, min_def]
  · norm_num [disagreement, mass, FiniteKernel.joint, Fintype.sum_prod_type, boolFairLaw,
      noise, signal, parity, liftRule, abs_of_neg]

/-- Reading the deterministic answer backwards makes a paid report harmful. -/
theorem harmful :
    gain loss (mass boolFairLaw signal) (liftRule (fun _ => false))
      (fun y => !(parity y)) = -(1 / 2) := by
  norm_num [gain, mass, FiniteKernel.joint, Fintype.sum_prod_type, boolFairLaw,
    signal, parity, liftRule, loss]

end
end SwitchReportChecks

#print axioms FEP.SwitchReport.gain_eq
#print axioms FEP.SwitchReport.shift
#print axioms FEP.SwitchReport.localized
#print axioms FEP.SwitchReport.transfer
#print axioms FEP.SwitchReport.exists_bayes
#print axioms FEP.SwitchReport.risk_lower
#print axioms FEP.SwitchReport.bayes_risk
#print axioms FEP.SwitchReport.bayes_gain
#print axioms FEP.SwitchReport.gain_positive_iff
#print axioms FEP.SwitchReport.reuse
#print axioms FEP.SwitchReport.lift_risk
#print axioms FEP.SwitchReport.refinement
#print axioms FEP.SwitchReport.increment_nonneg
#print axioms FEP.SwitchReport.sandwich
#print axioms FEP.SwitchReport.value_transfer
#print axioms SwitchReportChecks.marginals
#print axioms SwitchReportChecks.complementary
#print axioms SwitchReportChecks.increment_eq
#print axioms SwitchReportChecks.optimal
#print axioms SwitchReportChecks.sharp
#print axioms SwitchReportChecks.harmful
