import BinaryObservation

/-! Imported checks of the sign convention, endpoint cases and fee threshold. -/

open FEP.BinaryObservation FEP.DecisionRisk

namespace BinaryObservationChecks

/-- Negative entries and different baselines in the two states. -/
def table : Bool → Bool → ℝ
  | true, true => 7
  | true, false => 10
  | false, true => -3
  | false, false => -4

theorem table_gaps : Gaps table (-1) (-2) := by norm_num [Gaps, table]

example : value table (3 / 4) (by constructor <;> norm_num) = 0 := by
  rw [value_zero_iff _ table_gaps]
  norm_num

example : value table (7 / 8) (by constructor <;> norm_num) = 1 / 4 := by
  rw [value_eq _ table_gaps]
  norm_num

example {c : ℝ} (hc : 0 ≤ c) :
    observedRisk table (7 / 8) (by constructor <;> norm_num) + c < best table boolFairLaw ↔
      c < 1 / 4 := by
  rw [worth_price_iff _ table_gaps hc]
  norm_num
  constructor <;> intro h <;> linarith

example : value table (1 / 2) (by constructor <;> norm_num) = 0 := value_fair table

def mismatch (s u : Bool) : ℝ := if s = u then 0 else 1

example {a : ℝ} (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) :
    value mismatch a ha = (2 * a - 1) / 2 :=
  value_peak ha (d := -1) (by norm_num [Gaps, mismatch]) (by norm_num)

example : observedRisk mismatch 1 (by constructor <;> norm_num) = 0 := by
  norm_num [observedRisk, report_mass, best, risk, belief_mass, mismatch]

end BinaryObservationChecks

#print axioms report_mass
#print axioms belief_mass
#print axioms gaps_exist
#print axioms prior_gap
#print axioms posterior_gaps
#print axioms value_eq
#print axioms worth_price_iff
#print axioms value_pos_iff
#print axioms value_zero_iff
#print axioms value_fair
#print axioms value_le
#print axioms value_peak
#print axioms choose_attains
#print axioms best_le_mixture
#print axioms ruleRisk_eq
#print axioms observedRisk_minimum
