import SelectiveReport

/-! An unbalanced offer, a fractional budget at the tie and an unreachable prefix. -/

open FEP FEP.DecisionRisk FEP.JointRiskMargins FEP.SelectiveReport

namespace SelectiveReportChecks
noncomputable section

def loss (x u : Bool) : ℝ := if x = u then 0 else 1

/-- One third of the time, the paid coordinate reveals the state.
Otherwise it is constant. The free coordinate identifies the case. -/
def offer : FiniteKernel Bool (Bool × Bool) where
  mass x yz := if yz.1 then (if yz.2 = x then 1 / 3 else 0) else (if yz.2 then 0 else 2 / 3)
  nonneg x yz := by split <;> split <;> norm_num
  sum_one x := by cases x <;> norm_num [Fintype.sum_prod_type]

theorem mixed (c : ℝ) :
    surplus loss boolFairLaw offer c true = 1 / 6 - c * (1 / 3) ∧
    surplus loss boolFairLaw offer c false = -(c * (2 / 3)) := by
  norm_num [surplus_eq, opposed, gap_eq, first, offer, loss, boolFairLaw, max_def, min_def]

theorem strict_gap :
    min (observedRisk loss boolFairLaw (first offer))
        (observedRisk loss boolFairLaw offer + 1 / 4) -
      optimum loss boolFairLaw offer (1 / 4) = 1 / 12 := by
  rw [fixed_gap]
  norm_num [opposed, (mixed _).1, (mixed _).2, max_def, min_def]

def half : FiniteKernel Bool Bool where
  mass y b := if y then 1 / 2 else if b then 0 else 1
  nonneg y b := by cases y <;> cases b <;> norm_num
  sum_one y := by cases y <;> norm_num

theorem fractional_budget :
    IsLeast (cost loss boolFairLaw offer 0 '' {q | usage boolFairLaw offer q ≤ 1 / 6})
      (5 / 12) := by
  have h : cost loss boolFairLaw offer (1 / 2) half = optimum loss boolFairLaw offer (1 / 2) := by
    rw [optimal_iff]
    intro y
    cases y <;> norm_num [(mixed _).1, (mixed _).2, half]
  have cert := budget_minimum _ _ _ _ _ (by norm_num) h
  rw [← h, cost_affine _ _ _ (1 / 2), add_sub_cancel_right] at cert
  have hu : usage boolFairLaw offer half = 1 / 6 := by
    norm_num [usage, first, boolFairLaw, offer, half]
  have hv : cost loss boolFairLaw offer 0 half = 5 / 12 := by
    norm_num [cost, half, stop, buy, jointRisk, FiniteKernel.joint, first, offer,
      loss, boolFairLaw, min_def]
  rwa [hu, hv] at cert

theorem unreachable (c : ℝ) :
    surplus loss boolFairLaw (FiniteKernel.deterministic fun x => (true, x)) c false = 0 :=
  surplus_null _ _ _ _ _ (by simp [first, FiniteKernel.deterministic])

end
end SelectiveReportChecks

#print axioms FEP.SelectiveReport.first_jointRisk
#print axioms FEP.SelectiveReport.surplus_eq
#print axioms FEP.SelectiveReport.worth_price_iff
#print axioms FEP.SelectiveReport.surplus_null
#print axioms FEP.SelectiveReport.saving_eq
#print axioms FEP.SelectiveReport.fixed_gap
#print axioms FEP.SelectiveReport.strict_advantage_iff
#print axioms FEP.SelectiveReport.regret_eq
#print axioms FEP.SelectiveReport.optimal_iff
#print axioms FEP.SelectiveReport.minimum
#print axioms FEP.SelectiveReport.cost_affine
#print axioms FEP.SelectiveReport.usage_antitone
#print axioms FEP.SelectiveReport.budget_minimum
#print axioms SelectiveReportChecks.mixed
#print axioms SelectiveReportChecks.strict_gap
#print axioms SelectiveReportChecks.fractional_budget
#print axioms SelectiveReportChecks.unreachable
