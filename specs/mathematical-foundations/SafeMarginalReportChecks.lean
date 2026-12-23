import SafeMarginalReport

/-! One report with nominal chance `3/4` of true and marginal contamination. -/

open FEP FEP.SafeReport FEP.SafeMarginalReport
namespace SafeMarginalReportChecks
noncomputable section

def source : Bool → Unit → ℝ := fun x _ => if x then 3 / 4 else 1 / 4

def baseline : Unit → Bool := fun _ => false

theorem worked :
    FEP.SafeMarginalReport.upside source baseline (1 / 4) = 1 / 8 ∧
      saving (marginal source (1 / 4) (baselineLaw baseline)) baseline
          (FiniteKernel.deterministic (switchRule source baseline (1 / 4))) =
        1 / 8 := by
  have hsw : switchRule source baseline (1 / 4) = fun _ => true := by
    funext y
    simp [switchRule, margin, edge, source, baseline]
    norm_num
  constructor
  · norm_num [FEP.SafeMarginalReport.upside, balance, edge, margin, source, baseline]
  · have h := saving_marginal_attack source baseline
      (FiniteKernel.deterministic (switchRule source baseline (1 / 4))) (1 / 4)
    rw [h, hsw]
    norm_num [saving_eq, rate, edge, penalty, margin, switchRule, source, baseline,
      FiniteKernel.deterministic]

end
end SafeMarginalReportChecks

#print axioms FEP.SafeMarginalReport.saving_marginal
#print axioms FEP.SafeMarginalReport.saving_marginal_attack
#print axioms FEP.SafeMarginalReport.saving_marginal_lower
#print axioms FEP.SafeMarginalReport.protects_iff
#print axioms FEP.SafeMarginalReport.guarantee_eq
#print axioms FEP.SafeMarginalReport.guarantee_le_upside
#print axioms FEP.SafeMarginalReport.switch_rate
#print axioms FEP.SafeMarginalReport.switch_guarantee
#print axioms FEP.SafeMarginalReport.maximin
#print axioms SafeMarginalReportChecks.worked
