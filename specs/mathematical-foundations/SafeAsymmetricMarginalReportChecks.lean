import SafeAsymmetricMarginalReport

/-!
Two worked examples. The first has one report, asymmetric costs `c01 = 1`,
`c10 = 2`, and marginal budget `t = 1/4`. The second has two reports with
different baseline classes and shows that the worst saving pays the
report-margin-weighted sum rather than a peak over reports.
-/

open FEP
open FEP.SafeReport (rate)
open FEP.SafeAsymmetricReport (aloss aedge acost arate asaving asaving_eq)
open FEP.SafeMarginalReport (margin marginal baselineLaw)
open FEP.SafeAsymmetricMarginalReport
namespace SafeAsymmetricMarginalReportChecks
noncomputable section

def source : Bool → Unit → ℝ := fun x _ => if x then 3 / 4 else 1 / 4

def baseline : Unit → Bool := fun _ => false

theorem worked :
    upside 1 2 source baseline (1 / 4) = 11 / 16 ∧
      switchRule 1 2 source baseline (1 / 4) () = true ∧
      asaving 1 2 (marginal source (1 / 4) (baselineLaw baseline)) baseline
          (FiniteKernel.deterministic (switchRule 1 2 source baseline (1 / 4))) =
        11 / 16 := by
  have hsw : switchRule 1 2 source baseline (1 / 4) = fun _ => true := by
    funext y
    simp [switchRule, margin, acost, aedge, aloss, source, baseline]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · norm_num [upside, balance, aedge, aloss, acost, margin, source, baseline,
      Fintype.sum_bool]
  · rw [hsw]
  · rw [asaving_marginal_attack, hsw]
    norm_num [asaving_eq, apenalty, arate, aedge, aloss, acost, margin, rate, source,
      baseline, FiniteKernel.deterministic, Fintype.sum_bool]

def source2 (x y : Bool) : ℝ :=
  match x, y with
  | false, false => 1 / 4
  | true, false => 1 / 4
  | false, true => 1 / 8
  | true, true => 3 / 8

def baseline2 : Bool → Bool := fun y => y

theorem worked_two :
    upside 1 2 source2 baseline2 (1 / 4) = 1 / 16 ∧
      switchRule 1 2 source2 baseline2 (1 / 4) false = true ∧
      switchRule 1 2 source2 baseline2 (1 / 4) true = true ∧
      apenalty 1 2 source2 baseline2
          (FiniteKernel.deterministic
            (switchRule 1 2 source2 baseline2 (1 / 4))) = 1 / 2 ∧
      arate 1 2 baseline2
          (FiniteKernel.deterministic
            (switchRule 1 2 source2 baseline2 (1 / 4))) false = 1 ∧
      asaving 1 2 (marginal source2 (1 / 4) (baselineLaw baseline2)) baseline2
          (FiniteKernel.deterministic
            (switchRule 1 2 source2 baseline2 (1 / 4))) = 1 / 16 := by
  have hsw : switchRule 1 2 source2 baseline2 (1 / 4) = fun _ => true := by
    funext y
    cases y <;>
      norm_num [switchRule, margin, acost, aedge, aloss, source2, baseline2,
        Fintype.sum_bool]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [upside, balance, aedge, aloss, acost, margin, source2, baseline2,
      Fintype.sum_bool]
  · rw [hsw]
  · rw [hsw]
  · rw [hsw]
    norm_num [apenalty, arate, acost, margin, rate, source2, baseline2,
      FiniteKernel.deterministic]
  · rw [hsw]
    norm_num [arate, acost, rate, baseline2, FiniteKernel.deterministic]
  · rw [asaving_marginal_attack, hsw]
    norm_num [asaving_eq, apenalty, arate, aedge, aloss, acost, margin, rate, source2,
      baseline2, FiniteKernel.deterministic, Fintype.sum_bool]

end
end SafeAsymmetricMarginalReportChecks

#print axioms FEP.SafeAsymmetricMarginalReport.acontrast_ge
#print axioms FEP.SafeAsymmetricMarginalReport.acontrast_pointMass
#print axioms FEP.SafeAsymmetricMarginalReport.aedge_marginal
#print axioms FEP.SafeAsymmetricMarginalReport.asaving_marginal
#print axioms FEP.SafeAsymmetricMarginalReport.asaving_marginal_attack
#print axioms FEP.SafeAsymmetricMarginalReport.asaving_marginal_lower
#print axioms FEP.SafeAsymmetricMarginalReport.protects_iff
#print axioms FEP.SafeAsymmetricMarginalReport.guarantee_eq
#print axioms FEP.SafeAsymmetricMarginalReport.guarantee_le_upside
#print axioms FEP.SafeAsymmetricMarginalReport.switch_rate
#print axioms FEP.SafeAsymmetricMarginalReport.switch_guarantee
#print axioms FEP.SafeAsymmetricMarginalReport.maximin
#print axioms FEP.SafeAsymmetricMarginalReport.balance_zero
#print axioms FEP.SafeAsymmetricMarginalReport.upside_zero
#print axioms FEP.SafeAsymmetricMarginalReport.upside_zero_profit
#print axioms FEP.SafeAsymmetricMarginalReport.upside_zero_avalue
#print axioms FEP.SafeAsymmetricMarginalReport.upside_one
#print axioms FEP.SafeAsymmetricMarginalReport.apenalty_nonneg
#print axioms FEP.SafeAsymmetricMarginalReport.guarantee_one_nonpos
#print axioms FEP.SafeAsymmetricMarginalReport.baseline_protects
#print axioms FEP.SafeAsymmetricMarginalReport.maximin_one
#print axioms FEP.SafeAsymmetricMarginalReport.asaving_equal
#print axioms FEP.SafeAsymmetricMarginalReport.balance_equal
#print axioms FEP.SafeAsymmetricMarginalReport.upside_equal
#print axioms FEP.SafeAsymmetricMarginalReport.maximin_equal
#print axioms FEP.SafeAsymmetricMarginalReport.balance_of_margin_zero
#print axioms FEP.SafeAsymmetricMarginalReport.balance_nonpos_of_aedge_nonpos
#print axioms FEP.SafeAsymmetricMarginalReport.term_zero_of_aedge_nonpos
#print axioms FEP.SafeAsymmetricMarginalReport.switchRule_of_balance_nonpos
#print axioms FEP.SafeAsymmetricMarginalReport.switchRule_of_balance_pos
#print axioms FEP.SafeAsymmetricMarginalReport.switchRule_of_aedge_nonpos
#print axioms FEP.SafeAsymmetricMarginalReport.switchRule_tie
#print axioms SafeAsymmetricMarginalReportChecks.worked
#print axioms SafeAsymmetricMarginalReportChecks.worked_two
