import SafeAsymmetricReport

/-! One report with nominal chance `3/4` of true and costs `c01 = 1`, `c10 = 2`. -/

open FEP FEP.SafeReport FEP.SafeAsymmetricReport
namespace SafeAsymmetricReportChecks
noncomputable section

def source : Bool → Unit → ℝ := fun x _ => if x then 3 / 4 else 1 / 4

def baseline : Unit → Bool := fun _ => false

theorem worked :
    avalue source baseline (1 / 4) 1 2 = 11 / 16 ∧
      asaving 1 2 source baseline
          (mKernel (μ := source) (b := baseline) (Y := Unit) 1 2
            (by norm_num) (by norm_num) (m := 1) (by norm_num)) =
        5 / 4 := by
  constructor
  · norm_num [avalue, cand0, cand1, profit, aedge, aloss, source, baseline]
  · rw [asaving_mKernel]
    norm_num [profit, aedge, aloss, source, baseline]

end
end SafeAsymmetricReportChecks

#print axioms FEP.SafeAsymmetricReport.aedge_eq
#print axioms FEP.SafeAsymmetricReport.contrast_aloss
#print axioms FEP.SafeAsymmetricReport.asaving_eq
#print axioms FEP.SafeAsymmetricReport.acost_pos
#print axioms FEP.SafeAsymmetricReport.arate_mem
#print axioms FEP.SafeAsymmetricReport.contrast_ge
#print axioms FEP.SafeAsymmetricReport.lower
#print axioms FEP.SafeAsymmetricReport.attack
#print axioms FEP.SafeAsymmetricReport.aprotects_iff
#print axioms FEP.SafeAsymmetricReport.worst
#print axioms FEP.SafeAsymmetricReport.peak_arate
#print axioms FEP.SafeAsymmetricReport.profit_add
#print axioms FEP.SafeAsymmetricReport.nominal_le
#print axioms FEP.SafeAsymmetricReport.scalar_le
#print axioms FEP.SafeAsymmetricReport.rate_probKernel
#print axioms FEP.SafeAsymmetricReport.tdegree_mem
#print axioms FEP.SafeAsymmetricReport.rate_mKernel
#print axioms FEP.SafeAsymmetricReport.asaving_mKernel
#print axioms FEP.SafeAsymmetricReport.arate_mKernel_le
#print axioms FEP.SafeAsymmetricReport.protects_mKernel
#print axioms FEP.SafeAsymmetricReport.asaving_keep
#print axioms FEP.SafeAsymmetricReport.baseline_protects
#print axioms FEP.SafeAsymmetricReport.protects_cand0
#print axioms FEP.SafeAsymmetricReport.protects_cand1
#print axioms FEP.SafeAsymmetricReport.maximin
#print axioms FEP.SafeAsymmetricReport.aloss_equal
#print axioms FEP.SafeAsymmetricReport.aedge_equal
#print axioms FEP.SafeAsymmetricReport.arate_equal
#print axioms FEP.SafeAsymmetricReport.asaving_equal
#print axioms FEP.SafeAsymmetricReport.worst_equal
#print axioms FEP.SafeAsymmetricReport.profit_equal
#print axioms FEP.SafeAsymmetricReport.avalue_equal
#print axioms SafeAsymmetricReportChecks.worked
