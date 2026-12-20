import SafeReport

/-! Two individually unsafe switches are strictly safe together. -/

open FEP FEP.SafeReport
namespace SafeReportChecks
noncomputable section

def source (x _ : Bool) : ℝ := if x then 3 / 8 else 1 / 8

def baseline (_ : Bool) := false

theorem law : (∀ x y, 0 ≤ source x y) ∧ ∑ x, ∑ y, source x y = 1 := by
  constructor
  · intro x _
    cases x <;> norm_num [source]
  · norm_num [source]

theorem single (y : Bool) :
    ¬protects source baseline
      (FiniteKernel.deterministic (fun z => decide (z = y))) (1 / 4) 0 := by
  have h : (fun z => decide (z = y)) ≠ baseline := by
    intro he
    simpa [baseline] using congrFun he y
  rw [hard_iff source baseline _ _ h (by norm_num), saving_eq]
  cases y <;> norm_num [source, baseline, rate, edge, FiniteKernel.deterministic]

theorem both (r : ℝ) :
    protects source baseline (FiniteKernel.deterministic (fun _ => true)) (1 / 4) r ↔
      r ≤ 1 / 8 := by
  have h : (fun _ => true) ≠ baseline := by
    intro he
    simpa [baseline] using congrFun he false
  rw [hard_iff source baseline _ _ h (by norm_num), saving_eq]
  norm_num [source, baseline, rate, edge, FiniteKernel.deterministic]

theorem threshold (t : ℝ) :
    0 ≤ surplus source baseline t ↔ t ≤ 1 / 3 := by
  rw [break_even]
  norm_num [upside, edge, source, baseline]

theorem boundary (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) :
    protects source baseline (temper source baseline c hc) (1 / 3) r ↔ r ≤ 0 := by
  rw [temper_iff source baseline _ c hc (by norm_num)
    ⟨true, by norm_num [edge, source, baseline]⟩]
  norm_num [surplus, upside, edge, source, baseline]

end
end SafeReportChecks

#print axioms FEP.SafeReport.rate_mem
#print axioms FEP.SafeReport.contrast_eq
#print axioms FEP.SafeReport.saving_eq
#print axioms FEP.SafeReport.upside_nonneg
#print axioms FEP.SafeReport.keep
#print axioms FEP.SafeReport.revise_eq
#print axioms FEP.SafeReport.ceiling
#print axioms FEP.SafeReport.lower
#print axioms FEP.SafeReport.attack
#print axioms FEP.SafeReport.peak
#print axioms FEP.SafeReport.protects_iff
#print axioms FEP.SafeReport.worst
#print axioms FEP.SafeReport.hard_iff
#print axioms FEP.SafeReport.break_even
#print axioms FEP.SafeReport.scaled_upper
#print axioms FEP.SafeReport.strict_hold
#print axioms FEP.SafeReport.temper_rate
#print axioms FEP.SafeReport.temper_eq
#print axioms FEP.SafeReport.temper_iff
#print axioms FEP.SafeReport.maximin
#print axioms SafeReportChecks.law
#print axioms SafeReportChecks.single
#print axioms SafeReportChecks.both
#print axioms SafeReportChecks.threshold
#print axioms SafeReportChecks.boundary
