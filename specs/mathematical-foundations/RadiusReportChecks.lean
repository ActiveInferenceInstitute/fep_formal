import RadiusReport

/-! A biased binary source and two boundary effects. -/

open FEP FEP.SafeReport FEP.RadiusReport
namespace RadiusReportChecks
noncomputable section

def source (x : Bool) (_ : Unit) : ℝ := if x then 3 / 4 else 1 / 4

def target (x : Bool) (_ : Unit) : ℝ := if x then 1 else 0

def baseline (_ : Unit) := false

theorem source_law : Law source := by
  constructor
  · intro x _
    cases x <;> norm_num [source]
  · norm_num [source]

theorem target_law : Law target := by
  constructor
  · intro x _
    cases x <;> norm_num [target]
  · norm_num [target]

theorem improvement :
    IsGreatest {r | ∃ a, uniform source baseline a (1 / 8) (1 / 10) r} (1 / 8) := by
  convert robust source baseline (1 / 8) (1 / 10) source_law (by norm_num)
    (by norm_num [Set.mem_Icc]) using 1
  norm_num [upside, edge, baseline, source]

theorem no_strict :
    ¬∃ r, 0 < r ∧ ∃ a, uniform source baseline a (1 / 8) (1 / 5) r := by
  rw [strictly_better source baseline _ _ source_law (by norm_num)
    (by norm_num [Set.mem_Icc])]
  norm_num [upside, edge, baseline, source]

theorem tv_insufficient :
    discrepancy source target ≤ 2 * (1 / 2 + (1 - 1 / 2) * (1 / 8)) ∧
      ¬ possible source target (1 / 8) (1 / 2) := by
  rw [possible_iff source target _ _ source_law target_law (by norm_num [Set.mem_Icc])
    (by norm_num)]
  norm_num [discrepancy, deficit, source, target]

theorem zero_cell (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    IsLeast {r | 0 ≤ r ∧ possible source target r t} (1 / 4) := by
  have hk := sub_pos.mpr ht.2
  convert least_radius source target t source_law target_law ht using 1
  rw [eq_div_iff hk.ne']
  norm_num [deficit, source, target]
  rw [max_eq_right (by linarith [ht.1] : (1 - t) * (3 / 4) - 1 ≤ 0),
      max_eq_left (by linarith : 0 ≤ (1 - t) * (1 / 4))]
  ring

theorem full_replacement : possible source target 0 1 := by
  rw [possible_iff source target _ _ source_law target_law (by norm_num [Set.mem_Icc])
    (by norm_num)]
  norm_num [deficit, source, target]

end
end RadiusReportChecks

#print axioms FEP.RadiusReport.actual
#print axioms FEP.RadiusReport.unchanged
#print axioms FEP.RadiusReport.shift_legal
#print axioms FEP.RadiusReport.shift_size
#print axioms FEP.RadiusReport.shift_edge
#print axioms FEP.RadiusReport.saving_bound
#print axioms FEP.RadiusReport.minimum_source
#print axioms FEP.RadiusReport.optimal_source
#print axioms FEP.RadiusReport.robust
#print axioms FEP.RadiusReport.strictly_better
#print axioms FEP.RadiusReport.twice_deficit
#print axioms FEP.RadiusReport.required
#print axioms FEP.RadiusReport.project
#print axioms FEP.RadiusReport.realize
#print axioms FEP.RadiusReport.possible_iff
#print axioms FEP.RadiusReport.least_radius
#print axioms FEP.RadiusReport.outer
#print axioms RadiusReportChecks.source_law
#print axioms RadiusReportChecks.target_law
#print axioms RadiusReportChecks.improvement
#print axioms RadiusReportChecks.no_strict
#print axioms RadiusReportChecks.tv_insufficient
#print axioms RadiusReportChecks.zero_cell
#print axioms RadiusReportChecks.full_replacement
#print axioms FEP.RadiusReport.interpolate
