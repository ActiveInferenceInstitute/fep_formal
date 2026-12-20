import CapacityReport

/-! Two reports worth half a unit each arrive together or not at all. -/

open FEP FEP.DecisionRisk FEP.CapacityReport

namespace CapacityReportChecks
noncomputable section

def score (b _ : Bool) : ℝ := if b then 1 / 2 else 0

def pooled (b _ : Bool) : ℝ := if b then 1 else 0

def one (b i : Bool) : ℝ := if b && i then 1 else 0

theorem hard_maximum :
    IsGreatest (meanPayoff boolFairLaw score '' {r | ∀ b, Feasible 1 (r b)}) (1 / 4) := by
  constructor
  · refine ⟨one, ?_, ?_⟩
    · intro b
      constructor
      · intro i
        cases b <;> cases i <;> norm_num [one]
      · intro i
        cases b <;> cases i <;> norm_num [one]
      · cases b <;> norm_num [one]
    · norm_num [meanPayoff, boolFairLaw, payoff, one, score]
  · rintro _ ⟨r, hr, rfl⟩
    have high := weak (score true) (hr true) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have low := weak (score false) (hr false) (le_refl 0)
    norm_num [bound, score, max_def] at high low
    norm_num [meanPayoff, boolFairLaw, score]
    linarith

theorem pooled_maximum :
    IsGreatest (meanPayoff boolFairLaw score ''
      {r | (∀ b i, 0 ≤ r b i) ∧ (∀ b i, r b i ≤ 1) ∧ meanUse boolFairLaw r ≤ 1}) (1 / 2) := by
  constructor
  · refine ⟨pooled, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro b i
      cases b <;> norm_num [pooled]
    · intro b i
      cases b <;> norm_num [pooled]
    · norm_num [meanUse, pooled, boolFairLaw]
    · norm_num [meanPayoff, boolFairLaw, payoff, pooled, score]
  · rintro _ ⟨r, ⟨lo, hi, h⟩, rfl⟩
    have hw := mean_bound boolFairLaw score (k := 1) (le_refl 0) lo hi (by simpa using h)
    simpa only [show (∑ b, boolFairLaw b * bound (score b) 1 0) = 1 / 2 by
      norm_num [boolFairLaw, bound, score, max_def]] using hw

theorem overspend : ¬ Feasible 1 (pooled true) := by
  intro h
  have hbad := h.budget
  norm_num [pooled] at hbad

/-- At a positive price, either report can receive any fraction of the one slot. -/
theorem tie (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    let r : Bool → ℝ := fun i => if i then a else 1 - a
    Feasible 1 r ∧ payoff (score true) r = bound (score true) 1 (1 / 2) := by
  dsimp
  have hf : Feasible 1 (fun i : Bool => if i then a else 1 - a) := by
    constructor
    · intro i
      cases i <;> simp [ha, hb]
    · intro i
      cases i <;> simp [ha, hb]
    · simp
  exact ⟨hf, (tight_iff _ hf (by norm_num)).mpr (by simp [score])⟩

end
end CapacityReportChecks

#print axioms FEP.CapacityReport.gap
#print axioms FEP.CapacityReport.weak
#print axioms FEP.CapacityReport.tight_iff
#print axioms FEP.CapacityReport.choose_sum
#print axioms FEP.CapacityReport.feasible_choose
#print axioms FEP.CapacityReport.attainment_price
#print axioms FEP.CapacityReport.attainment
#print axioms FEP.CapacityReport.duality
#print axioms FEP.CapacityReport.support
#print axioms FEP.CapacityReport.diminishing
#print axioms FEP.CapacityReport.mean_bound
#print axioms FEP.CapacityReport.common_iff
#print axioms FEP.CapacityReport.net_joint
#print axioms FEP.CapacityReport.net_shift
#print axioms CapacityReportChecks.hard_maximum
#print axioms CapacityReportChecks.pooled_maximum
#print axioms CapacityReportChecks.overspend
#print axioms CapacityReportChecks.tie
