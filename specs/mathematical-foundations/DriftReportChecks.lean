import DriftReport

/-! Exact examples for the row TV bound and a nonzero contamination threshold. -/

open FEP FEP.FiniteActions FEP.DriftReport
namespace DriftReportChecks
noncomputable section

def toss (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : FiniteKernel Unit Bool where
  mass _ a := if a then r else 1 - r
  nonneg _ a := by cases a <;> simp [hr.1, hr.2]
  sum_one _ := by simp

def err (x a : Bool) : ℝ := if x = a then 0 else 1

/-- Changing a fair state to certain true attains the bound at every switching probability. -/
theorem sharp (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let a := FiniteKernel.deterministic (fun _ : Unit => false)
    let b := toss r hr
    let μ := fun (_ : Bool) (_ : Unit) => (1 / 2 : ℝ)
    let ν := fun (x : Bool) (_ : Unit) => if x then (1 : ℝ) else 0
    gain a b err ν - gain a b err μ = r ∧ charge a b μ ν = r := by
  norm_num [gain, contrast, tv, charge, toss, FiniteKernel.deterministic, err,
    abs_of_nonneg hr.1]
  ring
def prior : FiniteLaw Bool where
  mass x := if x then 1 / 4 else 3 / 4
  nonneg x := by cases x <;> norm_num
  sum_one := by norm_num

def blind : FiniteKernel Bool Unit := FiniteKernel.deterministic fun _ => ()
def fixed : FiniteKernel Unit Bool := FiniteKernel.deterministic fun _ => false

private theorem optimum : best (jointRisk err prior blind ()) = 1 / 4 := by
  obtain ⟨a, ha⟩ := best_attained (jointRisk err prior blind ())
  have hb := best_le (jointRisk err prior blind ()) false
  rw [ha] at hb ⊢
  cases a
  · norm_num [jointRisk, FiniteKernel.joint, blind, FiniteKernel.deterministic, prior, err]
  · norm_num [jointRisk, FiniteKernel.joint, blind, FiniteKernel.deterministic, prior, err] at hb

theorem scores (t : ℝ) (x a : Bool) :
    score fixed err prior blind t x () a =
      if a then (if x then (3 * t - 1) / 2 else -(1 + t) / 2) else 0 := by
  rw [score, excess_eq]
  cases x <;> cases a <;>
    norm_num [regret, margin, fixed, FiniteKernel.deterministic, optimum] <;>
    norm_num [jointRisk, blind, FiniteKernel.joint, FiniteKernel.deterministic, prior, err] <;>
    ring

/-- A strict source preference protects the decision through contamination of one third. -/
theorem exact_budget (t r : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ (ξ : FiniteLaw (Bool × Unit)) (q : FiniteKernel Unit Bool),
      gain fixed q err (contaminate (SwitchReport.mass prior blind) t ξ) ≤ r) ↔
      max 0 ((3 * t - 1) / 2) ≤ r := by
  rw [robust_iff fixed err prior blind t ht, max_le_iff]
  constructor
  · intro h
    exact ⟨by simpa [scores] using h false () false, by simpa [scores] using h true () true⟩
  · rintro ⟨h₁, h₂⟩ x ⟨⟩ a
    cases x <;> cases a <;> simp only [scores, Bool.false_eq_true, ite_false, ite_true] <;>
      linarith [ht.1]

end
end DriftReportChecks

#print axioms FEP.DriftReport.tv_zero_iff
#print axioms FEP.DriftReport.tv_bound
#print axioms FEP.DriftReport.center
#print axioms FEP.DriftReport.variation
#print axioms FEP.DriftReport.attains
#print axioms FEP.DriftReport.realized
#print axioms FEP.DriftReport.transfer
#print axioms FEP.DriftReport.hard_gain
#print axioms FEP.DriftReport.hard_tv
#print axioms FEP.DriftReport.hard_charge
#print axioms FEP.DriftReport.localized
#print axioms FEP.DriftReport.excess_eq
#print axioms FEP.DriftReport.gain_excess
#print axioms FEP.DriftReport.excess_transfer
#print axioms FEP.DriftReport.margin_eq
#print axioms FEP.DriftReport.affine
#print axioms FEP.DriftReport.against_atom
#print axioms FEP.DriftReport.upper
#print axioms FEP.DriftReport.witness
#print axioms FEP.DriftReport.robust_iff
#print axioms FEP.DriftReport.worst
#print axioms DriftReportChecks.sharp
#print axioms DriftReportChecks.scores
#print axioms DriftReportChecks.exact_budget
