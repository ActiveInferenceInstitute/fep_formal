import MixtureReport

/-! One slot. The high-value report in one condition is worthless in the other. -/

open FEP.CapacityReport FEP.MixtureReport

namespace MixtureReportChecks
noncomputable section

def a (i : Bool) : ℝ := if i then 1 else 0
def b (i : Bool) : ℝ := if i then 0 else 1 / 2
def p := mix (2 / 3) (choose {true}) (choose {false})

theorem optimal :
    Feasible 1 p ∧ Covers 1 a b p (1 / 3) ∧
    IsLeast {r | ∃ q, Feasible 1 q ∧ Covers 1 a b q r} (1 / 3) := by
  have ht : ({true} : Finset Bool).card ≤ 1 := by simp
  have hf : ({false} : Finset Bool).card ≤ 1 := by simp
  apply certified ht hf (p := 2 / 3) (by constructor <;> norm_num)
    (feasible_choose ht) (feasible_choose hf) (ta := 0) (tb := 0) le_rfl le_rfl
    (z := 1 / 3) (by constructor <;> norm_num) (d := 1 / 3) (by norm_num)
  all_goals norm_num [guarantee, bound, payoff, mix, choose, a, b, max_def]

theorem necessary {q : Bool → ℝ} (h : Covers 1 a b q (1 / 3)) :
    2 / 3 ≤ q true ∧ 1 / 3 ≤ q false := by
  have h₁ := (endpoints.mp h).1 _ (feasible_choose (s := {true}) (by simp))
  have h₂ := (endpoints.mp h).2 _ (feasible_choose (s := {false}) (by simp))
  norm_num [regret, payoff, choose, a, b] at h₁ h₂
  constructor <;> linarith

theorem unique {q : Bool → ℝ} (hq : Feasible 1 q) (h : Covers 1 a b q (1 / 3)) :
    q = p := by
  have lim := hq.budget
  simp at lim
  obtain ⟨ht, hf⟩ := necessary h
  funext i
  cases i <;> norm_num [p, mix, choose] <;> linarith

theorem deterministic :
    IsLeast {r | ∃ s : Finset Bool, s.card ≤ 1 ∧ Covers 1 a b (choose s) r} (1 / 2) := by
  constructor
  · refine ⟨{true}, by simp, upper (ta := 0) (tb := 0) le_rfl le_rfl ?_ ?_⟩ <;>
      norm_num [bound, payoff, choose, a, b, max_def]
  · rintro r ⟨s, hs, h⟩
    by_cases ht : true ∈ s
    · have hf : false ∉ s := by
        intro h'
        have hsub : ({true, false} : Finset Bool) ⊆ s := by
          intro i hi
          cases i
          · exact h'
          · exact ht
        have hsize := (Finset.card_le_card hsub).trans hs
        simp at hsize
      have h₂ := (endpoints.mp h).2 _ (feasible_choose (s := {false}) (by simp))
      simpa [regret, payoff, choose, b, hf] using h₂
    · have h₁ := (endpoints.mp h).1 _ (feasible_choose (s := {true}) (by simp))
      simp [regret, payoff, choose, a, ht] at h₁
      linarith

end
end MixtureReportChecks

#print axioms FEP.MixtureReport.payoff_mix
#print axioms FEP.MixtureReport.mix_payoff
#print axioms FEP.MixtureReport.regret_mix
#print axioms FEP.MixtureReport.mix_regret
#print axioms FEP.MixtureReport.feasible_mix
#print axioms FEP.MixtureReport.endpoints
#print axioms FEP.MixtureReport.upper
#print axioms FEP.MixtureReport.lower
#print axioms FEP.MixtureReport.certified
#print axioms FEP.MixtureReport.balance_mem
#print axioms FEP.MixtureReport.pure
#print axioms FEP.MixtureReport.cross
#print axioms FEP.MixtureReport.finite_pair
#print axioms FEP.MixtureReport.attainment_two
#print axioms MixtureReportChecks.optimal
#print axioms MixtureReportChecks.necessary
#print axioms MixtureReportChecks.unique
#print axioms MixtureReportChecks.deterministic
