import PortfolioFinite
import PortfolioEntry

/-!
# The complete two-asset policy over all finite horizons

The horizon-specific target is chosen once. Its comparator can change
both the actuator and the portfolio after every report. A bounded
terminal correction also controls the error of using the same target
when the permanent impact coefficient changes.
-/

namespace FilterActions.PortfolioPlan

open FEPComposed FEPComposed.PortfolioControl FEPComposed.PortfolioTarget
open FEPComposed.AverageControl
open FEPComposed.DiscountedControl (feedback Policy)
open FilterActions.PortfolioFinite FilterActions.PortfolioEntry FilterActions.PortfolioHorizon
open scoped NNReal

noncomputable section

abbrev Rule := Policy (State Bool) (Action Bool) Bool

def plan (n : ℕ) : Rule := feedback (policy (entry n))

theorem optimal_history (n : ℕ) (b : NonlinearFeedback.State) (π : Rule) :
    total (joint model (impact 0)) (plan n) n (b,flat Bool) ≤
      total (joint model (impact 0)) π n (b,flat Bool) := by
  by_cases hn : 0 < n
  · apply optimal_constant model (impact 0) rfl rfl rfl _ _ hn (entry n) _ π
    intro r
    simp only [hurdle, show model.weight = 1 from rfl, NNReal.coe_one, one_mul]
    exact entry_min n hn b r
  have hz : n = 0 := by omega
  simp [hz,total,bill]

theorem best_saving (n : ℕ) (b : NonlinearFeedback.State) (π : Rule) :
    total (joint model (impact 0)) (feedback (policy (flat Bool))) n (b,flat Bool) -
       total (joint model (impact 0)) π n (b,flat Bool) ≤ saving n := by
  rw [← savings n b]
  exact sub_le_sub_left (optimal_history n b π) _

theorem target_excess (n : ℕ) (hn : 4 < n) (b : NonlinearFeedback.State) :
    total (joint model (impact 0)) (feedback (policy goal)) n (b,flat Bool) -
      total (joint model (impact 0)) (plan n) n (b,flat Bool) = 2/n := by
  have h := savings n b
  simp only [saving, ite_eq_right (show ¬ n ≤ 1 by omega), ite_eq_right (not_le.mpr hn)] at h
  cases n with
  | zero => omega
  | succ m =>
    have ht := path_cost 0 b m
    simp only [difference, NNReal.coe_zero, zero_div, sub_zero] at ht
    rw [Nat.cast_succ] at h ⊢
    unfold plan
    linarith only [h, ht]

theorem robust (n : ℕ) (b : NonlinearFeedback.State) (π : Rule) (p : Impact Bool) :
    total (joint model p) (plan n) n (b,flat Bool) -
      total (joint model p) π n (b,flat Bool) ≤ cap model p := by
  have hr (j : Impact Bool) := PotentialControl.regret_span (base model)
    (fun s ↦ reserve model j s.2) (fun s ↦ reserve_range model j s.2)
    (plan n) π n (b,flat Bool)
  have hz : cap model (impact 0) = 0 := by simp [cap, impact]
  have h := optimal_history n b π
  unfold joint at h ⊢
  linarith only [h,(abs_le.mp (hr p)).2,(abs_le.mp (hr (impact 0))).1,hz]

end

end FilterActions.PortfolioPlan
