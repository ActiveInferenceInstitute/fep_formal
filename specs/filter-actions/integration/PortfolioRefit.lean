import PortfolioReturns

/-!
# An empirical perturbation of the expected-move inputs

Choose one normalized unit of additive price change per unit of simple
return. Assign the two fitted lag vectors to the model endpoints. This
explicit scenario leaves the hidden transition and sensor unchanged.
It compares two specifications of the controller, without asserting a
causal interpretation of either empirical group.
-/

namespace FilterActions.PortfolioRefit

open FilterActions.PortfolioReturns
open FEPComposed FEPComposed.PortfolioControl FEPComposed.PortfolioTransfer
open FEPComposed.PortfolioChoice FEPComposed.AverageControl
open FEPComposed.DiscountedControl (Policy feedback)
open scoped NNReal

noncomputable section

def lag (t : Terms Bool) : Terms Bool :=
  refit t (fun i ↦ conditional i true) (fun i ↦ conditional i false)

def pool (t : Terms Bool) : Terms Bool := refit t pooled pooled

def change (i : Bool) := max |conditional i true - pooled i| |conditional i false - pooled i|

theorem differences :
    change true = conditional true false - pooled true ∧
    change false = conditional false false - pooled false := by
  have decideMax (a b x : ℝ) (ha : a ≤ x) (hb : x ≤ b) (h : x-a ≤ b-x) :
      max |a-x| |b-x| = b-x := by
    rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb),
      neg_sub, max_eq_right h]
  constructor
  · apply decideMax <;> linarith only [usd_up.1, usd_up.2, usd_pooled.1, usd_pooled.2, usd_other.1]
  apply decideMax <;> linarith only [gbp_up.1, gbp_up.2, gbp_pooled.1, gbp_pooled.2, gbp_other.1]

theorem budget : 59465 / 10^8 < change true + change false ∧
    change true + change false < 59466 / 10^8 := by
  rw [differences.1, differences.2]
  constructor <;> linarith only [usd_pooled.1, usd_pooled.2, usd_other.1, usd_other.2,
    gbp_pooled.1, gbp_pooled.2, gbp_other.1, gbp_other.2]

variable (t : Terms Bool)

theorem error_bound : error (lag t) pooled pooled ≤ t.weight * (59466 / 10^8 : ℝ) := by
  rw [error, Fintype.sum_bool]
  exact mul_le_mul_of_nonneg_left budget.2.le t.weight.coe_nonneg

theorem gain_bound : |value (lag t) - value (pool t)| ≤ t.weight * (59466 / 10^8 : ℝ) :=
  (value_error (lag t) pooled pooled).trans (error_bound t)

theorem refit_policy :
    ∃ (k : State Bool → Action Bool) (C : ℝ), ∀ j : Impact Bool,
      ∀ π : Policy (State Bool) (Action Bool) Bool, ∀ n : ℕ, ∀ b : State Bool,
      total (joint (pool t) j) (feedback k) n b - total (joint (pool t) j) π n b ≤
        2*n*(t.weight * (59466 / 10^8 : ℝ)) + C + cap t j := by
  obtain ⟨k,C,H⟩ := deployment (lag t)
  refine ⟨k,C,fun j π n b ↦ ?_⟩
  exact (H pooled pooled j π n b).trans (add_le_add_left
    (add_le_add_left (mul_le_mul_of_nonneg_left (error_bound t) (by positivity)) _) _)

/-- Illustrative fees in normalized units. -/
def fee (i : Bool) : ℝ := if i then 5 / 10000 else 4 / 10000

theorem endpoints (i j : Bool) : |conditional i j| ≤ fee i := by
  cases i <;> cases j <;> rw [abs_le] <;> norm_num [fee] <;> constructor <;>
    linarith only [usd_up.1,usd_up.2,usd_other.1,usd_other.2,gbp_up.1,gbp_up.2,
      gbp_other.1,gbp_other.2]

theorem interpolated (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (i : Bool) :
    |forecast (lag t) x i| ≤ fee i :=
  (mixture_bound x (conditional i true) (conditional i false) hx).trans
    (max_le (endpoints i true) (endpoints i false))

theorem static_flat (hf : ∀ i, fee i ≤ t.fee i) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (q : Bool → ℝ) :
    cost (lag t) x 0 0 ≤ cost (lag t) x 0 q := by
  apply (no_trade_iff t.risk t.riskLoad t.fee t.slip (forecast (lag t) x) 0).mpr
  intro i
  simpa [edge, PortfolioImpact.factor] using (interpolated t x hx i).trans (hf i)

end

end FilterActions.PortfolioRefit
