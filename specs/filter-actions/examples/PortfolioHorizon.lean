import FepSketches.composed

/-!
# Why an optimal first-period decision can fail in the long run

Two holdings have unit diagonal risk and an extra penalty on their
difference. The first earns 3/2 in the model, the second nothing.
Both cost 2 per unit to change. The single-period decision from zero
is to stay flat. Paying once and holding the target wins after period
four under zero permanent impact. We also compute the exact correction
to this comparison when the marks respond to the difference in trades.
-/

namespace FilterActions.PortfolioHorizon

open FEP FEPComposed FEPComposed.PortfolioControl FEPComposed.PortfolioImpact
open FEPComposed.PortfolioTarget FEPComposed.AverageControl
open FEPComposed.NonlinearAverage (plant gain)
open FEPComposed.NonlinearSensor (myopic)
open FEPComposed.DiscountedControl (feedback)
open Finset Filter
open scoped Topology NNReal

noncomputable section

def loading (i : Bool) : ℝ := if i then 1 else -1

def drift (i : Bool) : ℝ := if i then 3/2 else 0

def model : Terms Bool := ⟨drift, drift, fun _ ↦ 2, 0, fun _ ↦ 1, loading, 1⟩

def goal : Holdings Bool := fun i ↦
  if i then ⟨1/2, by constructor <;> norm_num⟩ else ⟨1/4, by constructor <;> norm_num⟩

theorem optimum (x y : ℝ) : x^2+y^2+(x-y)^2 - 3/2*x =
    -(3/8)+(x-1/2)^2+(y-1/4)^2+((x-1/2)-(y-1/4))^2 := by ring

theorem exact_gap (r : Holdings Bool) :
    holding model r = -(3/8) + (pos r true-1/2)^2 + (pos r false-1/4)^2 +
      ((pos r true-1/2)-(pos r false-1/4))^2 := by
  rw [← optimum]
  norm_num [holding, penalty, model, factor, Fintype.sum_bool, loading, drift]
  ring

theorem rate : holding model goal = -(3/8) := by
  rw [exact_gap]
  norm_num [pos, goal]

theorem optimal : target model goal := by
  intro q
  rw [rate, exact_gap]
  exact le_trans (le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (sq_nonneg _))) (le_add_of_nonneg_right (sq_nonneg _))

theorem value_exact : value model = gain - 3/8 := by
  rw [value_eq model rfl optimal, rent, rate]
  simp [model, sub_eq_add_neg]

theorem hold_forever (p : Impact Bool) (s : State Bool) :
    Tendsto (average (joint model p) (feedback (policy goal)) s) atTop (𝓝 (gain - 3/8)) := by
  rw [← value_exact, value_eq model rfl optimal]
  exact average_target model rfl optimal p s

theorem static (r : Holdings Bool) (x : ℝ) :
    (pos r true)^2 + (pos r false)^2 ≤ cost model x (pos (flat Bool)) (pos r) := by
  have h : forecast model x = drift := by
    funext i
    unfold forecast model
    ring
  rw [cost,h]
  norm_num [penalty, model, friction, factor, Fintype.sum_bool, loading, drift, pos, flat]
  linarith [sq_nonneg ((r true : ℝ) + -(r false : ℝ)),
    le_abs_self (r true : ℝ), abs_nonneg (r true : ℝ), abs_nonneg (r false : ℝ)]

theorem unique_first (r : Holdings Bool) (x : ℝ) :
    cost model x (pos (flat Bool)) (pos r) ≤ 0 ↔ r = flat Bool := by
  constructor
  · intro h
    have hz := (static r x).trans h
    have ht : pos r true = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg (pos r false)]) (sq_nonneg _))
    have hf : pos r false = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg (pos r true)]) (sq_nonneg _))
    funext i
    apply Subtype.ext
    cases i
    · exact hf
    exact ht
  rintro rfl
  simp [cost, penalty, flat, pos, friction_self, factor]

variable {I : Type} [Fintype I] (t : Terms I) (p : Impact I) (hd : t.down = t.up)

include hd in
theorem fixed_bill (q : Holdings I) (n : ℕ) (s : State I)
    (xs : List (State I × Action I × Bool))
    (ys : List (NonlinearFeedback.State × ContinuousGate.Intensity × Bool)) :
    bill (joint t p) (joint t p).stage (feedback (policy q)) 0 (n+1) xs s =
      bill plant plant.stage (feedback myopic) 0 (n+1) ys s.1 +
      (n+1 : ℝ) * (t.weight * holding t q) + charge t s q +
      reserve t p s.2 - reserve t p q := by
  induction n generalizing xs ys s with
  | zero =>
    rw [bill, bill]
    dsimp only
    rw [stage_eq, PortfolioTarget.stage t hd]
    simp only [bill, Pi.zero_apply, mul_zero, sum_const_zero, feedback, policy]
    ring
  | succ n ih =>
    rw [bill, bill]
    dsimp only
    rw [stage_eq, PortfolioTarget.stage t hd]
    rw [Fintype.sum_bool, Fintype.sum_bool,
      ih _ _ (ys ++ [(s.1, myopic s.1, true)]),
      ih _ _ (ys ++ [(s.1, myopic s.1, false)])]
    have hp := (plant.observation s.1 (myopic s.1)).sum_one
    rw [Fintype.sum_bool] at hp
    simp only [feedback, policy, joint, PotentialControl.adjust, base, charge, friction_self,
      mul_zero, add_zero, add_sub_cancel_right, Nat.cast_succ]
    rw [show plant.observation s.1 (myopic s.1) false =
      1 - plant.observation s.1 (myopic s.1) true by linarith only [hp]]
    ring

def impact (γ : ℝ≥0) : Impact Bool := ⟨γ,loading⟩

def difference (γ : ℝ≥0) (b : NonlinearFeedback.State) (n : ℕ) : ℝ :=
  let M := joint model (impact γ)
  total M (feedback (policy goal)) n (b,flat Bool) -
    total M (feedback (policy (flat Bool))) n (b,flat Bool)

theorem path_cost (γ : ℝ≥0) (b : NonlinearFeedback.State) (n : ℕ) :
    difference γ b (n+1) = 3/2 - 3/8*(n+1) - γ/32 := by
  unfold difference total
  dsimp only
  rw [fixed_bill model (impact γ) rfl _ _ _ _ [],
    fixed_bill model (impact γ) rfl _ _ _ _ [], rate]
  norm_num [charge, reserve, potential, factor, Fintype.sum_bool, model, pos, flat, goal,
    friction, impact, loading, holding, penalty]
  ring

theorem cutoff (n : ℕ) : (3/2:ℝ)-3/8*(n+1) < 0 ↔ 4 ≤ n := by
  constructor
  · intro h
    by_contra hn
    have hn' : n ≤ 3 := by omega
    have hn'' : (n:ℝ) ≤ 3 := by exact_mod_cast hn'
    linarith
  intro h
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast h
  linarith

theorem break_even (b : NonlinearFeedback.State) :
    difference 0 b 4 = 0 ∧ ∀ n, difference 0 b (n+1) < 0 ↔ 4 ≤ n := by
  constructor
  · norm_num [show difference 0 b 4 = _ from path_cost 0 b 3]
  intro n
  rw [path_cost, NNReal.coe_zero, zero_div, sub_zero, cutoff]

/-- The same risk model with arbitrary constant forecasts. This formula
applies before imposing the position box. -/
def loss (a b x y : ℝ) := x^2+y^2+(x-y)^2 - (a*x+b*y)

def first (a b : ℝ) := (2*a+b)/6

def second (a b : ℝ) := (a+2*b)/6

theorem curvature (a b x y : ℝ) :
    loss a b x y - loss a b (first a b) (second a b) =
      (x-first a b)^2 + (y-second a b)^2 + ((x-first a b)-(y-second a b))^2 := by
  unfold loss first second
  ring

theorem optimal_pair (a b x y : ℝ) :
    loss a b (first a b) (second a b) ≤ loss a b x y := by
  rw [← sub_nonneg, curvature]
  positivity

theorem error_exact (a b da db : ℝ) :
    loss a b (first (a+da) (b+db)) (second (a+da) (b+db)) -
      loss a b (first a b) (second a b) =
        (da^2+db^2)/4 - (da-db)^2/12 := by
  unfold loss first second
  ring

end

end FilterActions.PortfolioHorizon
