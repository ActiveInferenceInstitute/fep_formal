import FepSketches.composed

/-!
# Forecast a Gaussian mixture while controlling the hidden regime

A finite Bayesian chart describes the hidden regime. At the current decision
each regime specifies a Gaussian target via its own list of transitions.
Only the mode and the ordinary chart report enter the next belief.
The Gaussian target is scored and never fed back as an additional report.
-/

namespace FilterActions.RegimeForecast

open FEP FEP.LinearGaussianSemigroup FEP.VariationalDuality
open FEPComposed.DiscountedControl FEPComposed.DiscountedEFE
open FEPComposed.ActiveSeries FEPComposed.VectorControl
open FEPComposed.GaussianSeries
open Filter Finset
open scoped Topology

noncomputable section

structure Problem (B S Y I : Type*) [Fintype S] [Fintype Y] where
  chart : Chart B Bool S Y
  initial : S → Belief I
  grid : S → List (Frame I)
  reference : B → ℝ
  price : ℝ
  positive : 0 < price
  β : ℝ
  nonneg : 0 ≤ β
  lt_one : β < 1

variable {B S Y I : Type*} [Fintype S] [Fintype Y] [Fintype I] [DecidableEq I]
  (P : Problem B S Y I)

def terminal (s : S) : Belief I := predict (P.initial s) (P.grid s)

def task : Task B S Y I where
  chart := P.chart
  feature s i := (terminal P s).mean i
  weight := diagonal (fun _ ↦ 1)
  positive := diagonal_positive _ (fun _ ↦ one_pos)
  reference := P.reference
  cost := P.price
  cost_pos := P.positive
  discount := P.β
  nonneg := P.nonneg
  lt_one := P.lt_one

def within (b : B) : ℝ :=
  expectation (P.chart.belief b) (fun s ↦ (terminal P s).cov.trace)

def loss (b : B) (a : I → ℝ) : ℝ :=
  expectation (P.chart.belief b) (fun s ↦
    FEPComposed.GaussianSeries.risk (P.initial s) (P.grid s) (WithLp.toLp 2 a))

/-- Conditional Gaussian dispersion plus disagreement between regime means. -/
theorem decomposition (b : B) (a : I → ℝ) :
    loss P b a = within P b + FEPComposed.VectorControl.risk (P.chart.belief b)
      (task P).feature (task P).weight a := by
  unfold loss within FEPComposed.VectorControl.risk expectation
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  dsimp only
  rw [← mul_add, risk_formula]
  change _ * ((terminal P s).cov.trace + ‖(terminal P s).mean - WithLp.toLp 2 a‖^2) =
    _ * (_ + quad (diagonal (fun _ ↦ 1)) (a - (task P).feature s))
  rw [diagonal_quad, EuclideanSpace.real_norm_sq_eq]
  congr 2
  refine sum_congr rfl fun i _ ↦ ?_
  change ((terminal P s).mean i - a i)^2 = 1 * (a i - (terminal P s).mean i)^2
  rw [one_mul, sub_sq_comm]

theorem forecast_loss (b : B) (a : I → ℝ) :
    loss P b a = within P b +
      (∑ i, cov (P.chart.belief b) (task P).feature i i) +
      ∑ i, (a i - mean (P.chart.belief b) (task P).feature i)^2 := by
  rw [decomposition, risk_decomposition, ← add_assoc]
  simp [task, diagonal, quad, Pi.sub_apply, sq]

def model : Model B (Action I) (Bool × Y) where
  observation := (joint (task P)).observation
  update := (joint (task P)).update
  stage b a := (gate (task P)).stage b a.1 + loss P b a.2
  discount := P.β
  nonneg := P.nonneg
  lt_one := P.lt_one

theorem score (v : B → ℝ) (b : B) (a : Action I) :
    Q (model P) v b a = Q (joint (task P)) v b a + within P b := by
  simp only [Q, backup, model, decomposition, joint, task]
  ring

theorem choose_minimum (v : B → ℝ) (b : B) (a : Action I) :
    Q (model P) v b (decision (task P) v b) ≤ Q (model P) v b a := by
  rw [score, score]
  exact add_le_add_left (minimizes (task P) v b a) _

theorem exists_minimum : Attained (model P) :=
  fun v b ↦ ⟨decision (task P) v b, choose_minimum P v b⟩

theorem selected (v : B → ℝ) (b : B) :
    select (model P) (exists_minimum P) v b = decision (task P) v b := by
  apply unique_decision
  intro a
  have h := bellman_le (model P) (exists_minimum P) v b a
  unfold bellman at h
  rw [score, score] at h
  exact le_of_add_le_add_right h

theorem update_value (v : B → ℝ) (b : B) :
    bellman (model P) (exists_minimum P) v b =
      bellman (joint (task P)) (attained (task P)) v b + within P b := by
  have h := unique_decision (task P) v b
    (select (joint (task P)) (attained (task P)) v b) (bellman_le _ _ _ _)
  unfold bellman
  rw [selected, score, h]

/-- Constant within-regime error shifts the value but cancels in comparisons. -/
theorem add_constant (v : B → ℝ) (d : ℝ) (b : B) (a : Action I) :
    Q (joint (task P)) (fun j ↦ v j + d) b a =
      Q (joint (task P)) v b a + P.β * d := by
  let M := joint (task P)
  have hs := (M.observation b a).sum_one
  change M.stage b a + P.β * ∑ y, M.observation b a y * (v (M.update b a y) + d) =
    M.stage b a + P.β * ∑ y, M.observation b a y * v (M.update b a y) + P.β * d
  simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul, add_assoc]

variable [Fintype B]

def optimum := optimalValue (model P) (exists_minimum P)

theorem policy : stationary (model P) (exists_minimum P) =
    decision (task P) (optimum P) := funext (selected P _)

theorem optimal (b : B) :
    Tendsto (fun n ↦ rollout (model P) (feedback (decision (task P) (optimum P))) 0 n [] b)
      atTop (𝓝 (optimum P b)) := by
  rw [← policy]
  exact stationary_tendsto (model P) (exists_minimum P) b

theorem comparison (π : Policy B (Action I) (Bool × Y)) (b : B) :
    let a := decision (task P) (optimum P) b
    Tendsto (fun n ↦ rollout (model P) π 0 n [] b) atTop atTop ∨
      ∃ r : ℝ, optimum P b + P.price * (((π [] b).1:ℝ) - a.1)^2 +
        quad (task P).weight ((π [] b).2 - a.2) ≤ r ∧
        Tendsto (fun n ↦ rollout (model P) π 0 n [] b) atTop (𝓝 r) := by
  intro a
  rcases policy_dichotomy (model P) (exists_minimum P) π b with hd | ⟨r, hr, ht⟩
  · exact Or.inl hd
  refine Or.inr ⟨r, ?_, ht⟩
  have he : optimum P b = Q (model P) (optimum P) b a := by
    dsimp only [a]
    rw [← policy]
    exact stationary_eq _ (exists_minimum P) b
  rw [score] at he hr
  change optimum P b + (task P).cost * (((π [] b).1:ℝ) - a.1)^2 +
      quad (task P).weight ((π [] b).2 - a.2) ≤ r
  change Q (joint (task P)) (optimum P) b (π [] b) + within P b ≤ r at hr
  dsimp only [a] at he ⊢
  linarith only [he, hr, penalty (task P) (optimum P) b (π [] b)]

/-- Evaluate the full Bellman residual at the mean-only solution. -/
theorem omitted_residual :
    dist (value (task P)) (bellman (model P) (exists_minimum P) (value (task P))) =
    dist (0 : B → ℝ) (within P) := by
  have eq : bellman (model P) (exists_minimum P) (value (task P)) =
      value (task P) + within P := by
    funext b
    rw [update_value]
    have h := fixed (joint (task P)) (attained (task P))
    exact congrArg (· + within P b) (congrFun h b)
  rw [eq, ← dist_add_left (value (task P)) 0 (within P), add_zero]

theorem omitted_value_bound :
    dist (value (task P)) (optimum P) ≤
      dist (0 : B → ℝ) (within P) / (1 - P.β) := by
  rw [← omitted_residual]
  exact residual_bound (model P) (exists_minimum P) _

theorem omitted_intensity_bound (b : B) :
    |((decision (task P) (value (task P)) b).1 : ℝ) -
        (decision (task P) (optimum P) b).1| ≤
      P.β * (dist (0 : B → ℝ) (within P) / (1 - P.β)) / P.price :=
  (FEPComposed.ContinuousGate.sensitivity (base (task P)) P.price P.reference P.positive
    (value (task P)) (optimum P) b).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (omitted_value_bound P)
      P.nonneg) P.positive.le)

theorem constant_value (k : ℝ) (hk : ∀ b, within P b = k) :
    optimum P = fun b ↦ value (task P) b + k / (1 - P.β) := by
  symm
  apply FEPComposed.DiscountedControl.unique
  funext b
  let v := value (task P)
  let u := fun j ↦ v j + k / (1 - P.β)
  let M := joint (task P)
  have ha : ∀ a, Q M u b (decision (task P) v b) ≤ Q M u b a := by
    intro a
    unfold M u
    rw [add_constant, add_constant]
    exact add_le_add_left (minimizes (task P) v b a) _
  have hu : select (model P) (exists_minimum P) u b = decision (task P) v b :=
    (selected P u b).trans (unique_decision (task P) u b _ ha).symm
  have hv : Q M v b (decision (task P) v b) = v b := by
    unfold v
    rw [← stationary_decision]
    exact (stationary_eq M (attained (task P)) b).symm
  change Q (model P) u b (select (model P) (exists_minimum P) u b) = v b + k / (1-P.β)
  rw [hu, score, hk]
  unfold u
  rw [add_constant]
  unfold M at hv
  rw [hv]
  have h := sub_pos.mpr P.lt_one
  field_simp
  ring

theorem constant_policy (k : ℝ) (hk : ∀ b, within P b = k) :
    stationary (model P) (exists_minimum P) = decision (task P) (value (task P)) := by
  rw [policy, constant_value P k hk]
  funext b
  symm
  apply unique_decision
  intro a
  rw [add_constant, add_constant]
  exact add_le_add_left (minimizes (task P) _ _ _) _

/-- Check both assignments of the mixture weights on exactly the same two targets.
The cost includes the two conditional traces 2 and 5. -/
def cost (p x y : ℝ) : ℝ :=
  (1-p)*(2 + (x-1)^2 + (y+1)^2) + p*(5 + (x-3)^2 + (y-2)^2)

theorem two_regimes (p x y : ℝ) :
    cost p x y = (2 + 3*p) + 13*p*(1-p) + (x-(1+2*p))^2 + (y-(-1+3*p))^2 := by
  unfold cost
  ring

theorem two_weights :
    cost (1/4) (3/2) (-1/4) = 83/16 ∧ cost (1/4) 1 0 = 11/2 ∧
    cost (3/4) (5/2) (5/4) = 107/16 ∧ cost (3/4) 1 0 = 21/2 := by
  norm_num [cost]

end

end FilterActions.RegimeForecast
