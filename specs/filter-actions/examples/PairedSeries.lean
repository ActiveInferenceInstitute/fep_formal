import FepSketches.composed

/-!
# Paired readings and a continuous intervention

The observed mode resets a hidden bit to a Bernoulli law with parameter
1/4 or 3/4. Each of two channels separately is fair in either state.
Their disagreement identifies the bit. The controller chooses both a
probability of intervention and a real prediction of the current bit.
-/

namespace FilterActions.PairedSeries

open FEP FEP.ActiveInference FEP.TemporalInference FEP.VariationalDuality
open FEPComposed.MultivariateFilter FEPComposed.VectorControl
open FEPComposed.DiscountedControl FEPComposed.DiscountedEFE
open FEPComposed.ContinuousGate FEPComposed.ActiveSeries
open Finset

noncomputable section

abbrev Reading := Bool × Bool
abbrev Key := Bool × Bool

def resetLaw (i : Bool) : FiniteLaw Bool where
  mass s := if s = i then 3 / 4 else 1 / 4
  nonneg s := by split <;> norm_num
  sum_one := by cases i <;> norm_num

def reset (i : Bool) : FiniteKernel Bool Bool where
  mass _ := (resetLaw i).mass
  nonneg _ := (resetLaw i).nonneg
  sum_one _ := (resetLaw i).sum_one

theorem reset_prediction (p : FiniteLaw Bool) (i : Bool) :
    (reset i).predictive p = resetLaw i := by
  apply FiniteLaw.ext_mass
  funext s
  change (∑ t, p t * resetLaw i s) = resetLaw i s
  rw [← sum_mul, p.sum_one, one_mul]

def world : GenerativeModel Bool Bool Reading :=
  ⟨bitPrior, reset, correlated, FiniteLaw.uniform, FiniteLaw.uniform⟩

/-- A zero likelihood of disagreement in state false is allowed. -/
theorem support (p : FiniteLaw Bool) : FullSupport (withInitialState world p) := by
  constructor
  · intro i s
    change 0 < (reset i).predictive p s
    rw [reset_prediction]
    cases i <;> cases s <;> norm_num [resetLaw]
  · rintro i ⟨x,z⟩
    change 0 < correlated.predictive ((reset i).predictive p) (x,z)
    rw [reset_prediction]
    cases i <;> by_cases h : x = z <;>
      norm_num [FiniteKernel.predictive_mass, resetLaw, correlated, h]
  · intro y
    change 0 < FiniteLaw.uniform y
    norm_num [FiniteLaw.uniform, Fintype.card_prod]

/-- Keys record the last executed mode and whether the readings agreed. -/
def nextKey (i : Bool) (y : Reading) : Key := (i, decide (y.1 = y.2))

def probability (b : Key) : ℝ :=
  if b.2 then (if b.1 then 3 / 7 else 1 / 13) else 1

def belief (b : Key) : FiniteLaw Bool where
  mass s := if s then probability b else 1 - probability b
  nonneg s := by
    rcases b with ⟨i,e⟩
    cases i <;> cases e <;> cases s <;> norm_num [probability]
  sum_one := by simp

/-- Closure holds from any prior, including the point mass after disagreement. -/
theorem closed (p : FiniteLaw Bool) (i : Bool) (y : Reading) :
    belief (nextKey i y) =
      forwardFilter p (reset i) correlated y ((support p).outcome_pos i y) := by
  apply FiniteLaw.ext_mass
  funext s
  change belief (nextKey i y) s =
    (reset i).predictive p s * correlated s y / correlated.predictive ((reset i).predictive p) y
  rw [reset_prediction]
  rcases y with ⟨x,z⟩
  cases i <;> cases s <;> by_cases h : x = z <;>
    norm_num [belief, probability, nextKey, FiniteKernel.predictive_mass, resetLaw, correlated, h]

def chart : Chart Key Bool Bool Reading where
  world := world
  belief := belief
  update _ := nextKey
  support b := support (belief b)
  bayes b := closed (belief b)

def bit (s : Bool) (_ : Unit) : ℝ := if s then 1 else 0

def task : Task Key Bool Reading Unit where
  chart := chart
  feature := bit
  weight := diagonal (fun _ ↦ 1)
  positive := diagonal_positive _ (fun _ ↦ zero_lt_one)
  reference _ := 1 / 2
  cost := 1
  cost_pos := zero_lt_one
  discount := 1 / 2
  nonneg := by norm_num
  lt_one := by norm_num

def action := stationary (joint task) (attained task)

theorem vector_action (b : Key) : (action b).2 () = probability b := by
  rw [action, stationary_decision]
  change mean (belief b) bit () = probability b
  simp [mean, expectation, belief, bit]

theorem full_action (b : Key) (i x : Bool) :
    (action (chart.update b i (x,!x))).2 () = 1 := by
  rw [vector_action]
  cases x <;> simp [chart, nextKey, probability]

/-- The second channel must be conditioned on the first. Any choice for
impossible conditional rows gives this same optimal action. -/
theorem split_action_one (b : Key) (i x : Bool) (fallback : Bool → FiniteLaw Bool) :
    let q := forwardFilter (belief b) (reset i) (firstSensor correlated) x
      (first_possible (belief b) (reset i) correlated x (!x)
        ((support (belief b)).outcome_pos i (x,!x)))
    ∃ h : 0 < (residualSensor correlated x fallback).predictive q (!x),
      mean ((residualSensor correlated x fallback).posterior q (!x) h) bit () = 1 := by
  obtain ⟨h, he⟩ := split_action task b i x (!x) fallback
  exact ⟨h, (congrFun he ()).symm.trans (full_action b i x)⟩

/-- The product of the two correct marginal laws ignores the hidden bit. -/
theorem product_mass (s : Bool) (y : Reading) : independent correlated s y = 1 / 4 := by
  change (correlated.row s).fstMarginal y.1 * (correlated.row s).sndMarginal y.2 = _
  rw [(fair_coordinates _ _).1, (fair_coordinates _ _).2]
  norm_num

theorem product_evidence (p : FiniteLaw Bool) (i : Bool) (y : Reading) :
    forwardEvidence p (reset i) (independent correlated) y = 1 / 4 := by
  unfold forwardEvidence
  rw [FiniteKernel.predictive_mass]
  simp_rw [product_mass]
  rw [← sum_mul, FiniteLaw.sum_one, one_mul]

def productAction (p : FiniteLaw Bool) (i : Bool) (y : Reading) : Unit → ℝ :=
  mean (forwardFilter p (reset i) (independent correlated) y
    (by rw [product_evidence]; norm_num)) bit

theorem product_action (p : FiniteLaw Bool) (i : Bool) (y : Reading) :
    productAction p i y () = if i then 3 / 4 else 1 / 4 := by
  unfold productAction
  simp only [mean, expectation, Fintype.sum_bool, bit, ite_true, Bool.false_eq_true,
    ite_false, mul_one, mul_zero, add_zero]
  change (reset i).predictive p true * independent correlated true y /
    forwardEvidence p (reset i) (independent correlated) y = _
  rw [product_mass, product_evidence, reset_prediction]
  cases i <;> norm_num [resetLaw]

/-- Hold the optimal intervention probability fixed. Acting on the product
model incurs this exact excess discounted cost after a real disagreement,
with optimal continuation under the true model. -/
theorem product_regret (b : Key) (i x : Bool) :
    let y : Reading := (x,!x)
    let k := chart.update b i y
    Q (joint task) (value task) k ((action k).1, productAction (belief b) i y) -
      value task k = if i then 1 / 16 else 9 / 16 := by
  intro y k
  have hv : value task k = Q (joint task) (value task) k (action k) :=
    stationary_eq (joint task) (attained task) k
  conv_lhs => rhs; rw [hv]
  rw [separate, separate, add_sub_add_left_eq_sub]
  have hm : (action k).2 = mean (belief k) bit := by
    rw [action, stationary_decision]
    rfl
  change FEPComposed.VectorControl.risk (belief k) bit task.weight (productAction (belief b) i y) -
    FEPComposed.VectorControl.risk (belief k) bit task.weight (action k).2 = _
  rw [hm, regret, ← hm]
  have hu : (action k).2 () = 1 := full_action b i x
  simp only [quad, Fintype.sum_unique, Pi.sub_apply, hu]
  rw [product_action]
  cases i <;> norm_num [task, diagonal]

def variance (b : Key) : ℝ := probability b * (1 - probability b)

theorem covariance (b : Key) : cov (belief b) bit () () = variance b := by
  simp [cov, mean, expectation, bit, belief, variance]
  ring

theorem observation (b : Key) (i : Bool) :
    (base task).observation b i = correlated.predictive (resetLaw i) := by
  change correlated.predictive ((reset i).predictive (belief b)) = _
  rw [reset_prediction]

theorem stage (b : Key) (i : Bool) :
    (base task).stage b i = expectedFreeEnergy world i := by
  have he : predictedState (withInitialState world (belief b)) i = predictedState world i :=
    (reset_prediction (belief b) i).trans (reset_prediction bitPrior i).symm
  change expectedFreeEnergy (withInitialState world (belief b)) i = _
  unfold expectedFreeEnergy pragmaticCost epistemicValue predictedOutcome predictedJoint
  rw [he]
  rfl

/-- Both mode predictions have variance 3/16. Their *remaining* variances
after the pair of readings differ. -/
theorem expected_variance (b : Key) (i : Bool) :
    ∑ y, (base task).observation b i y * variance ((base task).update b i y) =
      if i then 3 / 28 else 3 / 52 := by
  rw [observation]
  change ∑ y, correlated.predictive (resetLaw i) y * variance (nextKey i y) = _
  cases i <;> norm_num [Fintype.sum_prod_type, FiniteKernel.predictive_mass,
    resetLaw, correlated, variance, nextKey, probability]

/-- The current vector cost is paid before the reading. Each mode therefore
pays one discounted step of its own expected residual variance. -/
def adjusted (i : Bool) : ℝ :=
  expectedFreeEnergy world i + if i then 3 / 56 else 3 / 104

def intensity : Intensity := choose (adjusted false) (adjusted true) 1 (1 / 2)

def offset : ℝ := 2 * price (adjusted false) (adjusted true) 1 (1 / 2) intensity

def candidate (b : Key) : ℝ := offset + variance b

theorem mode_cost (b : Key) (i : Bool) :
    Q (base task) candidate b i = adjusted i + offset / 2 := by
  unfold Q backup candidate
  simp_rw [mul_add]
  rw [sum_add_distrib, ← sum_mul, FiniteLaw.sum_one, expected_variance, stage]
  change expectedFreeEnergy world i + (1 / 2 : ℝ) *
    (1 * offset + if i then 3 / 28 else 3 / 52) = _
  cases i <;> norm_num [adjusted] <;> ring

theorem gate_choice (b : Key) :
    pick (base task) task.cost task.reference candidate b = intensity := by
  unfold pick FEPComposed.ContinuousGate.choose
  rw [mode_cost, mode_cost, add_sub_add_right_eq_sub]
  rfl

theorem gate_value (b : Key) :
    bellman (gate task) (attains (base task) task.cost task.reference task.cost_pos)
      candidate b = offset := by
  have hs := only_minimum (base task) task.cost task.reference task.cost_pos candidate b
    (select (gate task) (attains (base task) task.cost task.reference task.cost_pos) candidate b)
    (bellman_le _ _ _ _)
  unfold bellman
  rw [hs, gate_choice]
  unfold gate
  rw [reduce, mode_cost, mode_cost]
  change price (adjusted false + offset / 2) (adjusted true + offset / 2)
    1 (1 / 2) intensity = offset
  unfold offset price FEP.Intervention.mix
  ring

/-- The candidate solves the joint infinite-horizon problem. A reset
removes any dependence on the previous key from the gate subproblem. -/
theorem value_formula : value task = candidate := by
  symm
  apply FEPComposed.DiscountedControl.unique
  funext b
  rw [reduced_backup, gate_value]
  simp only [Fintype.sum_unique]
  change offset + (if () = () then (1:ℝ) else 0) * cov (belief b) bit () () =
    offset + variance b
  simp [covariance]

/-- The mode score gap includes a continuation penalty of 9/364.
The optimal intervention is constant while the forecast tracks the pair. -/
theorem stationary_policy (b : Key) :
    action b =
      (project (1 / 2 - (expectedFreeEnergy world true - expectedFreeEnergy world false +
        9 / 364) / 2), fun _ ↦ probability b) := by
  apply Prod.ext
  · rw [action, stationary_decision, value_formula]
    change pick (base task) task.cost task.reference candidate b = _
    rw [gate_choice]
    unfold intensity FEPComposed.ContinuousGate.choose adjusted
    congr 1
    norm_num
    ring
  · funext j
    cases j
    exact vector_action b

open FEP.FiniteInformation

/-- No single conditional pair has probability greater than one half. -/
theorem row_entropy (s : Bool) : Real.log 2 ≤ entropy (correlated.row s) := by
  calc
    _ = ∑ y, correlated.row s y * Real.log 2 := by
      rw [← sum_mul, FiniteLaw.sum_one, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun y _ ↦ ?_
      rcases ((correlated.row s).nonneg y).eq_or_lt with h | h
      · rw [← h]
        simp
      have hb : correlated.row s y ≤ 1 / 2 := by
        change correlated s y ≤ 1 / 2
        cases s <;> by_cases he : y.1 = y.2 <;> norm_num [correlated, he]
      have hl := Real.log_le_log h hb
      rw [one_div, Real.log_inv] at hl
      unfold Real.negMulLog
      linarith only [mul_le_mul_of_nonneg_left hl h.le]

theorem efe_bounds (i : Bool) :
    Real.log 2 ≤ expectedFreeEnergy world i ∧ expectedFreeEnergy world i ≤ 2 * Real.log 2 := by
  constructor
  · rw [expectedFreeEnergy_eq_risk_add_ambiguity world i (support bitPrior)]
    refine le_trans ?_ (le_add_of_nonneg_left (finiteKL_nonneg _ _))
    calc
      _ = ∑ s, predictedState world i s * Real.log 2 := by
        rw [← sum_mul, FiniteLaw.sum_one, one_mul]
      _ ≤ _ := sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (row_entropy s) ((predictedState world i).nonneg s)
  · refine (sub_le_self _ (epistemicValue_nonneg world i)).trans ?_
    change crossEntropy (predictedOutcome world i) FiniteLaw.uniform ≤ _
    rw [crossEntropy_uniform]
    norm_num [Reading, Fintype.card_prod]
    rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith

def myopic : Intensity :=
  FEPComposed.ContinuousGate.choose (expectedFreeEnergy world false)
    (expectedFreeEnergy world true) 1 (1 / 2)

/-- Both probabilities are interior. The exact reduction relative to
minimizing just the current stage comes from the future forecast risk. -/
theorem feedback_shift (b : Key) :
    0 < ((action b).1 : ℝ) ∧ ((action b).1 : ℝ) < 1 ∧
      ((action b).1 : ℝ) = (myopic : ℝ) - 9 / 728 := by
  have hl : Real.log 2 ≤ 5 / 6 := by
    have h := Real.log_le_sub_one_of_pos (x := 3 / 2) (by norm_num)
    have k := Real.log_le_sub_one_of_pos (x := 4 / 3) (by norm_num)
    have he := Real.log_mul (x := 3 / 2) (y := 4 / 3) (by norm_num) (by norm_num)
    rw [show (3:ℝ) / 2 * (4 / 3) = 2 by norm_num] at he
    linarith only [h, k, he]
  obtain ⟨h₀, h₁⟩ := efe_bounds false
  obtain ⟨h₂, h₃⟩ := efe_bounds true
  rw [stationary_policy]
  let d := expectedFreeEnergy world true - expectedFreeEnergy world false
  have h : 0 < 1 / 2 - (d + 9 / 364) / 2 := by unfold d; linarith
  have k : 1 / 2 - (d + 9 / 364) / 2 < 1 := by unfold d; linarith
  have m : 0 < 1 / 2 - d / (2 * 1) := by unfold d; linarith
  have n : 1 / 2 - d / (2 * 1) < 1 := by unfold d; linarith
  unfold d at h k m n
  simp only [myopic, FEPComposed.ContinuousGate.choose, project,
    max_eq_right h.le, min_eq_right k.le, max_eq_right m.le, min_eq_right n.le]
  exact ⟨h, k, by ring⟩

/-- Every mode and pair used by the conditional calculations has positive
probability under the actual infinite-horizon feedback. -/
theorem reachable (b : Key) (i : Bool) (y : Reading) :
    0 < (joint task).observation b (action b) (i,y) := by
  change 0 < (if i then ((action b).1 : ℝ) else 1 - (action b).1) *
    (base task).observation b i y
  apply mul_pos _ ((support (belief b)).outcome_pos i y)
  split
  · exact (feedback_shift b).1
  · exact sub_pos.mpr (feedback_shift b).2.1

end

end FilterActions.PairedSeries
