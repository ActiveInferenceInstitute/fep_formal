import MarketTable

/-!
# Calibrating a signed forecast against the cost of sizing

The signed quote increment takes values +1 and −1. Its conditional mean
at up probability p is 2p−1. The score is a conditional expectation, even
when evaluated along one fixed report history. A report is not itself
the settlement of the synthetic position.
-/

namespace FilterActions.MarketCalibration

open FEP FEPComposed FEPComposed.MarketHedge FEPComposed.MarketSensor
open FEPComposed.BeliefPOMDP FEPComposed.ContinuousGate
open FilterActions.Examples FilterActions.BeliefTable FilterActions.MemorySensor
open FilterActions.MarketTable
open FilterActions.SensorTable (radius start)
open Finset

noncomputable section

def drift (p : ℝ) := 2*p - 1

def score (p a : ℝ) := p*(a-1)^2 + (1-p)*(a+1)^2

def excess (p y : ℝ) := score p (drift y) - score p (drift p)

def regret (f p y : ℝ) := loss f p (position f y) - net f p

theorem signed_bias_variance (p a : ℝ) :
    p*(a-1)^2 + (1-p)*(a+1)^2 = (a-(2*p-1))^2 + 4*p*(1-p) := by
  ring

theorem weighted_variance_bound (p r : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (hr : |r| ≤ 1) :
    |p*(1-p) * r| ≤ 1/4 := by
  have h1 : 0 ≤ p * (1 - p) := mul_nonneg hp (sub_nonneg.mpr hu)
  have h2 : p * (1 - p) ≤ 1/4 := by nlinarith [sq_nonneg (p - 1/2)]
  calc |p*(1-p) * r| = p*(1-p) * |r| := by
        rw [abs_mul, abs_of_nonneg h1]
    _ ≤ p*(1-p) * 1 := mul_le_mul_of_nonneg_left hr h1
    _ ≤ 1/4 := by linarith

theorem conditional_score (b : State) (a : ℝ) :
    AdaptiveValue.cost (law b) (fun up z ↦ (z - (if up then 1 else -1))^2) a =
      score (mass b) a := by
  rw [AdaptiveValue.cost, Fintype.sum_bool, NonlinearSensor.false_mass]
  simp only [Bool.false_eq_true, ite_false, ite_true, sub_neg_eq_add]
  rfl

theorem optimal_score (p : ℝ) : score p (drift p) = 4*p*(1-p) := by
  rw [score, drift, signed_bias_variance]
  ring

theorem excess_eq (p y : ℝ) : excess p y = 4*(p-y)^2 := by
  rw [excess, optimal_score, score, signed_bias_variance, drift]
  ring

/-- Rescaling the two possible moves to ±r and their forecast to
r times the conditional mean keeps the irreducible error within one. -/
theorem normalized_risk (p r : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : |r| ≤ 1) :
    p*(r * drift p - r)^2 + (1-p)*(r * drift p + r)^2 ∈ Set.Icc (0:ℝ) 1 := by
  have hr2 : |r^2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hr
  have hv := weighted_variance_bound p (r^2) hp.1 hp.2 hr2
  have he : p*(r * drift p - r)^2 + (1-p)*(r * drift p + r)^2 =
      4*(p*(1-p)*r^2) := by unfold drift; ring
  rw [he]
  exact ⟨mul_nonneg (by norm_num) (mul_nonneg
    (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (sq_nonneg _)),
    by linarith only [(le_abs_self _).trans hv]⟩

theorem score_bound (p y : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    score p (drift y) ≤ 1 + excess p y := by
  have h := (normalized_risk p 1 hp (by norm_num)).2
  simp only [one_mul] at h
  unfold excess score
  linarith only [h]

theorem free_calibration (p y : ℝ) : excess p y = 4 * regret 0 p y := by
  rw [excess_eq, regret, free_gap]

theorem fee_calibration (f p y : ℝ) (hf : 0 ≤ f) :
    4*(position f y - position f p)^2 ≤ 4*regret f p y ∧
    4*regret f p y ≤ excess p y := by
  rw [excess_eq, regret]
  exact ⟨mul_le_mul_of_nonneg_left (strong_gap f p _ hf) (by norm_num),
    mul_le_mul_of_nonneg_left (forecast_gap f p y hf) (by norm_num)⟩

/-- Forecasts can differ strictly while inducing identical optimal
positions inside the no-trade band. -/
theorem flat_distinct (f p y : ℝ) (hp : |drift p| ≤ f) (hy : |drift y| ≤ f) (hne : p ≠ y) :
    regret f p y = 0 ∧ 0 < excess p y := by
  rw [regret, net, flat f p hp, flat f y hy, sub_self, excess_eq]
  exact ⟨rfl, mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩

/-- The full signed score equals four times the coupled quadratic risk
of the two one-hot feature forecasts, including their residual variance. -/
theorem vector_risk (b c : State) :
    score (mass b) (drift (mass c)) =
      4 * VectorControl.risk (law b) VectorBelief.feature VectorBelief.weight
        (VectorBelief.forecast VectorBelief.feature c) := by
  have he := VectorControl.regret (law b) VectorBelief.feature VectorBelief.weight
    (VectorBelief.forecast VectorBelief.feature c)
  change _ - VectorBelief.residual VectorBelief.feature VectorBelief.weight b =
    VectorControl.quad VectorBelief.weight
      (VectorBelief.forecast VectorBelief.feature c -
        VectorBelief.forecast VectorBelief.feature b) at he
  rw [VectorBelief.scalar_residual, forecast_quad, SensorStability.belief_dist, sq_abs] at he
  have hs := excess_eq (mass b) (mass c)
  rw [excess, optimal_score] at hs
  unfold mass at hs ⊢
  linarith only [he, hs]

/-- An evaluation record after a prefix of reports. The device itself
uses only the index to determine its estimate and signed quantity. -/
structure Decision where
  posterior : State
  estimate : State
  quantity : ℝ

def sizingGap (f : ℝ) (d : Decision) :=
  loss f (mass d.posterior) d.quantity - net f (mass d.posterior)

def scoreGap (d : Decision) := excess (mass d.posterior) (mass d.estimate)

def forecastRisk (d : Decision) := score (mass d.posterior) (drift (mass d.estimate))

variable (f w : ℝ) (k : State → Intensity) (n : ℕ) (hn : 0 < n) (b : State)

def decision (ys : List Bool) : Decision :=
  let T := device f w k n hn
  let j := run T (index n b) ys
  ⟨(ys.foldl (evolve f w T) (b, index n b)).1, point n hn j, (T.action j).2⟩

theorem path_bound (hf : 0 ≤ f) (ys : List Bool) :
    let d := decision f w k n hn b ys
    4 * sizingGap f d ≤ scoreGap d ∧
    scoreGap d ≤ 4 * radius n ^ 2 ∧ forecastRisk d ≤ 1 + 4 * radius n ^ 2 := by
  intro d
  have h : dist d.posterior d.estimate ≤ radius n := by
    have h := track f w k n hn (b, index n b) (start n hn b) ys
    dsimp only at h
    rw [report_index] at h
    exact h
  have hg : scoreGap d ≤ 4 * radius n ^ 2 := by
    rw [scoreGap, excess_eq]
    rw [SensorStability.belief_dist] at h
    have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at ht
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  exact ⟨(fee_calibration f (mass d.posterior) (mass d.estimate) hf).2, hg,
    (score_bound _ _ (mass_mem d.posterior)).trans (add_le_add le_rfl hg)⟩

/-- Sum the conditional assessments just before each next report. This
bound holds for every word and does not average over the word itself. -/
theorem trajectory (hf : 0 ≤ f) (ys : List Bool) :
    let d := fun t ↦ decision f w k n hn b (ys.take t)
    4 * (∑ t ∈ range ys.length, sizingGap f (d t)) ≤
      ∑ t ∈ range ys.length, scoreGap (d t) ∧
    (∑ t ∈ range ys.length, scoreGap (d t)) ≤ ys.length * (4 * radius n ^ 2) ∧
    (∑ t ∈ range ys.length, forecastRisk (d t)) ≤ ys.length * (1 + 4 * radius n ^ 2) := by
  intro d
  have h (t : ℕ) := path_bound f w k n hn b hf (ys.take t)
  rw [mul_sum]
  refine ⟨sum_le_sum (fun t _ ↦ (h t).1), ?_, ?_⟩
  · apply (sum_le_sum (s := range ys.length) (fun t _ ↦ (h t).2.1)).trans_eq
    rw [sum_const, card_range, nsmul_eq_mul]
  · apply (sum_le_sum (s := range ys.length) (fun t _ ↦ (h t).2.2)).trans_eq
    rw [sum_const, card_range, nsmul_eq_mul]

theorem free_trajectory (ys : List Bool) :
    let d := fun t ↦ decision 0 w k n hn b (ys.take t)
    (∑ t ∈ range ys.length, scoreGap (d t)) =
      4 * (∑ t ∈ range ys.length, sizingGap 0 (d t)) := by
  intro d
  rw [mul_sum]
  exact sum_congr rfl fun t _ ↦ free_calibration (mass (d t).posterior) (mass (d t).estimate)

end

end FilterActions.MarketCalibration
