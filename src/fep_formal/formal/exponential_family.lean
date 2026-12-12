module
public import FepSketches.decision_risk
public import FepSketches.information_geometry

public import FepSketches.finite_information

@[expose] public section

/-!
# Finite scalar exponential families

This module develops the smooth one-parameter geometry of a finite
exponential family.  The carrier is finite and nonempty, base weights are
strictly positive, and all logarithmic identities retain that support
hypothesis through the family structure.
-/

namespace FEP.ExponentialFamily

open FEP FEP.FiniteInformation Finset
open scoped BigOperators

variable {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]

/-- Positive base weights and one real-valued sufficient statistic. -/
structure ScalarExponentialFamily (Outcome : Type*) [Fintype Outcome] where
  base : Outcome → ℝ
  base_pos : ∀ outcome, 0 < base outcome
  statistic : Outcome → ℝ

namespace ScalarExponentialFamily

/-- Unnormalized exponential-family mass. -/
noncomputable def weight (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) (outcome : Outcome) : ℝ :=
  family.base outcome * Real.exp (parameter * family.statistic outcome)

/-- The `order`-th unnormalized statistic moment. -/
noncomputable def weightedMoment (family : ScalarExponentialFamily Outcome)
    (order : ℕ) (parameter : ℝ) : ℝ :=
  ∑ outcome,
    family.weight parameter outcome * family.statistic outcome ^ order

/-- Finite partition function. -/
noncomputable def partition (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) : ℝ :=
  family.weightedMoment 0 parameter

/-- Log-partition potential. -/
noncomputable def logPartition (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) : ℝ :=
  Real.log (family.partition parameter)

omit [Nonempty Outcome] in
theorem weight_pos (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) (outcome : Outcome) :
    0 < family.weight parameter outcome :=
  mul_pos (family.base_pos outcome) (Real.exp_pos _)

theorem partition_pos (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) : 0 < family.partition parameter := by
  classical
  exact Finset.sum_pos (fun outcome _ ↦ by
    simpa [partition, weightedMoment, weight] using
      family.weight_pos parameter outcome) Finset.univ_nonempty

/-- The normalized finite exponential-family law. -/
noncomputable def law (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) : FiniteLaw Outcome where
  mass outcome := family.weight parameter outcome / family.partition parameter
  nonneg outcome := div_nonneg (family.weight_pos parameter outcome).le
    (family.partition_pos parameter).le
  sum_one := by
    rw [← Finset.sum_div]
    simpa [partition, weightedMoment] using
      div_self (ne_of_gt (family.partition_pos parameter))

theorem law_pos (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) (outcome : Outcome) :
    0 < family.law parameter outcome :=
  div_pos (family.weight_pos parameter outcome)
    (family.partition_pos parameter)

/-- Mean (expectation) coordinate of the sufficient statistic. -/
noncomputable def mean (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) : ℝ :=
  family.weightedMoment 1 parameter / family.partition parameter

theorem mean_eq_expectation (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) :
    family.mean parameter =
      ∑ outcome, family.law parameter outcome * family.statistic outcome := by
  classical
  calc
    family.mean parameter =
        (∑ outcome,
          family.weight parameter outcome * family.statistic outcome) /
            family.partition parameter := by
      simp [mean, weightedMoment]
    _ = ∑ outcome,
          (family.weight parameter outcome * family.statistic outcome) /
            family.partition parameter := by
      rw [Finset.sum_div]
    _ = ∑ outcome,
          family.law parameter outcome * family.statistic outcome := by
      apply Finset.sum_congr rfl
      intro outcome _
      simp only [law]
      ring

/-- Centered score of the scalar natural parameter. -/
noncomputable def score (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) (outcome : Outcome) : ℝ :=
  family.statistic outcome - family.mean parameter

/-- Variance of the sufficient statistic under the normalized family. -/
noncomputable def variance (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) : ℝ :=
  ∑ outcome,
    family.law parameter outcome * family.score parameter outcome ^ 2

/-- Scalar Fisher information as expected squared score. -/
noncomputable def fisher (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) : ℝ :=
  family.variance parameter

omit [Nonempty Outcome] in
theorem score_eq_statistic_sub_mean
    (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) (outcome : Outcome) :
    family.score parameter outcome =
      family.statistic outcome - family.mean parameter :=
  rfl

theorem mean_score_zero (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) :
    ∑ outcome,
      family.law parameter outcome * family.score parameter outcome = 0 := by
  classical
  calc
    (∑ outcome,
        family.law parameter outcome * family.score parameter outcome) =
        (∑ outcome,
          family.law parameter outcome * family.statistic outcome) -
          family.mean parameter *
            ∑ outcome, family.law parameter outcome := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro outcome _
      rw [score]
      ring
    _ = family.mean parameter - family.mean parameter * 1 := by
      rw [← family.mean_eq_expectation parameter,
        (family.law parameter).sum_one]
    _ = 0 := by ring

theorem fisher_eq_variance (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) :
    family.fisher parameter = family.variance parameter :=
  rfl

theorem variance_eq_rawMoment (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) :
    family.variance parameter =
      family.weightedMoment 2 parameter / family.partition parameter -
        family.mean parameter ^ 2 := by
  classical
  have hSecond :
      (∑ outcome,
          family.law parameter outcome * family.statistic outcome ^ 2) =
        family.weightedMoment 2 parameter / family.partition parameter := by
    calc
      (∑ outcome,
          family.law parameter outcome * family.statistic outcome ^ 2) =
          ∑ outcome,
            (family.weight parameter outcome *
              family.statistic outcome ^ 2) / family.partition parameter := by
        apply Finset.sum_congr rfl
        intro outcome _
        simp only [law]
        ring
      _ = family.weightedMoment 2 parameter / family.partition parameter := by
        rw [weightedMoment, Finset.sum_div]
  calc
    family.variance parameter = ∑ outcome,
        (family.law parameter outcome * family.statistic outcome ^ 2 -
          2 * family.mean parameter *
            (family.law parameter outcome * family.statistic outcome) +
          family.mean parameter ^ 2 * family.law parameter outcome) := by
      rw [variance]
      apply Finset.sum_congr rfl
      intro outcome _
      rw [score]
      ring
    _ =
        (∑ outcome,
          family.law parameter outcome * family.statistic outcome ^ 2) -
          2 * family.mean parameter *
            (∑ outcome,
              family.law parameter outcome * family.statistic outcome) +
          family.mean parameter ^ 2 *
            ∑ outcome, family.law parameter outcome := by
      rw [Finset.mul_sum, Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = family.weightedMoment 2 parameter / family.partition parameter -
        2 * family.mean parameter * family.mean parameter +
          family.mean parameter ^ 2 * 1 := by
      rw [hSecond, ← family.mean_eq_expectation parameter,
        (family.law parameter).sum_one]
    _ = family.weightedMoment 2 parameter / family.partition parameter -
        family.mean parameter ^ 2 := by ring

omit [Nonempty Outcome] in
/-- Differentiating a finite weighted moment raises its statistic order. -/
theorem weightedMoment_hasDerivAt
    (family : ScalarExponentialFamily Outcome)
    (order : ℕ) (parameter : ℝ) :
    HasDerivAt (family.weightedMoment order)
      (family.weightedMoment (order + 1) parameter) parameter := by
  classical
  unfold weightedMoment weight
  apply HasDerivAt.fun_sum
  intro outcome _
  simpa only [Function.id_def, one_mul, pow_succ, mul_assoc, mul_comm,
    mul_left_comm] using
      (((hasDerivAt_id parameter).mul_const
        (family.statistic outcome)).exp.const_mul
          (family.base outcome)).mul_const
        (family.statistic outcome ^ order)

omit [Nonempty Outcome] in
theorem partition_hasDerivAt (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) :
    HasDerivAt family.partition (family.weightedMoment 1 parameter)
      parameter := by
  change HasDerivAt (family.weightedMoment 0)
    (family.weightedMoment 1 parameter) parameter
  simpa using family.weightedMoment_hasDerivAt 0 parameter

/-- The log-partition derivative is the mean sufficient statistic. -/
theorem logPartition_hasDerivAt
    (family : ScalarExponentialFamily Outcome) (parameter : ℝ) :
    HasDerivAt family.logPartition (family.mean parameter) parameter := by
  change HasDerivAt (fun candidate ↦ Real.log (family.partition candidate))
    (family.weightedMoment 1 parameter / family.partition parameter) parameter
  simpa only using
    (family.partition_hasDerivAt parameter).log
      (ne_of_gt (family.partition_pos parameter))

/-- The mean-coordinate derivative is the statistic variance. -/
theorem mean_hasDerivAt (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) :
    HasDerivAt family.mean (family.variance parameter) parameter := by
  have hMoment :
      HasDerivAt (family.weightedMoment 1)
        (family.weightedMoment 2 parameter) parameter := by
    simpa using family.weightedMoment_hasDerivAt 1 parameter
  have hPartition := family.partition_hasDerivAt parameter
  have hQuotient := hMoment.div hPartition
    (ne_of_gt (family.partition_pos parameter))
  change HasDerivAt (family.weightedMoment 1 / family.partition)
    (family.variance parameter) parameter
  apply hQuotient.congr_deriv
  rw [family.variance_eq_rawMoment parameter, mean]
  field_simp [ne_of_gt (family.partition_pos parameter)]

/-- Pointwise law derivative equals mass times centered score. -/
theorem law_hasDerivAt (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) (outcome : Outcome) :
    HasDerivAt (fun candidate ↦ family.law candidate outcome)
      (family.law parameter outcome * family.score parameter outcome)
      parameter := by
  have hWeight :
      HasDerivAt (fun candidate ↦ family.weight candidate outcome)
        (family.weight parameter outcome * family.statistic outcome)
        parameter := by
    simpa only [weight, Function.id_def, one_mul, mul_assoc] using
      ((hasDerivAt_id parameter).mul_const
        (family.statistic outcome)).exp.const_mul (family.base outcome)
  have hQuotient := hWeight.div (family.partition_hasDerivAt parameter)
    (ne_of_gt (family.partition_pos parameter))
  change HasDerivAt
    ((fun candidate ↦ family.weight candidate outcome) / family.partition)
    ((family.weight parameter outcome / family.partition parameter) *
      (family.statistic outcome -
        family.weightedMoment 1 parameter / family.partition parameter))
    parameter
  apply hQuotient.congr_deriv
  field_simp [ne_of_gt (family.partition_pos parameter)]

/-- Supported log density has the canonical affine form. -/
theorem log_law_eq (family : ScalarExponentialFamily Outcome)
    (parameter : ℝ) (outcome : Outcome) :
    Real.log (family.law parameter outcome) =
      Real.log (family.base outcome) +
        parameter * family.statistic outcome -
          family.logPartition parameter := by
  rw [law, FiniteLaw.coe_mass,
    Real.log_div (ne_of_gt (family.weight_pos parameter outcome))
      (ne_of_gt (family.partition_pos parameter)),
    weight,
    Real.log_mul (ne_of_gt (family.base_pos outcome))
      (Real.exp_ne_zero _), Real.log_exp]
  rfl

/-- The log-density ratio is affine in the sufficient statistic. -/
theorem logDensityRatio_eq (family : ScalarExponentialFamily Outcome)
    (left right : ℝ) (outcome : Outcome) :
    Real.log
        (family.law left outcome / family.law right outcome) =
      (left - right) * family.statistic outcome -
        (family.logPartition left - family.logPartition right) := by
  rw [Real.log_div (ne_of_gt (family.law_pos left outcome))
    (ne_of_gt (family.law_pos right outcome)),
    family.log_law_eq left outcome, family.log_law_eq right outcome]
  ring

/-- Supported finite KL written as an expected log-density ratio. -/
noncomputable def logRatioKL (family : ScalarExponentialFamily Outcome)
    (left right : ℝ) : ℝ :=
  ∑ outcome, family.law left outcome *
    Real.log (family.law left outcome / family.law right outcome)

/-- Bregman divergence of `logPartition`, oriented as `KL(p_left || p_right)`. -/
noncomputable def logPartitionBregman
    (family : ScalarExponentialFamily Outcome) (left right : ℝ) : ℝ :=
  family.logPartition right - family.logPartition left -
    family.mean left * (right - left)

theorem logRatioKL_eq_logPartitionBregman
    (family : ScalarExponentialFamily Outcome) (left right : ℝ) :
    family.logRatioKL left right =
      family.logPartitionBregman left right := by
  classical
  rw [logRatioKL]
  simp_rw [family.logDensityRatio_eq left right]
  calc
    (∑ outcome,
        family.law left outcome *
          ((left - right) * family.statistic outcome -
            (family.logPartition left - family.logPartition right))) =
        (left - right) *
            (∑ outcome,
              family.law left outcome * family.statistic outcome) -
          (family.logPartition left - family.logPartition right) *
            ∑ outcome, family.law left outcome := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro outcome _
      ring
    _ = (left - right) * family.mean left -
        (family.logPartition left - family.logPartition right) * 1 := by
      rw [← family.mean_eq_expectation left, (family.law left).sum_one]
    _ = family.logPartitionBregman left right := by
      unfold logPartitionBregman
      ring

theorem finiteKL_eq_logRatioKL
    (family : ScalarExponentialFamily Outcome) (left right : ℝ) :
    finiteKL (family.law left) (family.law right) =
      family.logRatioKL left right := by
  rw [finiteKL_eq_crossEntropy_sub_entropy _ _ (family.law_pos right)]
  simp only [crossEntropy, entropy, logRatioKL]
  simp_rw [Real.negMulLog_eq_neg,
    Real.log_div (ne_of_gt (family.law_pos left _))
      (ne_of_gt (family.law_pos right _))]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro outcome _
  ring

/-- Full-support finite KL equals the log-partition Bregman divergence. -/
theorem finiteKL_eq_logPartitionBregman
    (family : ScalarExponentialFamily Outcome) (left right : ℝ) :
    finiteKL (family.law left) (family.law right) =
      family.logPartitionBregman left right := by
  rw [family.finiteKL_eq_logRatioKL left right,
    family.logRatioKL_eq_logPartitionBregman left right]

/-- Positive variance on an interval makes the mean coordinate strictly
monotone on that interval. -/
theorem meanParameter_strictMono (family : ScalarExponentialFamily Outcome)
    {lower upper : ℝ}
    (hVariance : ∀ parameter ∈ Set.Icc lower upper,
      0 < family.variance parameter) :
    StrictMonoOn family.mean (Set.Icc lower upper) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := family.variance)
    (convex_Icc lower upper) ?_ ?_ ?_
  · intro parameter _
    exact (family.mean_hasDerivAt parameter).continuousAt.continuousWithinAt
  · intro parameter _
    exact (family.mean_hasDerivAt parameter).hasDerivWithinAt
  · intro parameter hParameter
    exact hVariance parameter (interior_subset hParameter)

theorem meanParameter_injectiveOn (family : ScalarExponentialFamily Outcome)
    {lower upper : ℝ}
    (hVariance : ∀ parameter ∈ Set.Icc lower upper,
      0 < family.variance parameter) :
    Set.InjOn family.mean (Set.Icc lower upper) :=
  (family.meanParameter_strictMono hVariance).injOn

/-! ## Concrete three-state nondegeneracy and constant boundary -/

def threeStateStatistic : Fin 3 → ℝ := ![0, 1, 2]

noncomputable def threeStateFamily : ScalarExponentialFamily (Fin 3) where
  base _ := 1
  base_pos _ := by norm_num
  statistic := threeStateStatistic

theorem threeState_variance_zero : threeStateFamily.variance 0 = 2 / 3 := by
  norm_num [variance, score, mean, weightedMoment, partition, law, weight,
    threeStateFamily, threeStateStatistic, Fin.sum_univ_succ]

theorem threeState_variance_zero_pos : 0 < threeStateFamily.variance 0 := by
  rw [threeState_variance_zero]
  norm_num

noncomputable def constantStatisticFamily
    (base : Outcome → ℝ) (hBase : ∀ outcome, 0 < base outcome)
    (constant : ℝ) : ScalarExponentialFamily Outcome where
  base := base
  base_pos := hBase
  statistic _ := constant

theorem constantStatistic_variance_zero
    (base : Outcome → ℝ) (hBase : ∀ outcome, 0 < base outcome)
    (constant parameter : ℝ) :
    (constantStatisticFamily base hBase constant).variance parameter = 0 := by
  have hMean :
      (constantStatisticFamily base hBase constant).mean parameter = constant := by
    rw [mean_eq_expectation]
    calc
      (∑ outcome,
          (constantStatisticFamily base hBase constant).law parameter outcome *
            constant) =
          constant * ∑ outcome,
            (constantStatisticFamily base hBase constant).law parameter outcome := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro outcome _
        ring
      _ = constant := by
        rw [((constantStatisticFamily base hBase constant).law parameter).sum_one,
          mul_one]
  rw [variance]
  apply Finset.sum_eq_zero
  intro outcome _
  rw [score, hMean]
  simp [constantStatisticFamily]

/-! ## From a single Fisher equality to statistical sufficiency -/

open FEP.InformationGeometry FEP.DecisionRisk

variable {Y : Type*} [Fintype Y]

noncomputable def familyScoreModel (F : ScalarExponentialFamily Outcome) (t : ℝ) :
    ScoreModel Outcome 1 where
  law := F.law t
  score x _ := F.score t x
  centered _ := F.mean_score_zero t

noncomputable def observedFisher (F : ScalarExponentialFamily Outcome)
    (K : FiniteKernel Outcome Y) (t : ℝ) : ℝ :=
  fisherMetric (outputModel (F.familyScoreModel t) K) (fun _ ↦ 1) (fun _ ↦ 1)

theorem familyScore_fisher (F : ScalarExponentialFamily Outcome) (t : ℝ) :
    F.fisher t = fisherMetric (F.familyScoreModel t) (fun _ ↦ 1) (fun _ ↦ 1) := by
  simp [fisher, variance, fisherMetric, scorePairing, familyScoreModel,
    pow_two, mul_assoc]

theorem observed_log_deriv (F : ScalarExponentialFamily Outcome)
    (K : FiniteKernel Outcome Y) (t : ℝ) (y : Y) (hy : 0 < K.predictive (F.law t) y) :
    HasDerivAt (fun a ↦ Real.log (K.predictive (F.law a) y))
      (outputScore (F.familyScoreModel t) K y 0) t := by
  have h : HasDerivAt (fun a ↦ K.predictive (F.law a) y)
      (∑ x, F.law t x * K x y * F.score t x) t := by
    simp only [FiniteKernel.predictive_mass]
    apply HasDerivAt.fun_sum
    intro x _
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (F.law_hasDerivAt t x).mul_const (K x y)
  exact h.log hy.ne'

omit [Nonempty Outcome] in
def FiberConstant (F : ScalarExponentialFamily Outcome) (K : FiniteKernel Outcome Y) :
    Prop :=
  ∀ y x z, 0 < K x y → 0 < K z y → F.statistic x = F.statistic z

theorem fisher_eq_iff_fiber (F : ScalarExponentialFamily Outcome)
    (K : FiniteKernel Outcome Y) (t : ℝ) :
    F.fisher t = F.observedFisher K t ↔ F.FiberConstant K := by
  rw [familyScore_fisher, observedFisher, fisher_channel_eq_iff]
  simp only [scorePairing, Fin.sum_univ_one, familyScoreModel, mul_one, score,
    sub_left_inj, FiberConstant]
  constructor
  · intro h y x z hx hz
    exact h y x z (mul_pos (F.law_pos t x) hx) (mul_pos (F.law_pos t z) hz)
  · intro h y x z hx hz
    exact h y x z (pos_of_mul_pos_right hx (F.law_pos t x).le)
      (pos_of_mul_pos_right hz (F.law_pos t z).le)

omit [Nonempty Outcome] in
private theorem posterior_eq_iff_ratio
    (p q : FiniteLaw Outcome) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (K : FiniteKernel Outcome Y) :
    finiteKL p q = finiteKL (K.predictive p) (K.predictive q) ↔
      ∀ y x z, 0 < K x y → 0 < K z y → p x / q x = p z / q z := by
  rw [finiteKL_eq_iff_posterior p q K (fun x _ ↦ hq x) (fun _ ↦ p) (fun _ ↦ q)]
  have support (r : FiniteLaw Outcome) (hr : ∀ i, 0 < r i)
      (y : Y) (x : Outcome) (hx : 0 < K x y) : 0 < K.predictive r y :=
    lt_of_lt_of_le (mul_pos (hr x) hx) (Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (r.nonneg i) (K.nonneg i y)) (mem_univ x))
  constructor
  · intro h y x z hx hz
    have hy := support p hp y x hx
    have hq' := support q hq y x hx
    have hr (i : Outcome) (hi : 0 < K i y) :
        p i / q i = K.predictive p y / K.predictive q y := by
      have he := congrArg (fun r : FiniteLaw Outcome ↦ r i) (h y hy)
      simp only [FiniteKernel.row, bayesReverse, dite_eq_left hy, dite_eq_left hq',
        FiniteKernel.posterior] at he
      apply (div_eq_div_iff (hq i).ne' hq'.ne').mpr
      apply mul_right_cancel₀ hi.ne'
      have he' := (div_eq_div_iff hy.ne' hq'.ne').mp he
      simpa only [mul_comm, mul_left_comm, mul_assoc] using he'
    exact (hr x hx).trans (hr z hz).symm
  · intro h y hy
    have hq' := predictive_relativeSupport p q K (fun x _ ↦ hq x) y hy.ne'
    apply FiniteLaw.ext_mass
    funext x
    simp only [FiniteKernel.row, bayesReverse, dite_eq_left hy, dite_eq_left hq',
      FiniteKernel.posterior]
    apply (div_eq_div_iff hy.ne' hq'.ne').mpr
    rw [FiniteKernel.predictive_mass, FiniteKernel.predictive_mass, Finset.mul_sum,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hx : K x y = 0
    · simp [hx]
    by_cases hz : K z y = 0
    · simp [hz]
    have he := (div_eq_div_iff (hq x).ne' (hq z).ne').mp
      (h y x z (lt_of_le_of_ne (K.nonneg x y) (Ne.symm hx))
        (lt_of_le_of_ne (K.nonneg z y) (Ne.symm hz)))
    calc
      _ = p x * q z * (K x y * K z y) := by ring
      _ = _ := by rw [he]; ring

theorem fiber_iff_kl (F : ScalarExponentialFamily Outcome) (K : FiniteKernel Outcome Y) :
    F.FiberConstant K ↔ ∀ t s : ℝ,
      finiteKL (F.law t) (F.law s) =
        finiteKL (K.predictive (F.law t)) (K.predictive (F.law s)) := by
  constructor
  · intro h t s
    apply (posterior_eq_iff_ratio _ _ (F.law_pos t) (F.law_pos s) K).mpr
    intro y x z hx hz
    have he : Real.log (F.law t x / F.law s x) = Real.log (F.law t z / F.law s z) := by
      rw [F.logDensityRatio_eq t s, F.logDensityRatio_eq t s, h y x z hx hz]
    exact Real.log_injOn_pos (div_pos (F.law_pos t x) (F.law_pos s x))
      (div_pos (F.law_pos t z) (F.law_pos s z)) he
  · intro h y x z hx hz
    have he := (posterior_eq_iff_ratio _ _ (F.law_pos 1) (F.law_pos 0) K).mp
      (h 1 0) y x z hx hz
    have hl := congrArg Real.log he
    rw [F.logDensityRatio_eq, F.logDensityRatio_eq] at hl
    linarith

/-- A posterior based at zero reverses the channel simultaneously at
all parameters. A general smooth model need not have this property. -/
theorem fiber_reverse (F : ScalarExponentialFamily Outcome) (K : FiniteKernel Outcome Y)
    (h : F.FiberConstant K) (t : ℝ) :
    (bayesReverse (F.law 0) K (fun _ ↦ F.law 0)).predictive (K.predictive (F.law t)) =
      F.law t :=
  (finiteKL_eq_iff_bayesReverse _ _ K (fun x _ ↦ F.law_pos 0 x) _).mp
    ((F.fiber_iff_kl K).mp h t 0)

theorem fisher_sufficiency (F : ScalarExponentialFamily Outcome)
    (K : FiniteKernel Outcome Y) :
    ((∃ t, F.fisher t = F.observedFisher K t) ↔ F.FiberConstant K) ∧
    (F.FiberConstant K ↔ ∃ R : FiniteKernel Y Outcome,
      ∀ t, R.predictive (K.predictive (F.law t)) = F.law t) ∧
    (F.FiberConstant K ↔ ∀ t s, finiteKL (F.law t) (F.law s) =
      finiteKL (K.predictive (F.law t)) (K.predictive (F.law s))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, F.fiber_iff_kl K⟩
  · rintro ⟨t, ht⟩
    exact (F.fisher_eq_iff_fiber K t).mp ht
  · exact fun h ↦ ⟨0, (F.fisher_eq_iff_fiber K 0).mpr h⟩
  · exact fun h ↦ ⟨_, F.fiber_reverse K h⟩
  · rintro ⟨R, hr⟩
    apply (F.fiber_iff_kl K).mpr
    intro t s
    exact (finiteKL_eq_iff_common_reverse _ _ K (fun x _ ↦ F.law_pos s x)).mpr
      ⟨R, hr t, hr s⟩

/-! ### A lossless merge, a lossy merge and a smooth counterexample -/

noncomputable def repeatedStatistic : ScalarExponentialFamily (Fin 3) where
  base _ := 1
  base_pos _ := one_pos
  statistic := ![0, 0, 1]

def poolLastTwo : FiniteKernel (Fin 3) (Fin 3) :=
  FiniteKernel.deterministic fun i ↦ if i = 0 then 0 else 1

theorem repeatedStatistic_comparison (t : ℝ) :
    repeatedStatistic.fisher t = repeatedStatistic.observedFisher poolFirstTwo t ∧
      repeatedStatistic.observedFisher poolLastTwo t < repeatedStatistic.fisher t := by
  constructor
  · apply (repeatedStatistic.fisher_eq_iff_fiber _ t).mpr
    intro y x z hx hz
    fin_cases y <;> fin_cases x <;> fin_cases z <;>
      norm_num [poolFirstTwo, FiniteKernel.deterministic, repeatedStatistic] at *
  · have hl := fisher_channel_le (repeatedStatistic.familyScoreModel t) poolLastTwo
      (fun _ ↦ 1)
    rw [← familyScore_fisher] at hl
    refine lt_of_le_of_ne hl (fun he ↦ ?_)
    have h := (repeatedStatistic.fisher_eq_iff_fiber poolLastTwo t).mp he.symm
    have hf := h 1 1 2 (by norm_num [poolLastTwo, FiniteKernel.deterministic])
      (by norm_num [poolLastTwo, FiniteKernel.deterministic])
    norm_num [repeatedStatistic] at hf

/-- A quadratic perturbation entirely within the merged fiber. -/
noncomputable def curveMass (t : ℝ) : Fin 3 → ℝ :=
  ![1 / 3 + t + t ^ 2, 1 / 3 + t - t ^ 2, 1 / 3 - 2 * t]

theorem curveMass_pos (t : ℝ) (ht : |t| < 1 / 12) (i : Fin 3) : 0 < curveMass t i := by
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  have hs := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)
  fin_cases i <;> norm_num [curveMass] <;> nlinarith [sq_nonneg t]

noncomputable def curveLaw (t : ℝ) (ht : |t| < 1 / 12) : FiniteLaw (Fin 3) where
  mass := curveMass t
  nonneg i := (curveMass_pos t ht i).le
  sum_one := by norm_num [curveMass, Fin.sum_univ_three]; ring

noncomputable def curveScoreAtZero : ScoreModel (Fin 3) 1 where
  law := curveLaw 0 (by norm_num)
  score i _ := ![(3 : ℝ), 3, -6] i
  centered _ := by norm_num [curveLaw, curveMass, Fin.sum_univ_three]

theorem curve_log_deriv (i : Fin 3) :
    HasDerivAt (fun t ↦ Real.log (curveMass t i)) (curveScoreAtZero.score i 0) 0 := by
  have h : HasDerivAt (fun t ↦ curveMass t i) (![(1 : ℝ), 1, -2] i) 0 := by
    have ht := hasDerivAt_id (0 : ℝ)
    fin_cases i
    · simpa [curveMass, Function.id_def, Pi.add_def, Pi.sub_def, Pi.pow_def, one_div] using ((ht.const_add ((3 : ℝ)⁻¹)).add (ht.pow 2))
    · simpa [curveMass, Function.id_def, Pi.add_def, Pi.sub_def, Pi.pow_def, one_div] using ((ht.const_add ((3 : ℝ)⁻¹)).sub (ht.pow 2))
    · simpa [curveMass, Function.id_def, Pi.add_def, Pi.sub_def, Pi.pow_def, one_div] using (ht.const_mul 2).const_sub ((3 : ℝ)⁻¹)
  apply (h.log (curveMass_pos 0 (by norm_num) i).ne').congr_deriv
  fin_cases i <;> norm_num [curveMass, curveScoreAtZero]

theorem curve_fisher_preserved :
    let v := fun _ : Fin 1 ↦ (1 : ℝ)
    fisherMetric curveScoreAtZero v v = 18 ∧
      fisherMetric curveScoreAtZero v v =
        fisherMetric (outputModel curveScoreAtZero poolFirstTwo) v v := by
  constructor
  · norm_num [fisherMetric, scorePairing, curveScoreAtZero, curveLaw, curveMass,
      Fin.sum_univ_three, Fin.sum_univ_one]
  · apply (fisher_channel_eq_iff _ _ _).mpr
    intro y x z hx hz
    fin_cases y <;> fin_cases x <;> fin_cases z <;>
      norm_num [scorePairing, curveScoreAtZero, curveLaw, curveMass, poolFirstTwo,
        FiniteKernel.deterministic] at *

/-- At symmetric parameters the output midpoint is exact. The input midpoint
is displaced by the quadratic perturbation, ruling out a common linear inverse. -/
theorem curve_no_common_reverse :
    ¬ ∃ R : FiniteKernel (Fin 3) (Fin 3),
      ∀ t (ht : |t| < 1 / 12),
        R.predictive (poolFirstTwo.predictive (curveLaw t ht)) = curveLaw t ht := by
  rintro ⟨R, hr⟩
  have ht (t : ℝ) (h : |t| < 1 / 12) :
      (2 / 3 + 2 * t) * R 0 0 + (1 / 3 - 2 * t) * R 1 0 = 1 / 3 + t + t ^ 2 := by
    have he := congrArg (fun p : FiniteLaw (Fin 3) ↦ p 0) (hr t h)
    norm_num [FiniteKernel.predictive_mass, curveLaw, curveMass, poolFirstTwo,
      FiniteKernel.deterministic, Fin.sum_univ_three] at he
    linarith
  linarith [ht 0 (by norm_num), ht (1 / 24) (by norm_num), ht (-(1 / 24)) (by norm_num)]

end ScalarExponentialFamily

end FEP.ExponentialFamily
