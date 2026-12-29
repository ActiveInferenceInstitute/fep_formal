module
public import FepSketches.native_blanket
public import FepSketches.finite_information
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Decision.BayesEstimator
public import Mathlib.Probability.Decision.Risk.Basic

@[expose] public section

/-!
# Native information and Bayesian decision risk

This module connects the repository's normalized finite laws to Mathlib's
extended-real Kullback--Leibler divergence and decision-risk APIs.  Native KL
statements retain absolute-continuity and `ℝ≥0∞` boundaries.  Proper
logarithmic-score risk remains ordered by the truth and reported laws; it is
not identified with an oppositely ordered variational KL term.
-/

namespace FEP.DecisionRisk

open FEP FEP.FiniteInformation FEP.NativeBlanket
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

noncomputable section

section FiniteKLBridge

variable {α : Type*} [Fintype α] [MeasurableSpace α]
  [DiscreteMeasurableSpace α]

/-- Relative support suffices for the density-ratio construction.  Shared
zero-mass atoms contribute zero; only mass placed outside reference support
is excluded. -/
theorem embeddedLaw_withDensity_ratio_of_relativeSupport (p q : FiniteLaw α)
    (hsupport : ∀ x, p x ≠ 0 → 0 < q x) :
    (embeddedLaw q).withDensity
        (fun x => ENNReal.ofReal (p x / q x)) = embeddedLaw p := by
  exact FEP.FiniteInformation.finiteWeightMeasure_withDensity_ratio
    p q p.nonneg q.nonneg hsupport

/-- Native and finite KL agree under relative support, including sparse laws.
This does not identify the totalized finite value with native infinity when
the actual law charges a zero-reference atom. -/
theorem weightedDirac_klDiv_eq_finiteKL_of_relativeSupport
    (p q : FiniteLaw α) (hsupport : ∀ x, p x ≠ 0 → 0 < q x) :
    InformationTheory.klDiv (embeddedLaw p) (embeddedLaw q) =
      ENNReal.ofReal (finiteKL p q) := by
  exact FEP.FiniteInformation.klDiv_finiteWeightMeasure
    p q p.nonneg q.nonneg hsupport

/-- Under full reference support, the embedded actual law is the reference
measure tilted by the pointwise finite-law likelihood ratio. -/
theorem embeddedLaw_withDensity_ratio (p q : FiniteLaw α)
    (hq : ∀ x, 0 < q x) :
    (embeddedLaw q).withDensity
        (fun x => ENNReal.ofReal (p x / q x)) = embeddedLaw p := by
  exact embeddedLaw_withDensity_ratio_of_relativeSupport p q (fun x _ => hq x)

/-- The native weighted-Dirac KL is the `ℝ≥0∞` embedding of the repository's
real finite KL whenever the reference law has full support. -/
theorem weightedDirac_klDiv_eq_finiteKL_of_fullSupport
    (p q : FiniteLaw α) (hq : ∀ x, 0 < q x) :
    InformationTheory.klDiv (embeddedLaw p) (embeddedLaw q) =
      ENNReal.ofReal (finiteKL p q) := by
  exact weightedDirac_klDiv_eq_finiteKL_of_relativeSupport p q (fun x _ => hq x)

omit [DiscreteMeasurableSpace α] in
/-- Native KL is infinite at every failure of absolute continuity. -/
theorem weightedDirac_klDiv_eq_top_of_not_absolutelyContinuous
    (p q : FiniteLaw α) (hNotAC : ¬ embeddedLaw p ≪ embeddedLaw q) :
    InformationTheory.klDiv (embeddedLaw p) (embeddedLaw q) = ∞ :=
  InformationTheory.klDiv_of_not_ac hNotAC

/-- The exact boundary of the real-valued formula. A shared null atom
does no harm, but one unmatched atom makes native KL infinite. -/
theorem weightedDirac_klDiv_ne_top_iff (p q : FiniteLaw α) :
    InformationTheory.klDiv (embeddedLaw p) (embeddedLaw q) ≠ ∞ ↔
      ∀ x, p x ≠ 0 → 0 < q x := by
  constructor
  · intro hfinite x hx
    by_contra! hq
    apply hfinite
    apply weightedDirac_klDiv_eq_top_of_not_absolutelyContinuous
    intro hac
    have hzero : embeddedLaw q {x} = 0 := by
      rw [embeddedLaw_apply_singleton, ENNReal.ofReal_eq_zero]
      exact hq
    have := hac hzero
    rw [embeddedLaw_apply_singleton, ENNReal.ofReal_eq_zero] at this
    exact hx (le_antisymm this (p.nonneg x))
  · intro h
    rw [weightedDirac_klDiv_eq_finiteKL_of_relativeSupport p q h]
    exact ENNReal.ofReal_ne_top

/-- Disjoint Boolean point masses exercise the singular native-KL boundary. -/
theorem boolPointMass_klDiv_eq_top :
    InformationTheory.klDiv
        (embeddedLaw (FiniteLaw.pointMass true))
        (embeddedLaw (FiniteLaw.pointMass false)) = ∞ := by
  apply weightedDirac_klDiv_eq_top_of_not_absolutelyContinuous
  intro hAC
  have hReferenceZero :
      embeddedLaw (FiniteLaw.pointMass false) ({true} : Set Bool) = 0 := by
    simp [embeddedLaw_apply_singleton, FiniteLaw.pointMass]
  have hActualZero := hAC hReferenceZero
  norm_num [embeddedLaw_apply_singleton, FiniteLaw.pointMass] at hActualZero

end FiniteKLBridge

section ProperLogScore

variable {α : Type*} [Fintype α]

/-- Expected logarithmic-score risk in excess of truthful self-reporting.  The
first law is the data-generating truth and the second is the report. -/
noncomputable def properLogScoreExcessRisk
    (truth report : FiniteLaw α) : ℝ :=
  crossEntropy truth report - crossEntropy truth truth

/-- Self cross-entropy agrees with entropy, including at zero-mass atoms under
Mathlib's continuous `negMulLog` convention. -/
private theorem crossEntropy_self_eq_entropy (p : FiniteLaw α) :
    crossEntropy p p = entropy p := by
  apply Finset.sum_congr rfl
  intro x _
  rw [Real.negMulLog_eq_neg]
  ring

/-- Proper logarithmic-score excess risk is KL from the truth law to the
reported law exactly when the report is positive on the truth's support. -/
theorem properLogScore_excessRisk_eq_finiteKL_truth_report
    (truth report : FiniteLaw α)
    (hreport : ∀ x, truth x ≠ 0 → 0 < report x) :
    properLogScoreExcessRisk truth report = finiteKL truth report := by
  have hpoint : ∀ x,
      report x * InformationTheory.klFun (truth x / report x) =
        (-truth x * Real.log (report x) - Real.negMulLog (truth x)) +
          (report x - truth x) := by
    intro x
    by_cases htruth : truth x = 0
    · simp [htruth, InformationTheory.klFun_zero]
    · exact weighted_klFun_eq_log_score (hreport x htruth)
  rw [properLogScoreExcessRisk, crossEntropy_self_eq_entropy]
  symm
  simp_rw [finiteKL, hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, report.sum_one, truth.sum_one, sub_self, add_zero]
  rfl

/-! ### Executable orientation guard -/

/-- Asymmetric full-support Boolean truth law: masses `(4/7, 3/7)` on
`(false, true)`. -/
def asymmetricBoolTruth : FiniteLaw Bool where
  mass outcome := if outcome then 3 / 7 else 4 / 7
  nonneg outcome := by cases outcome <;> norm_num
  sum_one := by rw [Fintype.sum_bool]; norm_num

/-- Asymmetric full-support Boolean report law: masses `(1/7, 6/7)` on
`(false, true)`. -/
def asymmetricBoolReport : FiniteLaw Bool where
  mass outcome := if outcome then 6 / 7 else 1 / 7
  nonneg outcome := by cases outcome <;> norm_num
  sum_one := by rw [Fintype.sum_bool]; norm_num

/-- The two argument orders of finite KL are genuinely unequal, so an API
consumer cannot silently swap truth and report. -/
theorem finiteKL_asymmetric_bool :
    finiteKL asymmetricBoolTruth asymmetricBoolReport ≠
      finiteKL asymmetricBoolReport asymmetricBoolTruth := by
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogFour : Real.log 4 = 2 * Real.log 2 := by
    calc
      Real.log 4 = Real.log (2 * 2) := by norm_num
      _ = Real.log 2 + Real.log 2 :=
        Real.log_mul (by norm_num) (by norm_num)
      _ = 2 * Real.log 2 := by ring
  have hlogHalf : Real.log (1 / 2) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  have hlogQuarter : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv,
      hlogFour]
  simp only [finiteKL, Fintype.sum_bool, asymmetricBoolTruth,
    asymmetricBoolReport]
  norm_num [InformationTheory.klFun_apply]
  rw [hlogHalf, hlogFour, hlogQuarter]
  nlinarith

end ProperLogScore

section NativeMutualInformation

variable {Parameter Observation Garbled : Type*}
  {mParameter : MeasurableSpace Parameter}
  {mObservation : MeasurableSpace Observation}
  {mGarbled : MeasurableSpace Garbled}

/-- Native channel mutual information: KL from the prior--experiment joint
measure to the product of the prior and predictive measures. -/
noncomputable def nativeChannelMutualInformation
    (prior : Measure Parameter) [IsProbabilityMeasure prior]
    (experiment : Kernel Parameter Observation) [IsMarkovKernel experiment] : ℝ≥0∞ :=
  InformationTheory.klDiv (prior ⊗ₘ experiment)
    (prior.prod (experiment ∘ₘ prior))

/-- Postprocessing observations with a Markov kernel cannot increase native
channel mutual information.  The proof sends both the joint and its product
reference through the same product kernel before applying Mathlib's KL DPI. -/
theorem mutualInformation_mono_under_observationGarbling
    (prior : Measure Parameter) [IsProbabilityMeasure prior]
    (experiment : Kernel Parameter Observation) [IsMarkovKernel experiment]
    (garbling : Kernel Observation Garbled) [IsMarkovKernel garbling] :
    nativeChannelMutualInformation prior (garbling ∘ₖ experiment) ≤
      nativeChannelMutualInformation prior experiment := by
  rw [nativeChannelMutualInformation, ← Measure.parallelComp_comp_compProd,
    ← Measure.comp_assoc, Measure.prod_comp_right]
  exact InformationTheory.klDiv_comp_right_le _ _
    (Kernel.id ∥ₖ garbling)

end NativeMutualInformation

section FiniteMutualInformation

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
  [DiscreteMeasurableSpace γ]

/-- Independent finite products embed as native product measures. -/
theorem embeddedLaw_product (p : FiniteLaw α) (q : FiniteLaw β) :
    embeddedLaw (p.product q) = (embeddedLaw p).prod (embeddedLaw q) := by
  classical
  apply Measure.ext_of_singleton
  rintro ⟨x, y⟩
  rw [embeddedLaw_apply_singleton]
  change ENNReal.ofReal (p x * q y) = _
  rw [show ({(x, y)} : Set (α × β)) = {x} ×ˢ {y} by ext; simp,
    Measure.prod_prod]
  simp [ENNReal.ofReal_mul (p.nonneg x)]

omit [MeasurableSpace α] [MeasurableSpace β]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] in
/-- A positive joint atom forces both corresponding marginal atoms positive.
Thus every finite joint is relatively supported by its product marginals,
even when either marginal has unused states. -/
theorem joint_relativeSupport_productMarginals (joint : FiniteLaw (α × β)) :
    ∀ xy, joint xy ≠ 0 →
      0 < (joint.fstMarginal.product joint.sndMarginal) xy := by
  classical
  rintro ⟨x, y⟩ hmass
  have hpos : 0 < joint (x, y) :=
    lt_of_le_of_ne (joint.nonneg (x, y)) (Ne.symm hmass)
  have hfst : 0 < joint.fstMarginal x := by
    change 0 < ∑ z : β, joint (x, z)
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun z _ => joint.nonneg (x, z)) (Finset.mem_univ y))
  have hsnd : 0 < joint.sndMarginal y := by
    change 0 < ∑ z : α, joint (z, y)
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun z _ => joint.nonneg (z, y)) (Finset.mem_univ x))
  exact mul_pos hfst hsnd

/-- Finite mutual information agrees with native KL of the embedded joint
and product marginals without full-support assumptions. -/
theorem embeddedJoint_klDiv_eq_mutualInformation
    (joint : FiniteLaw (α × β)) :
    InformationTheory.klDiv (embeddedLaw joint)
        ((embeddedLaw joint.fstMarginal).prod (embeddedLaw joint.sndMarginal)) =
      ENNReal.ofReal (mutualInformation joint) := by
  rw [← embeddedLaw_product]
  exact weightedDirac_klDiv_eq_finiteKL_of_relativeSupport _ _
    (joint_relativeSupport_productMarginals joint)

omit [MeasurableSpace α] [MeasurableSpace β]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] in
/-- The first marginal of a finite channel joint is its prior. -/
theorem channelJoint_fstMarginal (prior : FiniteLaw α)
    (experiment : FiniteKernel α β) :
    (experiment.joint prior).fstMarginal = prior := by
  classical
  apply FiniteLaw.ext_mass
  funext x
  change (∑ y : β, prior x * experiment x y) = prior x
  rw [← Finset.mul_sum, experiment.sum_one, mul_one]

/-- Native channel mutual information is exactly the finite information of
the same prior-kernel joint, including deterministic experiments. -/
theorem nativeChannelMutualInformation_eq_finite
    (prior : FiniteLaw α) (experiment : FiniteKernel α β) :
    nativeChannelMutualInformation (embeddedLaw prior) (embeddedKernel experiment) =
      ENNReal.ofReal (mutualInformation (experiment.joint prior)) := by
  rw [nativeChannelMutualInformation, ← embeddedLaw_joint_eq_compProd,
    ← embeddedPredictive_eq_comp]
  have h := embeddedJoint_klDiv_eq_mutualInformation (experiment.joint prior)
  rw [channelJoint_fstMarginal] at h
  exact h

omit [MeasurableSpace α] [MeasurableSpace β]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] in
/-- Absolute continuity propagates through different kernels. Only rows
charged by the actual input need to be dominated. -/
theorem predictive_support_pair (p q : FiniteLaw α) (K L : FiniteKernel α β)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x)
    (hKL : ∀ x, p x ≠ 0 → ∀ y, K x y ≠ 0 → 0 < L x y)
    (y : β) (hy : K.predictive p y ≠ 0) : 0 < L.predictive q y := by
  classical
  have hpos : 0 < ∑ x : α, p x * K x y :=
    lt_of_le_of_ne ((K.predictive p).nonneg y) (Ne.symm hy)
  obtain ⟨x, _, hterm⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun x _ => mul_nonneg (p.nonneg x) (K.nonneg x y))).mp hpos
  obtain ⟨hx, hk⟩ := mul_ne_zero_iff.mp hterm.ne'
  exact lt_of_lt_of_le (mul_pos (hpq x hx) (hKL x hx y hk))
    (Finset.single_le_sum (fun z _ => mul_nonneg (q.nonneg z) (L.nonneg z y))
      (Finset.mem_univ x))

omit [MeasurableSpace α] [MeasurableSpace β]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] in
/-- A normalized channel preserves support containment.  Positive predictive
mass has a positive input/channel summand, which also contributes positively
under the relatively supporting reference law. -/
theorem predictive_relativeSupport (actual reference : FiniteLaw α)
    (channel : FiniteKernel α β)
    (hsupport : ∀ x, actual x ≠ 0 → 0 < reference x) :
    ∀ y, channel.predictive actual y ≠ 0 →
      0 < channel.predictive reference y := by
  exact predictive_support_pair actual reference channel channel hsupport
    (fun x _ y h => lt_of_le_of_ne (channel.nonneg x y) (Ne.symm h))

/-- Finite KL data processing under relative input support and arbitrary
normalized channels, including deterministic and sparse rows. -/
theorem finiteKL_mono_under_channel_of_relativeSupport
    (actual reference : FiniteLaw α) (channel : FiniteKernel α β)
    (hsupport : ∀ x, actual x ≠ 0 → 0 < reference x) :
    finiteKL (channel.predictive actual) (channel.predictive reference) ≤
      finiteKL actual reference := by
  have h := InformationTheory.klDiv_comp_right_le
    (embeddedLaw actual) (embeddedLaw reference) (embeddedKernel channel)
  simp only [← embeddedPredictive_eq_comp] at h
  rw [weightedDirac_klDiv_eq_finiteKL_of_relativeSupport _ _
      (predictive_relativeSupport actual reference channel hsupport),
    weightedDirac_klDiv_eq_finiteKL_of_relativeSupport _ _ hsupport] at h
  exact (ENNReal.ofReal_le_ofReal_iff (finiteKL_nonneg actual reference)).mp h

/-- Observation garbling cannot increase finite channel information.  There
are no positivity assumptions on prior atoms, experiment rows, or garbling
rows: normalization and the proved finite/native bridge supply the seam. -/
theorem finiteMutualInformation_mono_under_observationGarbling
    (prior : FiniteLaw α) (experiment : FiniteKernel α β)
    (garbling : FiniteKernel β γ) :
    mutualInformation ((FiniteKernel.comp garbling experiment).joint prior) ≤
      mutualInformation (experiment.joint prior) := by
  have h := mutualInformation_mono_under_observationGarbling
    (embeddedLaw prior) (embeddedKernel experiment) (embeddedKernel garbling)
  simp only [← embeddedKernel_comp, nativeChannelMutualInformation_eq_finite,
    nativeChannelMutualInformation_eq_finite] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mutualInformation_nonneg _)).mp h

end FiniteMutualInformation

/-! ## Sparse information loss and Bayesian recovery -/

section Recovery

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- An integrable log ratio on the actual support. The proof sums the affine
part of the KL integrand before dropping rows, including null rows. -/
private theorem sparse_log_sum (p q : FiniteLaw X)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x) :
    finiteKL p q = ∑ x, p x * (Real.log (p x) - Real.log (q x)) := by
  have affine (x : X) : q x * InformationTheory.klFun (p x / q x) =
      p x * (Real.log (p x) - Real.log (q x)) + (q x - p x) := by
    by_cases hx : p x = 0
    · simp [hx, InformationTheory.klFun_zero]
    rw [weighted_klFun_eq_log_score (hpq x hx), Real.negMulLog_eq_neg]
    ring
  simp_rw [finiteKL, affine]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, q.sum_one, p.sum_one,
    sub_self, add_zero]

/-- Relative support of the two joint laws suffices for the chain rule.
Rows of the actual prior with zero mass impose no conditional constraint. -/
theorem finiteKL_joint_chain_of_relativeSupport (p q : FiniteLaw X)
    (K L : FiniteKernel X Y)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x)
    (hKL : ∀ x, p x ≠ 0 → ∀ y, K x y ≠ 0 → 0 < L x y) :
    finiteKL (K.joint p) (L.joint q) =
      finiteKL p q + conditionalKL p K L := by
  have joint (z : X × Y) (hz : K.joint p z ≠ 0) : 0 < L.joint q z := by
    obtain ⟨hp,hk⟩ := mul_ne_zero_iff.mp hz
    exact mul_pos (hpq z.1 hp) (hKL z.1 hp z.2 hk)
  rw [sparse_log_sum _ _ joint, Fintype.sum_prod_type, sparse_log_sum p q hpq,
    conditionalKL, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p x = 0
  · simp [FiniteKernel.joint, hx]
  rw [sparse_log_sum _ _ (hKL x hx)]
  calc
    _ = ∑ y, ((p x * (Real.log (p x) - Real.log (q x))) * K x y +
        p x * (K x y * (Real.log (K x y) - Real.log (L x y)))) := by
      apply Finset.sum_congr rfl
      intro y _
      change p x * K x y * (Real.log (p x * K x y) - Real.log (q x * L x y)) = _
      by_cases hy : K x y = 0
      · simp [hy]
      rw [Real.log_mul hx hy, Real.log_mul (hpq x hx).ne' (hKL x hx y hy).ne']
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, K.sum_one, mul_one, ← Finset.mul_sum]
      rfl

/-- Bayes reversal on occupied outputs, with an independently chosen law
at each unused output. -/
def bayesReverse (p : FiniteLaw X) (K : FiniteKernel X Y)
    (fallback : Y → FiniteLaw X) : FiniteKernel Y X where
  mass y := if h : 0 < K.predictive p y then (K.posterior p y h).mass else (fallback y).mass
  nonneg y x := by
    split
    · exact (K.posterior p y _).nonneg x
    · exact (fallback y).nonneg x
  sum_one y := by
    by_cases h : 0 < K.predictive p y
    · simpa only [dite_eq_left h] using (K.posterior p y h).sum_one
    · simpa only [dite_eq_right h] using (fallback y).sum_one

/-- The reverse joint is the forward joint with exchanged coordinates, even
when the output is impossible. -/
theorem bayesReverse_joint (p : FiniteLaw X) (K : FiniteKernel X Y)
    (f : Y → FiniteLaw X) (y : Y) (x : X) :
    K.predictive p y * bayesReverse p K f y x = p x * K x y := by
  by_cases h : 0 < K.predictive p y
  · rw [mul_comm]
    simpa only [bayesReverse, dite_eq_left h] using K.posterior_mul_predictive p y h x
  have hz := le_antisymm (le_of_not_gt h) ((K.predictive p).nonneg y)
  rw [hz, zero_mul]
  exact le_antisymm (mul_nonneg (p.nonneg x) (K.nonneg x y))
    ((Finset.single_le_sum (f := fun a => p a * K a y)
      (fun a _ => mul_nonneg (p.nonneg a) (K.nonneg a y)) (Finset.mem_univ x)).trans hz.le)

/-- Every version of the reverse recovers its own prior. -/
theorem bayesReverse_recovers (p : FiniteLaw X) (K : FiniteKernel X Y)
    (f : Y → FiniteLaw X) :
    (bayesReverse p K f).predictive (K.predictive p) = p := by
  apply FiniteLaw.ext_mass
  funext x
  rw [FiniteKernel.predictive_mass]
  simp_rw [bayesReverse_joint]
  rw [← Finset.mul_sum, K.sum_one, mul_one]

/-- Domination of posterior rows is required only at actual outputs. -/
theorem reverse_support_pair (p q : FiniteLaw X) (K L : FiniteKernel X Y)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x)
    (hKL : ∀ x, p x ≠ 0 → ∀ y, K x y ≠ 0 → 0 < L x y)
    (f g : Y → FiniteLaw X)
    (y : Y) (hy : K.predictive p y ≠ 0) (x : X)
    (hx : bayesReverse p K f y x ≠ 0) : 0 < bayesReverse q L g y x := by
  have h := mul_ne_zero hy hx
  rw [bayesReverse_joint] at h
  obtain ⟨hp, hk⟩ := mul_ne_zero_iff.mp h
  apply lt_of_le_of_ne ((bayesReverse q L g).nonneg y x)
  intro hz
  have he := bayesReverse_joint q L g y x
  rw [← hz, mul_zero] at he
  exact mul_ne_zero (hpq x hp).ne' (hKL x hp y hk).ne' he.symm

/-- Factor the same joint divergence first by inputs and then by outputs.
The kernels, priors and fallback rows may all differ. -/
theorem finiteKL_kernel_balance (p q : FiniteLaw X) (K L : FiniteKernel X Y)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x)
    (hKL : ∀ x, p x ≠ 0 → ∀ y, K x y ≠ 0 → 0 < L x y)
    (f g : Y → FiniteLaw X) :
    finiteKL p q + conditionalKL p K L =
      finiteKL (K.predictive p) (L.predictive q) +
        conditionalKL (K.predictive p) (bayesReverse p K f) (bayesReverse q L g) := by
  rw [← finiteKL_joint_chain_of_relativeSupport p q K L hpq hKL,
    ← finiteKL_joint_chain_of_relativeSupport _ _ _ _
      (predictive_support_pair p q K L hpq hKL)
      (reverse_support_pair p q K L hpq hKL f g)]
  simp only [finiteKL, Fintype.sum_prod_type, FiniteKernel.joint, bayesReverse_joint]
  rw [Finset.sum_comm]

private theorem reverse_support (p q : FiniteLaw X) (K : FiniteKernel X Y)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x) (f g : Y → FiniteLaw X)
    (y : Y) (hy : K.predictive p y ≠ 0) (x : X)
    (hx : bayesReverse p K f y x ≠ 0) : 0 < bayesReverse q K g y x := by
  exact reverse_support_pair p q K K hpq
    (fun z _ w h => lt_of_le_of_ne (K.nonneg z w) (Ne.symm h)) f g y hy x hx

/-- Exact data-processing gap, independent of both sets of fallback rows. -/
theorem finiteKL_gap_eq_posterior (p q : FiniteLaw X) (K : FiniteKernel X Y)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x) (f g : Y → FiniteLaw X) :
    finiteKL p q - finiteKL (K.predictive p) (K.predictive q) =
      conditionalKL (K.predictive p) (bayesReverse p K f) (bayesReverse q K g) := by
  have h := finiteKL_kernel_balance p q K K hpq
    (fun x _ y hy => lt_of_le_of_ne (K.nonneg x y) (Ne.symm hy)) f g
  have hz : conditionalKL p K K = 0 := by simp [conditionalKL, finiteKL_self]
  linarith

/-- A null row imposes no equality constraint on conditional laws. -/
theorem conditionalKL_zero_iff_on_support (a : FiniteLaw Y) (P Q : FiniteKernel Y X) :
    conditionalKL a P Q = 0 ↔ ∀ y, 0 < a y → P.row y = Q.row y := by
  unfold conditionalKL
  constructor
  · intro h y hy
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
      mul_nonneg (a.nonneg z)
        (finiteKL_nonneg (P.row z)
          (Q.row z)))).mp h y (Finset.mem_univ y)
    exact (finiteKL_eq_zero_iff _ _).mp ((mul_eq_zero.mp hz).resolve_left hy.ne')
  · intro h
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : a y = 0
    · rw [hy, zero_mul]
    rw [h y (lt_of_le_of_ne (a.nonneg y) (Ne.symm hy)),
      finiteKL_self, mul_zero]

/-- Equality holds exactly when all actual observations give the same
posterior under both priors. Unused outputs impose no constraint. -/
theorem finiteKL_eq_iff_posterior (p q : FiniteLaw X) (K : FiniteKernel X Y)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x) (f g : Y → FiniteLaw X) :
    finiteKL p q = finiteKL (K.predictive p) (K.predictive q) ↔
      ∀ y, 0 < K.predictive p y →
        (bayesReverse p K f).row y = (bayesReverse q K g).row y := by
  rw [← sub_eq_zero, finiteKL_gap_eq_posterior p q K hpq f g,
    conditionalKL_zero_iff_on_support]

private theorem finiteKL_contract (p q : FiniteLaw X) (K : FiniteKernel X Y)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x) :
    finiteKL (K.predictive p) (K.predictive q) ≤ finiteKL p q := by
  rw [← sub_nonneg, finiteKL_gap_eq_posterior p q K hpq (fun _ => p) (fun _ => q)]
  exact conditionalKL_nonneg _ _ _

private theorem predictive_projection (p : FiniteLaw X) (K : FiniteKernel X Y)
    [DecidableEq Y] :
    (FiniteKernel.deterministic Prod.snd).predictive (K.joint p) = K.predictive p := by
  apply FiniteLaw.ext_mass
  funext y
  simp [FiniteKernel.predictive_mass, FiniteKernel.deterministic,
    Fintype.sum_prod_type, FiniteKernel.joint]

/-- The gap bounds the KL error made by reversing actual outputs with
the reference posterior. The marginalization uses the same output law. -/
theorem finiteKL_recovery_le_gap (p q : FiniteLaw X) (K : FiniteKernel X Y)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x) (g : Y → FiniteLaw X) :
    finiteKL p ((bayesReverse q K g).predictive (K.predictive p)) ≤
      finiteKL p q - finiteKL (K.predictive p) (K.predictive q) := by
  classical
  let f := fun _ : Y => p
  let a := K.predictive p
  let A := bayesReverse p K f
  let B := bayesReverse q K g
  have ha (y : Y) (hy : a y ≠ 0) : 0 < a y :=
    lt_of_le_of_ne (a.nonneg y) (Ne.symm hy)
  have h (z : Y × X) (hz : A.joint a z ≠ 0) : 0 < B.joint a z := by
    obtain ⟨hy, hx⟩ := mul_ne_zero_iff.mp hz
    exact mul_pos (ha _ hy) (reverse_support p q K hpq f g _ hy _ hx)
  have hl := finiteKL_contract _ _ (FiniteKernel.deterministic Prod.snd) h
  rw [predictive_projection, predictive_projection,
    finiteKL_joint_chain_of_relativeSupport a a A B ha (reverse_support p q K hpq f g),
    finiteKL_self, zero_add] at hl
  rw [finiteKL_gap_eq_posterior p q K hpq f g]
  unfold A a at hl
  rw [bayesReverse_recovers] at hl
  exact hl

/-- The existence of *any* common stochastic recovery suffices. This
does not require a left inverse on all input laws. -/
theorem finiteKL_eq_iff_common_reverse (p q : FiniteLaw X) (K : FiniteKernel X Y)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x) :
    finiteKL p q = finiteKL (K.predictive p) (K.predictive q) ↔
      ∃ R : FiniteKernel Y X, R.predictive (K.predictive p) = p ∧
        R.predictive (K.predictive q) = q := by
  constructor
  · intro he
    refine ⟨bayesReverse q K (fun _ => q), ?_, bayesReverse_recovers _ _ _⟩
    have h := finiteKL_recovery_le_gap p q K hpq (fun _ => q)
    rw [he, sub_self] at h
    exact ((finiteKL_eq_zero_iff _ _).mp (le_antisymm h (finiteKL_nonneg _ _))).symm
  · rintro ⟨R, hp, hq⟩
    have h := finiteKL_contract _ _ R (predictive_relativeSupport p q K hpq)
    rw [hp, hq] at h
    exact le_antisymm h (finiteKL_contract p q K hpq)

/-- The same optimality criterion holds for every version of the reference
reverse, since an actual observation cannot charge a reference-null row. -/
theorem finiteKL_eq_iff_bayesReverse (p q : FiniteLaw X) (K : FiniteKernel X Y)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x) (g : Y → FiniteLaw X) :
    finiteKL p q = finiteKL (K.predictive p) (K.predictive q) ↔
      (bayesReverse q K g).predictive (K.predictive p) = p := by
  constructor
  · intro he
    have h := finiteKL_recovery_le_gap p q K hpq g
    rw [he, sub_self] at h
    exact ((finiteKL_eq_zero_iff _ _).mp (le_antisymm h (finiteKL_nonneg _ _))).symm
  · intro hr
    exact (finiteKL_eq_iff_common_reverse p q K hpq).mpr
      ⟨_, hr, bayesReverse_recovers q K g⟩

/-- Changing a reference posterior on unused outputs has no effect even
when the input to that reverse channel is the *actual* output law. -/
theorem bayesReverse_fallback_invariant (p q : FiniteLaw X) (K : FiniteKernel X Y)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x) (f g : Y → FiniteLaw X) :
    (bayesReverse q K f).predictive (K.predictive p) =
      (bayesReverse q K g).predictive (K.predictive p) := by
  apply FiniteLaw.ext_mass
  funext x
  rw [FiniteKernel.predictive_mass, FiniteKernel.predictive_mass]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : K.predictive p y = 0
  · simp only [hy, zero_mul]
  simp only [bayesReverse, dite_eq_left (predictive_relativeSupport p q K hpq y hy)]

end Recovery

section Examples

/-- Two indistinguishable inputs and an unused third label. -/
def poolFirstTwo : FiniteKernel (Fin 3) (Fin 3) :=
  FiniteKernel.deterministic fun i => if i = 2 then 1 else 0

def poolingReference : FiniteLaw (Fin 3) where
  mass i := if i = 2 then 1/2 else 1/4
  nonneg i := by split <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]

def poolingInput (biased : Bool) : FiniteLaw (Fin 3) where
  mass i := if i = 2 then 3/4 else if biased then (if i = 0 then 1/4 else 0) else 1/8
  nonneg i := by split_ifs <;> norm_num
  sum_one := by cases biased <;> norm_num [Fin.sum_univ_succ]

private theorem pooling_supported (b : Bool) :
    ∀ i, poolingInput b i ≠ 0 → 0 < poolingReference i := by
  intro i _
  fin_cases i <;> norm_num [poolingReference]

/-- Both experiments give exactly the same observations, including an
unused label. The reference reverse recovers the balanced split exactly. -/
theorem pooling_recovery_witness :
    poolFirstTwo.predictive (poolingInput false) =
      poolFirstTwo.predictive (poolingInput true) ∧
    poolFirstTwo.predictive poolingReference 2 = 0 ∧
    ∀ g, (bayesReverse poolingReference poolFirstTwo g).predictive
      (poolFirstTwo.predictive (poolingInput false)) = poolingInput false := by
  refine ⟨?_, ?_, ?_⟩
  · apply FiniteLaw.ext_mass
    funext y
    fin_cases y <;> norm_num [FiniteKernel.predictive_mass, poolFirstTwo,
      FiniteKernel.deterministic, poolingInput, Fin.sum_univ_succ]
  · norm_num [FiniteKernel.predictive_mass, poolFirstTwo, FiniteKernel.deterministic,
      poolingReference, Fin.sum_univ_succ]
  · intro g
    rw [← finiteKL_eq_iff_bayesReverse _ _ _ (pooling_supported false)]
    rw [sparse_log_sum _ _ (pooling_supported false),
      sparse_log_sum _ _ (predictive_relativeSupport _ _ _ (pooling_supported false))]
    norm_num [FiniteKernel.predictive_mass, poolFirstTwo, FiniteKernel.deterministic,
      poolingReference, poolingInput, Fin.sum_univ_succ, Real.log_div]
    rw [show (8:ℝ) = 2^3 by norm_num, show (4:ℝ) = 2^2 by norm_num,
      Real.log_pow, Real.log_pow]
    norm_num
    ring

/-- Replacing the balanced split by a point mass within the fiber costs
exactly a quarter of a bit. -/
theorem pooling_strict_loss :
    finiteKL (poolingInput true) poolingReference -
      finiteKL (poolFirstTwo.predictive (poolingInput true))
        (poolFirstTwo.predictive poolingReference) = Real.log 2 / 4 ∧
    0 < Real.log 2 / 4 := by
  refine ⟨?_, div_pos (Real.log_pos (by norm_num)) (by norm_num)⟩
  rw [sparse_log_sum _ _ (pooling_supported true),
    sparse_log_sum _ _ (predictive_relativeSupport _ _ _ (pooling_supported true))]
  norm_num [FiniteKernel.predictive_mass, poolFirstTwo, FiniteKernel.deterministic,
    poolingReference, poolingInput, Fin.sum_univ_succ, Real.log_div]
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  ring

/-- A channel under which the totalized real value increases when relative
support is absent. The input pair has infinite native KL by
`boolPointMass_klDiv_eq_top`. -/
theorem disjoint_contraction_fails :
    ∃ K : FiniteKernel Bool Bool,
      finiteKL (FiniteLaw.pointMass true) (FiniteLaw.pointMass false) <
        finiteKL (K.predictive (FiniteLaw.pointMass true))
          (K.predictive (FiniteLaw.pointMass false)) ∧
      finiteKL (K.predictive (FiniteLaw.pointMass true))
        (K.predictive (FiniteLaw.pointMass false)) = Real.log 4 := by
  let K : FiniteKernel Bool Bool :=
    { mass := fun x y => if x then (if y then 1 else 0) else (if y then 1/4 else 3/4)
      nonneg := by intro x y; cases x <;> cases y <;> norm_num
      sum_one := by intro x; cases x <;> norm_num [Fintype.sum_bool] }
  have he : finiteKL (K.predictive (FiniteLaw.pointMass true))
        (K.predictive (FiniteLaw.pointMass false)) = Real.log 4 := by
    rw [finiteKL_eq_crossEntropy_sub_entropy]
    · norm_num [entropy, crossEntropy, Fintype.sum_bool, FiniteKernel.predictive_mass,
        K, FiniteLaw.pointMass, Real.log_div]
    · intro y
      cases y <;> norm_num [Fintype.sum_bool, FiniteKernel.predictive_mass,
        K, FiniteLaw.pointMass]
  refine ⟨K, ?_, he⟩
  rw [he, finiteKL_disjoint_pointMass_totalized]
  have h := Real.log_lt_sub_one_of_pos (x := 2⁻¹) (by norm_num) (by norm_num)
  rw [Real.log_inv] at h
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  linarith

end Examples

section BayesRisk

variable {Θ Observation Garbled Decision : Type*}
  {mΘ : MeasurableSpace Θ} {mObservation : MeasurableSpace Observation}
  {mGarbled : MeasurableSpace Garbled} {mDecision : MeasurableSpace Decision}

/-- Garbling an experiment with a native Markov kernel cannot reduce its
Bayes risk. -/
theorem bayesRisk_mono_under_observationGarbling
    (loss : Θ → Decision → ℝ≥0∞) (experiment : Kernel Θ Observation)
    (prior : Measure Θ) (garbling : Kernel Observation Garbled)
    [IsMarkovKernel garbling] :
    ProbabilityTheory.bayesRisk loss experiment prior ≤
      ProbabilityTheory.bayesRisk loss (garbling ∘ₖ experiment) prior :=
  ProbabilityTheory.bayesRisk_le_bayesRisk_comp
    loss experiment prior garbling

/-! ### Boolean nonvacuity witness -/

/-- Fair Boolean law used by the decision-risk witness. -/
def boolFairLaw : FiniteLaw Bool where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by rw [Fintype.sum_bool]; norm_num

/-- The fair finite law embedded as a native Mathlib prior. -/
noncomputable def boolPrior : Measure Bool := embeddedLaw boolFairLaw

noncomputable instance boolPrior_isProbabilityMeasure :
    IsProbabilityMeasure boolPrior := by
  unfold boolPrior
  infer_instance

/-- Zero-one loss on the Boolean parameter and decision spaces. -/
def boolZeroOneLoss (truth report : Bool) : ℝ≥0∞ :=
  if truth = report then 0 else 1

theorem boolZeroOneLoss_measurable :
    Measurable (Function.uncurry boolZeroOneLoss) := by
  fun_prop

/-- The revealing experiment returns the Boolean parameter unchanged. -/
noncomputable def revealingBoolExperiment : Kernel Bool Bool := Kernel.id

noncomputable instance revealingBoolExperiment_isMarkovKernel :
    IsMarkovKernel revealingBoolExperiment := by
  rw [revealingBoolExperiment]
  infer_instance

/-- An input-independent channel erases the revealing observation. -/
noncomputable def independentBoolGarbling : Kernel Bool Bool :=
  Kernel.const Bool boolPrior

/-- The revealing experiment after the input-independent garbling. -/
noncomputable def garbledBoolExperiment : Kernel Bool Bool :=
  independentBoolGarbling ∘ₖ revealingBoolExperiment

/-- Under the fair prior, either constant Boolean report has risk one half. -/
theorem boolPrior_zeroOneRisk (report : Bool) :
    ∫⁻ truth, boolZeroOneLoss truth report ∂boolPrior = 1 / 2 := by
  rw [lintegral_fintype]
  cases report <;>
    norm_num [boolPrior, boolFairLaw, boolZeroOneLoss,
      embeddedLaw_apply_singleton, ENNReal.ofReal_div_of_pos]

/-- Identity is a genuine posterior argmin estimator for the revealing
Boolean experiment. -/
theorem revealingBoolArgminEstimator :
    IsArgminEstimator boolZeroOneLoss revealingBoolExperiment boolPrior id := by
  refine ⟨measurable_id, ?_⟩
  simp only [revealingBoolExperiment, Measure.id_comp]
  filter_upwards [ProbabilityTheory.posterior_id boolPrior] with observation hPosterior
  rw [hPosterior]
  simp_rw [Kernel.lintegral_id]
  cases observation <;> simp [boolZeroOneLoss, iInf_bool_eq]

/-- The deterministic kernel induced by the Boolean argmin is a Mathlib Bayes
estimator. -/
theorem revealingBool_isBayesEstimator :
    IsBayesEstimator boolZeroOneLoss revealingBoolExperiment Kernel.id boolPrior := by
  simpa [revealingBoolExperiment, Kernel.id] using
    revealingBoolArgminEstimator.isBayesEstimator boolZeroOneLoss_measurable

/-- A fully revealing Boolean experiment has zero Bayes risk under zero-one
loss. -/
theorem revealingBool_bayesRisk_eq_zero :
    bayesRisk boolZeroOneLoss revealingBoolExperiment boolPrior = 0 := by
  rw [← revealingBool_isBayesEstimator]
  simp only [avgRisk, revealingBoolExperiment, Kernel.id_comp]
  simp_rw [Kernel.lintegral_id]
  simp [boolZeroOneLoss]

/-- Erasing the revealing observation raises the exact Bayes risk to one
half. -/
theorem garbledBool_bayesRisk_eq_half :
    bayesRisk boolZeroOneLoss garbledBoolExperiment boolPrior = 1 / 2 := by
  rw [show garbledBoolExperiment = Kernel.const Bool boolPrior by
    simp [garbledBoolExperiment, independentBoolGarbling,
      revealingBoolExperiment]]
  rw [ProbabilityTheory.bayesRisk_const boolZeroOneLoss_measurable]
  simp_rw [boolPrior_zeroOneRisk]
  simp

/-- The concrete garbling is nonvacuous: its Bayes risk is strictly larger. -/
theorem revealingBool_bayesRisk_lt_garbled :
    bayesRisk boolZeroOneLoss revealingBoolExperiment boolPrior <
      bayesRisk boolZeroOneLoss garbledBoolExperiment boolPrior := by
  rw [revealingBool_bayesRisk_eq_zero, garbledBool_bayesRisk_eq_half]
  norm_num

end BayesRisk

/-! ## Logarithmic decoding of an experiment

An inference kernel reports a distribution over the hidden state after each
observation. Its real logarithmic loss is proper on the joint support. We
compare this loss with both the Bayesian decoder of the observed experiment
and the Bayesian decoder before a further channel hides information.
-/

section Decoding

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Only observations that can actually occur at a state constrain its report. -/
def DecoderSupport (p : FiniteLaw X) (K : FiniteKernel X Y) (D : FiniteKernel Y X) : Prop :=
  ∀ x y, p x * K x y ≠ 0 → 0 < D y x

/-- Expected negative log probability assigned to the actual hidden state.
The real logarithm is totalized, so properness requires `DecoderSupport`. -/
def posteriorLogLoss (p : FiniteLaw X) (K : FiniteKernel X Y) (D : FiniteKernel Y X) : ℝ :=
  ∑ x, ∑ y, p x * K x y * -Real.log (D y x)

theorem bayesReverse_decoderSupport (p : FiniteLaw X) (K : FiniteKernel X Y)
    (f : Y → FiniteLaw X) :
    DecoderSupport p K (bayesReverse p K f) := by
  intro x y h
  rw [← bayesReverse_joint p K f] at h
  exact lt_of_le_of_ne ((bayesReverse p K f).nonneg y x) (mul_ne_zero_iff.mp h).2.symm

/-- Reorder the true joint without dividing by any observation mass. -/
theorem posteriorLogLoss_eq_conditionalCrossEntropy (p : FiniteLaw X) (K : FiniteKernel X Y)
    (D : FiniteKernel Y X) (f : Y → FiniteLaw X) :
    posteriorLogLoss p K D =
      conditionalCrossEntropy (K.predictive p) (bayesReverse p K f) D := by
  rw [posteriorLogLoss, Finset.sum_comm]
  simp only [conditionalCrossEntropy, crossEntropy, Finset.mul_sum, FiniteKernel.row,
    ← mul_assoc, mul_neg, bayesReverse_joint, neg_mul]

/-- The optimal expected surprise is the conditional entropy of the state
given its observation, with the chosen version of the posterior. -/
theorem posteriorLogLoss_eq_conditionalEntropy (p : FiniteLaw X)
    (K : FiniteKernel X Y) (f : Y → FiniteLaw X) :
    posteriorLogLoss p K (bayesReverse p K f) =
      conditionalEntropy (K.predictive p) (bayesReverse p K f) := by
  rw [posteriorLogLoss_eq_conditionalCrossEntropy p K _ f]
  simp only [conditionalCrossEntropy, conditionalEntropy, crossEntropy_self_eq_entropy]

/-- The excess expected surprise is KL from the posterior to the report.
The expectation weights each discrepancy by its actual evidence. -/
theorem posteriorLogLoss_regret (p : FiniteLaw X) (K : FiniteKernel X Y)
    (D : FiniteKernel Y X) (hD : DecoderSupport p K D) (f : Y → FiniteLaw X) :
    posteriorLogLoss p K D - posteriorLogLoss p K (bayesReverse p K f) =
      conditionalKL (K.predictive p) (bayesReverse p K f) D := by
  rw [posteriorLogLoss_eq_conditionalCrossEntropy p K D f,
    posteriorLogLoss_eq_conditionalCrossEntropy p K _ f, conditionalCrossEntropy,
    conditionalCrossEntropy, conditionalKL, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : K.predictive p y = 0
  · simp only [hy, zero_mul, sub_zero]
  rw [← mul_sub]
  congr 1
  apply properLogScore_excessRisk_eq_finiteKL_truth_report
  intro x hx
  apply hD
  rw [← bayesReverse_joint p K f y x]
  exact mul_ne_zero hy hx

/-- The posterior minimizes real loss over all reports that cover the joint. -/
theorem posteriorLogLoss_minimum (p : FiniteLaw X) (K : FiniteKernel X Y)
    (D : FiniteKernel Y X) (hD : DecoderSupport p K D) (f : Y → FiniteLaw X) :
    posteriorLogLoss p K (bayesReverse p K f) ≤ posteriorLogLoss p K D := by
  rw [← sub_nonneg, posteriorLogLoss_regret p K D hD f]
  exact conditionalKL_nonneg _ _ _

/-- A minimizing decoder may disagree with Bayes on unused observations. -/
theorem posteriorLogLoss_eq_minimum_iff (p : FiniteLaw X) (K : FiniteKernel X Y)
    (D : FiniteKernel Y X) (hD : DecoderSupport p K D) (f : Y → FiniteLaw X) :
    posteriorLogLoss p K D = posteriorLogLoss p K (bayesReverse p K f) ↔
      ∀ y, 0 < K.predictive p y → D.row y = (bayesReverse p K f).row y := by
  rw [← sub_eq_zero, posteriorLogLoss_regret p K D hD f, conditionalKL_zero_iff_on_support]
  exact forall_congr' fun _ => forall_congr' fun _ => eq_comm

private theorem experiment_row_support (p : FiniteLaw X) (K : FiniteKernel X Y) (x : X)
    (hx : p x ≠ 0) (y : Y) (hy : K x y ≠ 0) : 0 < K.predictive p y :=
  lt_of_lt_of_le
    (lt_of_le_of_ne (mul_nonneg (p.nonneg x) (K.nonneg x y)) (mul_ne_zero hx hy).symm)
    (Finset.single_le_sum (fun z _ => mul_nonneg (p.nonneg z) (K.nonneg z y)) (Finset.mem_univ x))

/-- Mutual information is the mean distance of each experiment row from
the output mixture, including for experiments with impossible signals. -/
theorem mutualInformation_eq_mean_row_KL (p : FiniteLaw X) (K : FiniteKernel X Y) :
    mutualInformation (K.joint p) = ∑ x, p x * finiteKL (K.row x) (K.predictive p) := by
  let L : FiniteKernel X Y :=
    ⟨fun _ => (K.predictive p).mass, fun _ => (K.predictive p).nonneg,
      fun _ => (K.predictive p).sum_one⟩
  rw [mutualInformation, channelJoint_fstMarginal]
  change finiteKL (K.joint p) (L.joint p) = _
  rw [finiteKL_joint_chain_of_relativeSupport p p K L
    (fun x hx => lt_of_le_of_ne (p.nonneg x) hx.symm) (experiment_row_support p K),
    finiteKL_self, zero_add]
  rfl

/-- Bayesian information gain averages posterior-to-prior KL. The reverse
joint is fixed even when an impossible output has an arbitrary posterior. -/
theorem mutualInformation_eq_mean_posterior_KL (p : FiniteLaw X) (K : FiniteKernel X Y)
    (f : Y → FiniteLaw X) :
    mutualInformation (K.joint p) =
      ∑ y, K.predictive p y * finiteKL ((bayesReverse p K f).row y) p := by
  have h := mutualInformation_eq_mean_row_KL (K.predictive p) (bayesReverse p K f)
  rw [bayesReverse_recovers] at h
  rw [← h, mutualInformation, mutualInformation, channelJoint_fstMarginal,
    channelJoint_fstMarginal]
  change _ = finiteKL ((bayesReverse p K f).joint (K.predictive p))
    ((K.predictive p).product ((bayesReverse p K f).predictive (K.predictive p)))
  rw [bayesReverse_recovers]
  simp only [finiteKL, Fintype.sum_prod_type, FiniteKernel.joint, bayesReverse_joint,
    FiniteLaw.product]
  rw [Finset.sum_comm]
  simp only [FiniteKernel.predictive, FiniteKernel.joint, mul_comm]

/-- The same average in Mathlib's extended reals. On supported outputs
the posterior can only charge states of positive prior mass. On the other
outputs the integral assigns weight zero even to infinite divergences. -/
theorem lintegral_posterior_klDiv_eq_mutualInformation
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (p : FiniteLaw X) (K : FiniteKernel X Y) (f : Y → FiniteLaw X) :
    (∫⁻ y, InformationTheory.klDiv (embeddedLaw ((bayesReverse p K f).row y))
      (embeddedLaw p) ∂embeddedLaw (K.predictive p)) =
        ENNReal.ofReal (mutualInformation (K.joint p)) := by
  rw [lintegral_fintype, mutualInformation_eq_mean_posterior_KL p K f,
    ENNReal.ofReal_sum_of_nonneg (fun y _ =>
      mul_nonneg ((K.predictive p).nonneg y) (finiteKL_nonneg _ _))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [embeddedLaw_apply_singleton]
  by_cases hy : K.predictive p y = 0
  · rw [hy, ENNReal.ofReal_zero, mul_zero, zero_mul, ENNReal.ofReal_zero]
  have supported (x : X) (hx : (bayesReverse p K f).row y x ≠ 0) : 0 < p x := by
    have joint : K.predictive p y * bayesReverse p K f y x ≠ 0 := mul_ne_zero hy hx
    rw [bayesReverse_joint] at joint
    exact lt_of_le_of_ne (p.nonneg x) (mul_ne_zero_iff.mp joint).1.symm
  rw [weightedDirac_klDiv_eq_finiteKL_of_relativeSupport _ _ supported,
    ENNReal.ofReal_mul ((K.predictive p).nonneg y), mul_comm]

/-- Truthful posterior prediction reduces expected surprise from prior
entropy by exactly the mutual information of the experiment. -/
theorem posteriorLogLoss_bayesReverse (p : FiniteLaw X) (K : FiniteKernel X Y)
    (f : Y → FiniteLaw X) :
    posteriorLogLoss p K (bayesReverse p K f) = entropy p - mutualInformation (K.joint p) := by
  let D : FiniteKernel Y X := ⟨fun _ => p.mass, fun _ => p.nonneg, fun _ => p.sum_one⟩
  have hs : DecoderSupport p K D := fun x _ h =>
    lt_of_le_of_ne (p.nonneg x) (mul_ne_zero_iff.mp h).1.symm
  have hD : posteriorLogLoss p K D = entropy p := by
    rw [posteriorLogLoss, ← crossEntropy_self_eq_entropy]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ∑ y, p x * K x y * -Real.log (p x) = -p x * Real.log (p x)
    rw [← Finset.sum_mul, ← Finset.mul_sum, K.sum_one, mul_one, mul_neg, neg_mul]
  have hI : conditionalKL (K.predictive p) (bayesReverse p K f) D =
      mutualInformation (K.joint p) := by
    exact (mutualInformation_eq_mean_posterior_KL p K f).symm
  rw [← hI, ← posteriorLogLoss_regret p K D hs f, hD, sub_sub_cancel]


private theorem mutualInformation_garbling_rows (p : FiniteLaw X)
    (K : FiniteKernel X Y) (G : FiniteKernel Y Z) :
    mutualInformation (K.joint p) - mutualInformation ((G.comp K).joint p) =
      ∑ x, p x * (finiteKL (K.row x) (K.predictive p) -
        finiteKL (G.predictive (K.row x)) (G.predictive (K.predictive p))) := by
  rw [mutualInformation_eq_mean_row_KL, mutualInformation_eq_mean_row_KL,
    FiniteKernel.predictive_comp, ← Finset.sum_sub_distrib]
  simp_rw [mul_sub]
  rfl

/-- Information lost by garbling equals the mean disagreement between the
posterior of the fine signal with and without knowing the true state.
Either version may use arbitrary rows on null observations. -/
theorem mutualInformation_garbling_gap (p : FiniteLaw X)
    (K : FiniteKernel X Y) (G : FiniteKernel Y Z)
    (f : X → Z → FiniteLaw Y) (g : Z → FiniteLaw Y) :
    mutualInformation (K.joint p) - mutualInformation ((G.comp K).joint p) =
      ∑ x, p x * conditionalKL ((G.comp K).row x)
        (bayesReverse (K.row x) G (f x)) (bayesReverse (K.predictive p) G g) := by
  rw [mutualInformation_garbling_rows]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : p x = 0
  · rw [hx, zero_mul, zero_mul]
  rw [finiteKL_gap_eq_posterior (K.row x) (K.predictive p) G
    (experiment_row_support p K x hx) (f x) g]
  rfl

/-- One reverse channel, obtained by mixing under the prior, simultaneously
approximates every occupied experiment row. The mean reconstruction error
is bounded by the information lost in the garbling. -/
theorem garbling_recovery_le_information_loss (p : FiniteLaw X)
    (K : FiniteKernel X Y) (G : FiniteKernel Y Z) (g : Z → FiniteLaw Y) :
    conditionalKL p K ((bayesReverse (K.predictive p) G g).comp (G.comp K)) ≤
      mutualInformation (K.joint p) - mutualInformation ((G.comp K).joint p) := by
  rw [mutualInformation_garbling_rows]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : p x = 0
  · rw [hx, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left
    (finiteKL_recovery_le_gap (K.row x) _ G (experiment_row_support p K x hx) g) (p.nonneg x)

/-- Exact recovery is required only on states of positive prior mass. -/
def RecoversExperiment (p : FiniteLaw X) (K : FiniteKernel X Y)
    (G : FiniteKernel Y Z) (R : FiniteKernel Z Y) : Prop :=
  ∀ x, 0 < p x → R.predictive ((G.comp K).row x) = K.row x

/-- Preserving mutual information at a fixed prior is equivalent to the
existence of a single reverse channel for the occupied experiment rows. -/
theorem mutualInformation_eq_iff_recovery (p : FiniteLaw X)
    (K : FiniteKernel X Y) (G : FiniteKernel Y Z) :
    mutualInformation (K.joint p) = mutualInformation ((G.comp K).joint p) ↔
      ∃ R, RecoversExperiment p K G R := by
  constructor
  · intro h
    let R := bayesReverse (K.predictive p) G (fun _ => K.predictive p)
    have hle := garbling_recovery_le_information_loss p K G (fun _ => K.predictive p)
    rw [h, sub_self] at hle
    have hz : conditionalKL p K (R.comp (G.comp K)) = 0 :=
      le_antisymm hle (conditionalKL_nonneg _ _ _)
    exact ⟨R, fun x hx => ((conditionalKL_zero_iff_on_support _ _ _).mp hz x hx).symm⟩
  · rintro ⟨R, hR⟩
    have hm : R.predictive (G.predictive (K.predictive p)) = K.predictive p := by
      rw [← FiniteKernel.predictive_comp p G K, ← FiniteKernel.predictive_comp p R (G.comp K)]
      apply FiniteLaw.ext_mass
      funext y
      refine Finset.sum_congr rfl fun x _ => ?_
      change p x * (R.comp (G.comp K)) x y = p x * K x y
      rcases (p.nonneg x).eq_or_lt with hx | hx
      · rw [← hx, zero_mul, zero_mul]
      exact congrArg (p x * ·) (congrFun (congrArg FiniteLaw.mass (hR x hx)) y)
    rw [← sub_eq_zero, mutualInformation_garbling_rows]
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases (p.nonneg x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul]
    have h := (finiteKL_eq_iff_common_reverse (K.row x) _ G
      (experiment_row_support p K x hx.ne')).mpr ⟨R, hR x hx, hm⟩
    rw [h, sub_self, mul_zero]

/-- Against optimal prediction from the fine experiment, the loss of a
coarse decoder splits into information lost and its own posterior regret. -/
theorem garbledLogLoss_gap (p : FiniteLaw X) (K : FiniteKernel X Y)
    (G : FiniteKernel Y Z) (D : FiniteKernel Z X) (hD : DecoderSupport p (G.comp K) D)
    (f : Y → FiniteLaw X) (g : Z → FiniteLaw X) :
    posteriorLogLoss p (G.comp K) D - posteriorLogLoss p K (bayesReverse p K f) =
      (mutualInformation (K.joint p) - mutualInformation ((G.comp K).joint p)) +
        conditionalKL ((G.comp K).predictive p) (bayesReverse p (G.comp K) g) D := by
  rw [← posteriorLogLoss_regret p (G.comp K) D hD g, posteriorLogLoss_bayesReverse,
    posteriorLogLoss_bayesReverse]
  ring

/-- Matching fine Bayes loss requires both recovery of the experiment and
posterior-correct reporting on the occupied coarse signals. -/
theorem garbledLogLoss_eq_iff (p : FiniteLaw X) (K : FiniteKernel X Y)
    (G : FiniteKernel Y Z) (D : FiniteKernel Z X) (hD : DecoderSupport p (G.comp K) D)
    (f : Y → FiniteLaw X) (g : Z → FiniteLaw X) :
    posteriorLogLoss p (G.comp K) D = posteriorLogLoss p K (bayesReverse p K f) ↔
      (∃ R, RecoversExperiment p K G R) ∧
      ∀ z, 0 < (G.comp K).predictive p z → D.row z = (bayesReverse p (G.comp K) g).row z := by
  have hi := (conditionalKL_nonneg _ _ _).trans
    (garbling_recovery_le_information_loss p K G (fun _ => K.predictive p))
  rw [← sub_eq_zero, garbledLogLoss_gap p K G D hD f g,
    add_eq_zero_iff_of_nonneg hi (conditionalKL_nonneg _ _ _), sub_eq_zero,
    mutualInformation_eq_iff_recovery, conditionalKL_zero_iff_on_support]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => eq_comm


/-! ### Honest scoring at zero reported probability -/

/-- The penalty is infinite on a forbidden truth. An impossible joint
atom still contributes zero by the extended-real product convention. -/
def extendedPosteriorLogLoss (p : FiniteLaw X) (K : FiniteKernel X Y)
    (D : FiniteKernel Y X) : ℝ≥0∞ :=
  ∑ x, ∑ y, ENNReal.ofReal (p x * K x y) *
    (if D y x = 0 then ∞ else ENNReal.ofReal (-Real.log (D y x)))

private theorem decoder_term_nonneg (p : FiniteLaw X) (K : FiniteKernel X Y)
    (D : FiniteKernel Y X) (x : X) (y : Y) : 0 ≤ p x * K x y * -Real.log (D y x) :=
  mul_nonneg (mul_nonneg (p.nonneg x) (K.nonneg x y))
    (neg_nonneg.mpr (Real.log_nonpos (D.nonneg y x) ((D.row y).mass_le_one x)))

private theorem posteriorLogLoss_nonneg (p : FiniteLaw X) (K : FiniteKernel X Y)
    (D : FiniteKernel Y X) : 0 ≤ posteriorLogLoss p K D :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => decoder_term_nonneg p K D x y

private theorem decoder_failure (p : FiniteLaw X) (K : FiniteKernel X Y)
    (D : FiniteKernel Y X) (h : ¬ DecoderSupport p K D) :
    ∃ x y, 0 < p x * K x y ∧ D y x = 0 := by
  unfold DecoderSupport at h
  push Not at h
  obtain ⟨x, y, hxy, hd⟩ := h
  exact ⟨x, y, lt_of_le_of_ne (mul_nonneg (p.nonneg x) (K.nonneg x y)) hxy.symm,
    le_antisymm hd (D.nonneg y x)⟩

theorem extendedPosteriorLogLoss_eq_of_support (p : FiniteLaw X)
    (K : FiniteKernel X Y) (D : FiniteKernel Y X) (hD : DecoderSupport p K D) :
    extendedPosteriorLogLoss p K D = ENNReal.ofReal (posteriorLogLoss p K D) := by
  rw [extendedPosteriorLogLoss, posteriorLogLoss, ENNReal.ofReal_sum_of_nonneg
    (fun x _ => Finset.sum_nonneg fun y _ => decoder_term_nonneg p K D x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => decoder_term_nonneg p K D x y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (p.nonneg x) (K.nonneg x y))]
  by_cases h : p x * K x y = 0
  · rw [h, ENNReal.ofReal_zero, zero_mul, zero_mul]
  rw [ite_eq_right (hD x y h).ne']

theorem extendedPosteriorLogLoss_eq_top_iff (p : FiniteLaw X)
    (K : FiniteKernel X Y) (D : FiniteKernel Y X) :
    extendedPosteriorLogLoss p K D = ∞ ↔ ¬ DecoderSupport p K D := by
  constructor
  · intro h hD
    rw [extendedPosteriorLogLoss_eq_of_support p K D hD] at h
    exact ENNReal.ofReal_ne_top h
  · intro hD
    obtain ⟨x, y, hxy, hd⟩ := decoder_failure p K D hD
    refine ENNReal.sum_eq_top.mpr ⟨x, Finset.mem_univ _, ENNReal.sum_eq_top.mpr
      ⟨y, Finset.mem_univ _, ?_⟩⟩
    rw [ite_eq_left hd, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hxy)]

/-- For every decoder, including a singular report, the expected log loss
equals the optimal loss plus native joint KL. Both joint laws start from
the same observation law and run a decoder back to the hidden state. -/
theorem extendedPosteriorLogLoss_decomposition [MeasurableSpace (Y × X)]
    [DiscreteMeasurableSpace (Y × X)] (p : FiniteLaw X) (K : FiniteKernel X Y)
    (D : FiniteKernel Y X) (f : Y → FiniteLaw X) :
    extendedPosteriorLogLoss p K D =
      ENNReal.ofReal (posteriorLogLoss p K (bayesReverse p K f)) +
        InformationTheory.klDiv (embeddedLaw ((bayesReverse p K f).joint (K.predictive p)))
          (embeddedLaw (D.joint (K.predictive p))) := by
  by_cases hD : DecoderSupport p K D
  · have hy (y : Y) (h : K.predictive p y ≠ 0) : 0 < K.predictive p y :=
      lt_of_le_of_ne ((K.predictive p).nonneg y) h.symm
    have hrow (y : Y) (h : K.predictive p y ≠ 0) (x : X)
        (hx : bayesReverse p K f y x ≠ 0) : 0 < D y x := by
      apply hD
      rw [← bayesReverse_joint p K f]
      exact mul_ne_zero h hx
    have hj (z : Y × X) (hz : (bayesReverse p K f).joint (K.predictive p) z ≠ 0) :
        0 < D.joint (K.predictive p) z := by
      obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hz
      exact mul_pos (hy _ ha) (hrow _ ha _ hb)
    rw [extendedPosteriorLogLoss_eq_of_support _ _ _ hD,
      weightedDirac_klDiv_eq_finiteKL_of_relativeSupport _ _ hj,
      finiteKL_joint_chain_of_relativeSupport _ _ _ _ hy hrow, finiteKL_self, zero_add,
      ← ENNReal.ofReal_add (posteriorLogLoss_nonneg _ _ _) (conditionalKL_nonneg _ _ _),
      ← posteriorLogLoss_regret p K D hD f, add_sub_cancel]
  · obtain ⟨x, y, hxy, hd⟩ := decoder_failure p K D hD
    rw [(extendedPosteriorLogLoss_eq_top_iff _ _ _).mpr hD,
      weightedDirac_klDiv_eq_top_of_not_absolutelyContinuous, add_top]
    intro hac
    have hz : embeddedLaw (D.joint (K.predictive p)) {(y,x)} = 0 := by
      rw [embeddedLaw_apply_singleton]
      change ENNReal.ofReal (K.predictive p y * D y x) = 0
      rw [hd, mul_zero, ENNReal.ofReal_zero]
    have ha := hac hz
    rw [embeddedLaw_apply_singleton] at ha
    change ENNReal.ofReal (K.predictive p y * bayesReverse p K f y x) = 0 at ha
    rw [bayesReverse_joint] at ha
    exact ENNReal.ofReal_ne_zero_iff.mpr hxy ha

/-- The extended Bayesian minimum holds over all decoders without
pre-screening for singular reports. -/
theorem extendedPosteriorLogLoss_minimum (p : FiniteLaw X) (K : FiniteKernel X Y)
    (D : FiniteKernel Y X) (f : Y → FiniteLaw X) :
    extendedPosteriorLogLoss p K (bayesReverse p K f) ≤ extendedPosteriorLogLoss p K D := by
  by_cases hD : DecoderSupport p K D
  · rw [extendedPosteriorLogLoss_eq_of_support _ _ _ (bayesReverse_decoderSupport _ _ _),
      extendedPosteriorLogLoss_eq_of_support _ _ _ hD]
    exact ENNReal.ofReal_le_ofReal (posteriorLogLoss_minimum p K D hD f)
  rw [(extendedPosteriorLogLoss_eq_top_iff _ _ _).mpr hD]
  exact le_top

/-- The garbling identity holds with no restrictions on the decoder if
we measure regret by native KL of observation-state pairs. -/
theorem extendedGarbledLogLoss_decomposition [MeasurableSpace (Z × X)]
    [DiscreteMeasurableSpace (Z × X)] (p : FiniteLaw X) (K : FiniteKernel X Y)
    (G : FiniteKernel Y Z) (D : FiniteKernel Z X) (f : Y → FiniteLaw X) (g : Z → FiniteLaw X) :
    let L := G.comp K
    extendedPosteriorLogLoss p L D =
      extendedPosteriorLogLoss p K (bayesReverse p K f) +
        ENNReal.ofReal (mutualInformation (K.joint p) - mutualInformation (L.joint p)) +
          InformationTheory.klDiv (embeddedLaw ((bayesReverse p L g).joint (L.predictive p)))
            (embeddedLaw (D.joint (L.predictive p))) := by
  intro L
  have hi := (conditionalKL_nonneg _ _ _).trans
    (garbling_recovery_le_information_loss p K G (fun _ => K.predictive p))
  rw [extendedPosteriorLogLoss_decomposition p L D g,
    extendedPosteriorLogLoss_eq_of_support _ _ _ (bayesReverse_decoderSupport _ _ _),
    ← ENNReal.ofReal_add (posteriorLogLoss_nonneg _ _ _) hi,
    posteriorLogLoss_bayesReverse, posteriorLogLoss_bayesReverse]
  dsimp only [L]
  ring_nf

/-- A decoder can match the optimal score before garbling exactly when
it reports the coarse posterior and the fine experiment is recoverable.
No support hypothesis is required for this extended-real version. -/
theorem extendedGarbledLogLoss_eq_iff (p : FiniteLaw X) (K : FiniteKernel X Y)
    (G : FiniteKernel Y Z) (D : FiniteKernel Z X) (f : Y → FiniteLaw X) (g : Z → FiniteLaw X) :
    extendedPosteriorLogLoss p (G.comp K) D = extendedPosteriorLogLoss p K (bayesReverse p K f) ↔
      (∃ R, RecoversExperiment p K G R) ∧
      ∀ z, 0 < (G.comp K).predictive p z → D.row z = (bayesReverse p (G.comp K) g).row z := by
  rw [extendedPosteriorLogLoss_eq_of_support _ _ _ (bayesReverse_decoderSupport _ _ _)]
  by_cases hD : DecoderSupport p (G.comp K) D
  · rw [extendedPosteriorLogLoss_eq_of_support _ _ _ hD, ENNReal.ofReal_eq_ofReal_iff
      (posteriorLogLoss_nonneg _ _ _) (posteriorLogLoss_nonneg _ _ _)]
    exact garbledLogLoss_eq_iff p K G D hD f g
  rw [(extendedPosteriorLogLoss_eq_top_iff _ _ _).mpr hD]
  constructor
  · intro he
    exact (ENNReal.ofReal_ne_top he.symm).elim
  · rintro ⟨_, hr⟩
    apply (hD ?_).elim
    intro x z hx
    have hz := experiment_row_support p (G.comp K) x (mul_ne_zero_iff.mp hx).1 z
      (mul_ne_zero_iff.mp hx).2
    change 0 < D.row z x
    rw [hr z hz]
    exact bayesReverse_decoderSupport p (G.comp K) g x z hx


/-! ### Erasing a fair bit -/

/-- Both truth states yield the same report. The other output is unused. -/
def eraseBit : FiniteKernel Bool Bool := FiniteKernel.deterministic (fun _ => false)

private theorem eraseBit_loss (f : Bool → FiniteLaw Bool) :
    posteriorLogLoss boolFairLaw eraseBit (bayesReverse boolFairLaw eraseBit f) = Real.log 2 := by
  norm_num [posteriorLogLoss, eraseBit, FiniteKernel.deterministic, bayesReverse,
    boolFairLaw, Fintype.sum_bool, FiniteKernel.predictive_mass, FiniteKernel.posterior,
    show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]
  ring

/-- An exact reading has zero Bayes loss. Erasing it costs exactly one
bit, and no single channel recovers the two distinct experiment rows. -/
theorem erasedBit_information_loss :
    let p := boolFairLaw
    let I : FiniteKernel Bool Bool := FiniteKernel.identity
    posteriorLogLoss p I (bayesReverse p I (fun _ => p)) = 0 ∧
    posteriorLogLoss p eraseBit (bayesReverse p eraseBit (fun _ => p)) = Real.log 2 ∧
    mutualInformation (I.joint p) - mutualInformation (eraseBit.joint p) = Real.log 2 ∧
    ¬∃ R, RecoversExperiment p I eraseBit R := by
  intro p I
  have hI : posteriorLogLoss p I (bayesReverse p I (fun _ => p)) = 0 := by
    norm_num [I, p, posteriorLogLoss, FiniteKernel.identity, FiniteKernel.deterministic,
      bayesReverse, boolFairLaw, Fintype.sum_bool, FiniteKernel.predictive_mass,
      FiniteKernel.posterior]
  have hG := eraseBit_loss (fun _ => p)
  refine ⟨hI, hG, ?_⟩
  rw [posteriorLogLoss_bayesReverse] at hI hG
  have hgap : mutualInformation (I.joint p) - mutualInformation (eraseBit.joint p) =
      Real.log 2 := by
    change entropy p - mutualInformation (eraseBit.joint p) = _ at hG
    linarith
  refine ⟨hgap, ?_⟩
  rw [← mutualInformation_eq_iff_recovery, FiniteKernel.comp_identity_right]
  exact sub_ne_zero.mp (hgap.trans_ne (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne')

/-- Two distinct posterior versions differ at the unused output and
attain exactly the same positive expected loss. -/
theorem erasedBit_unused_row :
    let A := bayesReverse boolFairLaw eraseBit (fun _ => FiniteLaw.pointMass true)
    let B := bayesReverse boolFairLaw eraseBit (fun _ => FiniteLaw.pointMass false)
    eraseBit.predictive boolFairLaw true = 0 ∧ A.row true ≠ B.row true ∧
      posteriorLogLoss boolFairLaw eraseBit A = Real.log 2 ∧
      posteriorLogLoss boolFairLaw eraseBit B = Real.log 2 := by
  intro A B
  have h : eraseBit.predictive boolFairLaw true = 0 := by
    norm_num [eraseBit, FiniteKernel.deterministic, FiniteKernel.predictive_mass]
  refine ⟨h, ?_, eraseBit_loss _, eraseBit_loss _⟩
  intro he
  have htrue := congrFun (congrArg FiniteLaw.mass he) true
  simp only [A, B, FiniteKernel.row, bayesReverse, h, lt_self_iff_false, ↓reduceDIte,
    FiniteLaw.pointMass, ↓reduceIte, Bool.true_eq_false, one_ne_zero] at htrue

/-- A forbidden truth gives an apparent improvement under `Real.log 0 = 0`.
Its expected extended loss is infinite. -/
theorem erasedBit_forbidden_report :
    ¬ DecoderSupport boolFairLaw eraseBit eraseBit ∧
    posteriorLogLoss boolFairLaw eraseBit eraseBit = 0 ∧
    posteriorLogLoss boolFairLaw eraseBit eraseBit <
      posteriorLogLoss boolFairLaw eraseBit (bayesReverse boolFairLaw eraseBit (fun _ => boolFairLaw)) ∧
    extendedPosteriorLogLoss boolFairLaw eraseBit eraseBit = ∞ := by
  have hbad : ¬ DecoderSupport boolFairLaw eraseBit eraseBit := by
    intro hd
    have h := hd true false (by norm_num [boolFairLaw, eraseBit, FiniteKernel.deterministic])
    norm_num [eraseBit, FiniteKernel.deterministic] at h
  have hz : posteriorLogLoss boolFairLaw eraseBit eraseBit = 0 := by
    norm_num [posteriorLogLoss, eraseBit, FiniteKernel.deterministic, Fintype.sum_bool]
  refine ⟨hbad, hz, ?_, (extendedPosteriorLogLoss_eq_top_iff _ _ _).mpr hbad⟩
  rw [hz, eraseBit_loss]
  exact Real.log_pos (by norm_num)

/-- Even with no information loss, reporting the prior at every signal
wastes one bit when the experiment reveals a fair hidden bit. -/
theorem revealingBit_decoder_regret :
    let p := boolFairLaw
    let I : FiniteKernel Bool Bool := FiniteKernel.identity
    let D : FiniteKernel Bool Bool :=
      ⟨fun _ => p.mass, fun _ => p.nonneg, fun _ => p.sum_one⟩
    DecoderSupport p (I.comp I) D ∧ RecoversExperiment p I I I ∧
      posteriorLogLoss p (I.comp I) D - posteriorLogLoss p I (bayesReverse p I (fun _ => p)) =
        Real.log 2 ∧
      0 < conditionalKL ((I.comp I).predictive p) (bayesReverse p (I.comp I) (fun _ => p)) D := by
  intro p I D
  have hs : DecoderSupport p (I.comp I) D := by
    intro x y _
    norm_num [D, p, boolFairLaw]
  have hr : RecoversExperiment p I I I := by
    intro x _
    simp only [I, FiniteKernel.comp_identity_left, FiniteKernel.predictive_identity]
  have hg : posteriorLogLoss p (I.comp I) D -
      posteriorLogLoss p I (bayesReverse p I (fun _ => p)) = Real.log 2 := by
    rw [erasedBit_information_loss.1, sub_zero, FiniteKernel.comp_identity_left]
    norm_num [D, p, I, posteriorLogLoss, FiniteKernel.identity, FiniteKernel.deterministic,
      boolFairLaw, Fintype.sum_bool,
      show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]
    ring
  refine ⟨hs, hr, hg, ?_⟩
  rw [garbledLogLoss_gap p I I D hs _ (fun _ => p),
    (mutualInformation_eq_iff_recovery p I I).mpr ⟨I,hr⟩, sub_self, zero_add] at hg
  exact (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_eq hg.symm

end Decoding

end

end FEP.DecisionRisk
