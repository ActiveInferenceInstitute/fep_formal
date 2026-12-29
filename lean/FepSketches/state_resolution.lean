module
public import FepSketches.decision_risk
public import FepSketches.efe_policy_selection

@[expose] public section

/-!
# Changing the resolution of a latent state

The fine sensor A reports an outcome given a state. R expands a cell to a
law on states. Its composition with A is the coarse sensor. Throughout,
preferences stay on the same outcome alphabet. The observed posterior and
the future prediction can come from different experiments.

The three costs are in nats for a single policy and one future step. The
observed law must be supported by its reference posterior. Use the real
predictive cost only on the support of the preferences. In particular,
positive preferences suffice, with no positivity requirement on A or R.
-/

namespace FEP.StateResolution

open FEP.DecisionRisk FEP.FiniteInformation FEP.ActiveInference FEP.VariationalDuality

noncomputable section

variable {S Z Y W P : Type*}
  [Fintype S] [Fintype Z] [Fintype Y] [Fintype W] [Fintype P]

/-- Observed VFE in posterior form. The evidence offset is held fixed. -/
def observed (q p : FiniteLaw S) (surprise : ℝ) : ℝ :=
  finiteKL q p + surprise

/-- One-step risk plus expected ambiguity, evaluated at the supplied law. -/
def predictiveCost (w : FiniteLaw S) (A : FiniteKernel S Y) (c : FiniteLaw Y) : ℝ :=
  finiteKL (A.predictive w) c + conditionalEntropy w A

/-- Conditional generalized free energy for one policy of unit mass. -/
def generalized (past : ℝ) (b r : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) : ℝ :=
  past + finiteKL b r + predictiveCost b A c

/-- Identification at a possible observation. The extended-real support
boundary is stated separately by the finite fep-002 composition. -/
theorem observed_eq_variationalFreeEnergy (m : GenerativeModel P S Y)
    (a : P) (y : Y) (hy : 0 < predictedOutcome m a y) (q : FiniteLaw S) :
    observed q (posteriorState m a y hy) (outcomeSurprisal m a y) =
      variationalFreeEnergy m a y hy q := rfl

/-- The unnormalized joint slice is evidence times posterior. Normalizing
it without restoring the evidence offset changes the absolute score. -/
theorem observed_eq_joint_log_ratio (q p : FiniteLaw S)
    (hq : ∀ s, q s ≠ 0 → 0 < p s) (e : ℝ) (he : 0 < e) :
    observed q p (-Real.log e) =
      ∑ s, q s * (Real.log (q s) - Real.log (e * p s)) := by
  have shift : ∑ s, q s * Real.log e = Real.log e := by
    rw [← Finset.sum_mul, q.sum_one, one_mul]
  rw [observed, finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ hq,
    crossEntropy, entropy, ← Finset.sum_sub_distrib, ← sub_eq_add_neg, ← shift,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : q s = 0
  · simp [hs]
  rw [Real.log_mul he.ne' (hq s hs).ne', Real.negMulLog_eq_neg]
  ring

/-- The risk form computes policy EFE on the reachable preference support.
The real formula alone does not express infinite cost at a forbidden report. -/
theorem predictiveCost_eq_expectedFreeEnergy (m : GenerativeModel P S Y) (a : P)
    (hc : ∀ y, 0 < predictedOutcome m a y → 0 < m.preferences y) :
    predictiveCost (predictedState m a) m.likelihood m.preferences =
      expectedFreeEnergy m a :=
  (EFEPolicy.expectedFreeEnergy_eq_risk_add_ambiguity_of_relativeSupport m a hc).symm

/-- This reduction uses the prediction as candidate. At another candidate
both state complexity and the law that drives the future cost can change. -/
theorem generalized_at_prediction (past : ℝ) (m : GenerativeModel P S Y) (a : P)
    (hc : ∀ y, 0 < predictedOutcome m a y → 0 < m.preferences y) :
    generalized past (predictedState m a) (predictedState m a) m.likelihood m.preferences =
      past + expectedFreeEnergy m a := by
  rw [generalized, finiteKL_self, add_zero, predictiveCost_eq_expectedFreeEnergy m a hc]

/-! ## Evaluating a different future candidate -/

/-- Cost of a sensor row when the reference outcome mixture is fixed at
`v`. Its expectation differs from the true nonlinear predictive cost by
exactly the KL to that reference mixture. -/
def rowCost (A : FiniteKernel S Y) (c v : FiniteLaw Y) (s : S) : ℝ :=
  entropy (A.row s) + crossEntropy (A.row s) c - crossEntropy (A.row s) v

private theorem crossEntropy_mixture (b : FiniteLaw S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) :
    crossEntropy (A.predictive b) c = ∑ s, b s * crossEntropy (A.row s) c := by
  simp only [crossEntropy, FiniteKernel.predictive_mass, Finset.mul_sum,
    ← Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [FiniteKernel.row, neg_mul, mul_neg, mul_assoc]

theorem predictiveCost_eq_rowCost_add_KL (b : FiniteLaw S) (A : FiniteKernel S Y)
    (c v : FiniteLaw Y)
    (hc : ∀ y, A.predictive b y ≠ 0 → 0 < c y)
    (hv : ∀ y, A.predictive b y ≠ 0 → 0 < v y) :
    predictiveCost b A c =
      expectation b (rowCost A c v) + finiteKL (A.predictive b) v := by
  rw [predictiveCost, finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ hc,
    finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ hv,
    crossEntropy_mixture, crossEntropy_mixture]
  simp only [expectation, rowCost, conditionalEntropy, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- A reference outcome law gives a lower bound and two exact residuals.
This uses a state tilt at unit precision, without optimizing policy mass.
Only occupied states and reports need support. -/
theorem generalized_certificate (past : ℝ) (b r : FiniteLaw S)
    (A : FiniteKernel S Y) (c v : FiniteLaw Y)
    (hb : ∀ s, b s ≠ 0 → 0 < r s)
    (hc : ∀ y, A.predictive b y ≠ 0 → 0 < c y)
    (hv : ∀ y, A.predictive b y ≠ 0 → 0 < v y) :
    generalized past b r A c =
      past - Real.log (EFEPolicy.efeControlPartition r 1 (rowCost A c v)) +
        finiteKL b (ControlledMarkov.controlPosterior r 1 (rowCost A c v)) +
        finiteKL (A.predictive b) v := by
  rw [generalized, predictiveCost_eq_rowCost_add_KL b A c v hc hv]
  linarith only [EFEPolicy.efeControl_scaled_objective_eq_kl_sub_logPartition
    r 1 (rowCost A c v) b hb]

/-- An a posteriori bound that does not require a fixed point. The KL
from the current iterate to its tilt bounds the largest possible improvement
among candidates with supported reports. -/
theorem generalized_sub_le_residual (past : ℝ) (a b r : FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (ha : ∀ s, a s ≠ 0 → 0 < r s)
    (hb : ∀ s, b s ≠ 0 → 0 < r s)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y)
    (hv : ∀ y, A.predictive b y ≠ 0 → 0 < A.predictive a y) :
    generalized past a r A c - generalized past b r A c ≤
      finiteKL a (ControlledMarkov.controlPosterior r 1 (rowCost A c (A.predictive a))) := by
  rw [generalized_certificate past a r A c (A.predictive a) ha
        (fun y hy => hc y (predictive_relativeSupport a r A ha y hy).ne')
        (fun y hy => lt_of_le_of_ne ((A.predictive a).nonneg y) hy.symm),
      generalized_certificate past b r A c (A.predictive a) hb
        (fun y hy => hc y (predictive_relativeSupport b r A hb y hy).ne') hv,
      finiteKL_self]
  linarith only [finiteKL_nonneg b
    (ControlledMarkov.controlPosterior r 1 (rowCost A c (A.predictive a))),
    finiteKL_nonneg (A.predictive b) (A.predictive a)]

/-- If the tilted state law predicts the very mixture used in its tilt,
then any supported competitor pays *both* divergences. This is a
certificate of optimality, with no assumption of convergence to a solution. -/
theorem generalized_fixed_point_gap (past : ℝ) (a b r : FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (hb : ∀ s, b s ≠ 0 → 0 < r s)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y)
    (ha : ControlledMarkov.controlPosterior r 1 (rowCost A c (A.predictive a)) = a) :
    generalized past b r A c - generalized past a r A c =
      finiteKL b a + finiteKL (A.predictive b) (A.predictive a) := by
  have har := EFEPolicy.controlPosterior_relativeSupport r 1 (rowCost A c (A.predictive a))
  rw [ha] at har
  have hba : ∀ s, b s ≠ 0 → 0 < a s := by
    intro s hs
    rw [← ha]
    exact (ControlledMarkov.boltzmannPosterior_pos_iff r _ s).mpr (hb s hs)
  have support (x : FiniteLaw S) (hx : ∀ s, x s ≠ 0 → 0 < r s) :=
    fun y hy => hc y (predictive_relativeSupport x r A hx y hy).ne'
  rw [generalized_certificate past b r A c (A.predictive a) hb (support b hb)
        (predictive_relativeSupport b a A hba),
      generalized_certificate past a r A c (A.predictive a) har (support a har)
        (fun y hy => lt_of_le_of_ne ((A.predictive a).nonneg y) hy.symm),
      ha, finiteKL_self, finiteKL_self]
  ring

/-- A distinct supported competitor has strictly higher GFE, even for
an uninformative sensor which cannot distinguish the two state laws. -/
theorem generalized_fixed_point_strict (past : ℝ) (a b r : FiniteLaw S)
    (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (hb : ∀ s, b s ≠ 0 → 0 < r s)
    (hc : ∀ y, A.predictive r y ≠ 0 → 0 < c y)
    (ha : ControlledMarkov.controlPosterior r 1 (rowCost A c (A.predictive a)) = a)
    (hne : b ≠ a) :
    generalized past a r A c < generalized past b r A c := by
  rw [← sub_pos, generalized_fixed_point_gap past a b r A c hb hc ha]
  exact add_pos_of_pos_of_nonneg
    (lt_of_le_of_ne (finiteKL_nonneg b a) (Ne.symm (mt (finiteKL_eq_zero_iff b a).mp hne)))
    (finiteKL_nonneg _ _)

/-- Observed discrepancy discarded by a stochastic state grouping.
Fallback rows on null cells do not affect the weighted divergence. -/
def discarded (q p : FiniteLaw S) (C : FiniteKernel S Z) : ℝ :=
  conditionalKL (C.predictive q) (bayesReverse q C (fun _ => q))
    (bayesReverse p C (fun _ => p))

theorem observed_gap (q p : FiniteLaw S) (C : FiniteKernel S Z)
    (hq : ∀ s, q s ≠ 0 → 0 < p s) (surprise : ℝ) :
    observed (C.predictive q) (C.predictive p) surprise - observed q p surprise =
      -discarded q p C := by
  rw [observed, observed, discarded, ← finiteKL_gap_eq_posterior q p C hq]
  ring

theorem discarded_eq_zero_iff (q p : FiniteLaw S) (C : FiniteKernel S Z) :
    discarded q p C = 0 ↔ ∀ z, 0 < C.predictive q z →
      (bayesReverse q C (fun _ => q)).row z = (bayesReverse p C (fun _ => p)).row z :=
  conditionalKL_zero_iff_on_support _ _ _

/-- Information about the fine state still carried by the report once
the cell is known. The weight on cells may be a prediction or a candidate. -/
def within (w : FiniteLaw Z) (R : FiniteKernel Z S) (A : FiniteKernel S Y) : ℝ :=
  ∑ z, w z * mutualInformation (A.joint (R.row z))

theorem within_nonneg (w : FiniteLaw Z) (R : FiniteKernel Z S) (A : FiniteKernel S Y) :
    0 ≤ within w R A :=
  Finset.sum_nonneg fun z _ => mul_nonneg (w.nonneg z) (mutualInformation_nonneg _)

/-- The quotient is lossless exactly when the sensor row agrees with its
cell mixture at every occupied pair. Null states and cells are unrestricted. -/
theorem within_eq_zero_iff (w : FiniteLaw Z) (R : FiniteKernel Z S) (A : FiniteKernel S Y) :
    within w R A = 0 ↔ ∀ z, 0 < w z → ∀ s, 0 < R z s →
      A.row s = (A.comp R).row z := by
  have cell (z : Z) : mutualInformation (A.joint (R.row z)) = 0 ↔
      ∀ s, 0 < R z s → A.row s = (A.comp R).row z := by
    let B : FiniteKernel S Y := ⟨fun _ => (A.comp R) z,
      fun _ => (A.comp R).nonneg z, fun _ => (A.comp R).sum_one z⟩
    rw [mutualInformation_eq_mean_row_KL]
    exact conditionalKL_zero_iff_on_support (R.row z) A B
  constructor
  · intro h z hz
    have term := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (w.nonneg i) (mutualInformation_nonneg (A.joint (R.row i))))).mp h z
        (Finset.mem_univ z)
    exact (cell z).mp ((mul_eq_zero.mp term).resolve_left hz.ne')
  · intro h
    apply Finset.sum_eq_zero
    intro z _
    rcases (w.nonneg z).eq_or_lt with hz | hz
    · rw [← hz, zero_mul]
    rw [(cell z).mpr (h z hz), mul_zero]

/-- Expanding a cell and marginalizing commutes with running the pooled
sensor. The increase in ambiguity is exactly conditional mutual information. -/
theorem ambiguity_gap (w : FiniteLaw Z) (R : FiniteKernel Z S) (A : FiniteKernel S Y) :
    conditionalEntropy w (A.comp R) - conditionalEntropy (R.predictive w) A =
      within w R A := by
  have cell (z : Z) : mutualInformation (A.joint (R.row z)) =
      entropy ((A.comp R).row z) - conditionalEntropy (R.row z) A := by
    rw [mutualInformation_eq_entropy_marginals_without_support, channelJoint_fstMarginal,
      entropy_joint_eq_add_conditional]
    change entropy (R.row z) + entropy ((A.comp R).row z) - _ = _
    ring
  have avg : conditionalEntropy (R.predictive w) A =
      ∑ z, w z * conditionalEntropy (R.row z) A := by
    simp only [conditionalEntropy, FiniteKernel.predictive_mass, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    rfl
  simp only [avg, within, cell, mul_sub, Finset.sum_sub_distrib]
  rfl

/-- Coarse minus fine EFE in the risk plus ambiguity convention. No
information is lost from the marginal outcome law or its preference risk. -/
theorem predictive_gap (w : FiniteLaw Z) (R : FiniteKernel Z S) (A : FiniteKernel S Y)
    (c : FiniteLaw Y) :
    predictiveCost w (A.comp R) c - predictiveCost (R.predictive w) A c =
      within w R A := by
  rw [predictiveCost, predictiveCost, FiniteKernel.predictive_comp, add_sub_add_left_eq_sub,
    ambiguity_gap]

/-- Even without evaluating each occupied sensor row, the remaining
uncertainty about the state in a cell bounds the information lost by pooling. -/
theorem within_le_conditionalEntropy (w : FiniteLaw Z) (R : FiniteKernel Z S)
    (A : FiniteKernel S Y) :
    within w R A ≤ conditionalEntropy w R := by
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (w.nonneg z)
  let B := bayesReverse (R.row z) A (fun _ => R.row z)
  rw [EFEPolicy.information_eq_entropy_sub_posterior_mean (R.row z) A B.row
    (bayesReverse_joint (R.row z) A (fun _ => R.row z))]
  exact sub_le_self _ (conditionalEntropy_nonneg (A.predictive (R.row z)) B)

/-- The bound is sharp for every expansion. A perfect sensor reports the
fine state, so it resolves all remaining uncertainty. -/
theorem within_identity [DecidableEq S] (w : FiniteLaw Z) (R : FiniteKernel Z S) :
    within w R FiniteKernel.identity = conditionalEntropy w R := by
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  change EFEPolicy.adaptiveInformation [] (R.row z) FiniteKernel.identity = _
  rw [FiniteKernel.identity, EFEPolicy.adaptiveInformation_deterministic]
  change entropy (FiniteKernel.identity.predictive (R.row z)) = _
  rw [FiniteKernel.predictive_identity]

/-- Score each policy with its own prediction-weighted pooling. The original
report law is unchanged. The fallback matters only on unoccupied cells. -/
def pooled (m : GenerativeModel P S Y) (a : P) (C : FiniteKernel S Z)
    (f : Z → FiniteLaw S) : ℝ :=
  let r := predictedState m a
  predictiveCost (C.predictive r) (m.likelihood.comp (bayesReverse r C f)) m.preferences

/-- The pooling error depends on the expansion through its occupied rows. -/
theorem pooled_gap (m : GenerativeModel P S Y) (a : P) (C : FiniteKernel S Z)
    (f : Z → FiniteLaw S) (hc : ∀ y, 0 < predictedOutcome m a y → 0 < m.preferences y) :
    pooled m a C f - expectedFreeEnergy m a =
      within (C.predictive (predictedState m a))
        (bayesReverse (predictedState m a) C f) m.likelihood := by
  rw [← predictive_gap _ _ _ m.preferences, bayesReverse_recovers,
    predictiveCost_eq_expectedFreeEnergy m a hc]
  rfl

/-- Any policy sees a nonnegative error bounded using its prediction and
the state grouping alone. This bound requires no positive lower mass. -/
theorem pooled_bounds (m : GenerativeModel P S Y) (a : P) (C : FiniteKernel S Z)
    (f : Z → FiniteLaw S) (hc : ∀ y, 0 < predictedOutcome m a y → 0 < m.preferences y) :
    0 ≤ pooled m a C f - expectedFreeEnergy m a ∧
      pooled m a C f - expectedFreeEnergy m a ≤
        entropy (predictedState m a) - mutualInformation (C.joint (predictedState m a)) := by
  rw [pooled_gap m a C f hc]
  refine ⟨within_nonneg _ _ _, (within_le_conditionalEntropy _ _ _).trans ?_⟩
  rw [EFEPolicy.information_eq_entropy_sub_posterior_mean (predictedState m a) C
    (bayesReverse (predictedState m a) C f).row (bayesReverse_joint _ _ _), sub_sub_cancel]
  exact le_rfl

/-- Bound fine regret using pooled scores and only the *competitor's*
unresolved entropy. This also covers approximate minimizers. -/
theorem policy_regret_le (m : GenerativeModel P S Y) (a b : P) (C : FiniteKernel S Z)
    (f : Z → FiniteLaw S)
    (ha : ∀ y, 0 < predictedOutcome m a y → 0 < m.preferences y)
    (hb : ∀ y, 0 < predictedOutcome m b y → 0 < m.preferences y) :
    expectedFreeEnergy m a - expectedFreeEnergy m b ≤
      pooled m a C f - pooled m b C f +
        (entropy (predictedState m b) - mutualInformation (C.joint (predictedState m b))) := by
  linarith only [(pooled_bounds m a C f ha).1, (pooled_bounds m b C f hb).2]

/-- A margin test for transferring a policy choice from pooled scores.
Ties are permitted and the selected policy need not clear its own margin. -/
theorem optimal_of_pooled_margin (m : GenerativeModel P S Y) (a : P)
    (C : FiniteKernel S Z) (f : Z → FiniteLaw S)
    (hc : ∀ b y, 0 < predictedOutcome m b y → 0 < m.preferences y)
    (margin : ∀ b, b ≠ a → pooled m a C f +
        (entropy (predictedState m b) - mutualInformation (C.joint (predictedState m b))) ≤
      pooled m b C f) :
    ∀ b, expectedFreeEnergy m a ≤ expectedFreeEnergy m b := by
  intro b
  by_cases h : b = a
  · exact h ▸ le_rfl
  linarith only [policy_regret_le m a b C f (hc a) (hc b), margin b h]

/-- A hierarchy of resolutions accounts for each increment exactly once. -/
theorem within_cascade (w : FiniteLaw W) (T : FiniteKernel W Z) (R : FiniteKernel Z S)
    (A : FiniteKernel S Y) :
    within w (R.comp T) A = within w T (A.comp R) + within (T.predictive w) R A := by
  rw [← ambiguity_gap, ← ambiguity_gap, ← ambiguity_gap, FiniteKernel.comp_assoc,
    FiniteKernel.predictive_comp]
  ring

/-- A stochastic expansion can make the candidate and reference harder to
distinguish. This extra term disappears if the cells can be read back. -/
theorem generalized_gap (q p : FiniteLaw S) (C : FiniteKernel S Z)
    (hq : ∀ s, q s ≠ 0 → 0 < p s) (surprise : ℝ)
    (b r : FiniteLaw Z) (hb : ∀ z, b z ≠ 0 → 0 < r z)
    (R : FiniteKernel Z S) (A : FiniteKernel S Y) (c : FiniteLaw Y) :
    generalized (observed (C.predictive q) (C.predictive p) surprise) b r (A.comp R) c -
      generalized (observed q p surprise) (R.predictive b) (R.predictive r) A c =
        within b R A + discarded b r R - discarded q p C := by
  have state : finiteKL b r - finiteKL (R.predictive b) (R.predictive r) =
      discarded b r R := finiteKL_gap_eq_posterior b r R hb _ _
  unfold generalized
  linarith only [observed_gap q p C hq surprise, predictive_gap b R A c, state]

/-- In a partition, expanding with the same within-cell law and reading
the cell back preserves state complexity. Only the two competing losses
remain. It suffices to recover the two laws used by this calculation. -/
theorem grouping_gap (q p : FiniteLaw S) (C : FiniteKernel S Z)
    (hq : ∀ s, q s ≠ 0 → 0 < p s) (surprise : ℝ)
    (b r : FiniteLaw Z) (hb : ∀ z, b z ≠ 0 → 0 < r z)
    (R : FiniteKernel Z S) (A : FiniteKernel S Y) (c : FiniteLaw Y)
    (readB : C.predictive (R.predictive b) = b)
    (readR : C.predictive (R.predictive r) = r) :
    generalized (observed (C.predictive q) (C.predictive p) surprise) b r (A.comp R) c -
      generalized (observed q p surprise) (R.predictive b) (R.predictive r) A c =
        within b R A - discarded q p C := by
  have hz := (finiteKL_eq_iff_common_reverse b r R hb).mpr ⟨C, readB, readR⟩
  have hzero : discarded b r R = 0 := by
    rw [discarded, ← finiteKL_gap_eq_posterior b r R hb, ← hz, sub_self]
  rw [generalized_gap q p C hq surprise b r hb, hzero, add_zero]

/-- A deterministic cell can be read back after lifting with the reference
conditional. The candidate may omit cells. It cannot add a cell of zero
reference probability, where the lift would depend on the fallback. -/
theorem read_back [DecidableEq Z] (r : FiniteLaw S) (cell : S → Z)
    (b : FiniteLaw Z) (f : Z → FiniteLaw S)
    (hb : ∀ z, b z ≠ 0 → 0 < (FiniteKernel.deterministic cell).predictive r z) :
    let C := FiniteKernel.deterministic cell
    C.predictive ((bayesReverse r C f).predictive b) = b := by
  intro C
  let R := bayesReverse r C f
  have off (z : Z) (hz : b z ≠ 0) (s : S) (hne : z ≠ cell s) : R z s = 0 := by
    have h := bayesReverse_joint r C f z s
    have hzero : C s z = 0 := ite_eq_right hne
    rw [hzero, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hb z hz).ne'
  have row (z y : Z) (hz : b z ≠ 0) : (C.comp R) z y = if y = z then 1 else 0 := by
    change (∑ s, R z s * C s y) = _
    calc
      _ = ∑ s, R z s * (if y = z then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases h : z = cell s
        · change R z s * (if y = cell s then 1 else 0) = _
          rw [← h]
        rw [off z hz s h, zero_mul, zero_mul]
      _ = _ := by rw [← Finset.sum_mul, R.sum_one, one_mul]
  rw [← FiniteKernel.predictive_comp]
  apply FiniteLaw.ext_mass
  funext y
  change (∑ z, b z * (C.comp R) z y) = b y
  have term (z : Z) : b z * (C.comp R) z y = if y = z then b z else 0 := by
    by_cases h : b z = 0
    · simp [h]
    rw [row z y h]
    split <;> simp
  simp only [term, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Direct prediction-weighted partition formula on the original laws.
No synthetic state prior or positivity hypothesis on unused cells is needed. -/
theorem partition_gap [DecidableEq Z] (cell : S → Z) (q p r : FiniteLaw S)
    (hq : ∀ s, q s ≠ 0 → 0 < p s) (surprise : ℝ)
    (b : FiniteLaw Z) (hb : ∀ z, b z ≠ 0 → 0 < (FiniteKernel.deterministic cell).predictive r z)
    (A : FiniteKernel S Y) (c : FiniteLaw Y) (f : Z → FiniteLaw S) :
    let C := FiniteKernel.deterministic cell
    let R := bayesReverse r C f
    generalized (observed (C.predictive q) (C.predictive p) surprise) b
        (C.predictive r) (A.comp R) c -
      generalized (observed q p surprise) (R.predictive b) r A c =
        within b R A - discarded q p C := by
  intro C R
  have recovers : R.predictive (C.predictive r) = r := bayesReverse_recovers r C f
  have h := grouping_gap q p C hq surprise b (C.predictive r) hb R A c
    (read_back r cell b f hb) (congrArg C.predictive recovers)
  rwa [recovers] at h

end
end FEP.StateResolution
