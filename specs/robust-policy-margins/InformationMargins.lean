import PolicyMargins
import FepSketches.efe_policy_selection

/-!
# Initial-belief perturbations in one-step expected free energy

Both policies see the same perturbed initial law. Transition, likelihood
and preference laws remain fixed. The information gain is recomputed.
-/

namespace InformationMargins

open FEP FEP.ActiveInference FEP.FiniteInformation FEP.FiniteMarkovDynamics
open FEP.EFEPolicy FEP.VariationalDuality Finset InformationTheory

variable {S Y A : Type*} [Fintype S] [Fintype Y] [Fintype A]

/-- A channel sends linear readouts back to row expectations. -/
theorem expectation_predictive (p : FiniteLaw S) (K : FiniteKernel S Y) (u : Y → ℝ) :
    expectation (K.predictive p) u = expectation p (fun s ↦ expectation (K.row s) u) := by
  simp only [expectation, FiniteKernel.predictive_mass, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  rfl

private theorem cross_predictive (p : FiniteLaw S) (K : FiniteKernel S Y) (m : FiniteLaw Y) :
    crossEntropy (K.predictive p) m = expectation p (fun s ↦ crossEntropy (K.row s) m) := by
  simpa only [expectation, crossEntropy, neg_mul, mul_neg] using
    expectation_predictive p K (fun y ↦ -Real.log (m y))

/-- The channel from the initial state to the observation under a policy. -/
def channel (M : GenerativeModel A S Y) (a : A) : FiniteKernel S Y :=
  M.likelihood.comp (M.transition a)

/-- Statewise linearization at the base outcome marginal. The ambiguity
term averages the entropy of the likelihood over the next state. -/
noncomputable def tangent (M : GenerativeModel A S Y) (a : A) (s : S) : ℝ :=
  crossEntropy ((channel M a).row s) M.preferences -
  crossEntropy ((channel M a).row s) (predictedOutcome M a) +
  expectation ((M.transition a).row s) (fun t ↦ entropy (M.likelihood.row t))

/-- Re-evaluate the existing catalogue score at another initial belief. -/
noncomputable def score (M : GenerativeModel A S Y) (a : A) (q : FiniteLaw S) : ℝ :=
  expectedFreeEnergy { M with initialState := q } a

theorem base_prediction (M : GenerativeModel A S Y) (a : A) :
    (channel M a).predictive M.initialState = predictedOutcome M a :=
  FiniteKernel.predictive_comp _ _ _

/-- The KL remainder is exact, including zero atoms of the new marginal.
Support of the baseline output and preferences is explicit. -/
theorem tangent_identity (M : GenerativeModel A S Y) (a : A) (q : FiniteLaw S)
    (hpref : ∀ y, 0 < M.preferences y) (hm : ∀ y, 0 < predictedOutcome M a y) :
    score M a q = expectation q (tangent M a) +
      finiteKL ((channel M a).predictive q) (predictedOutcome M a) := by
  let N := { M with initialState := q }
  have hp : (channel M a).predictive q = predictedOutcome N a :=
    FiniteKernel.predictive_comp _ _ _
  have he : expectation q (tangent M a) =
      crossEntropy (predictedOutcome N a) M.preferences -
      crossEntropy (predictedOutcome N a) (predictedOutcome M a) + ambiguity N a := by
    rw [← hp, cross_predictive, cross_predictive]
    have ha : ambiguity N a =
        expectation q (fun s ↦ expectation ((M.transition a).row s)
          (fun t ↦ entropy (M.likelihood.row t))) :=
      expectation_predictive q (M.transition a) (fun t ↦ entropy (M.likelihood.row t))
    rw [ha]
    simp only [tangent, expectation, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  change expectedFreeEnergy N a = _
  rw [expectedFreeEnergy_eq_risk_add_ambiguity_of_relativeSupport N a (fun y _ ↦ hpref y),
      risk, finiteKL_eq_crossEntropy_sub_entropy _ _ hpref, he, hp,
      finiteKL_eq_crossEntropy_sub_entropy _ _ hm]
  ring

private theorem cell_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y * klFun (x / y) ≤ (x - y)^2 / y := by
  have h : klFun (x / y) ≤ (x / y - 1)^2 := by
    rcases hx.eq_or_lt with h | h
    · simp [← h, klFun_zero]
    · have hr := div_pos h hy
      rw [klFun_apply]
      nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) hr.le]
  apply (mul_le_mul_of_nonneg_left h hy.le).trans_eq
  field_simp

/-- Column intervals permit a quadratic bound on the predictive KL.
The weights use the fixed baseline output, never the perturbed law. -/
theorem predictive_KL_bound (p q : FiniteLaw S) (K : FiniteKernel S Y)
    (lo hi : Y → ℝ) (hcol : ∀ s y, K s y ∈ Set.Icc (lo y) (hi y))
    (hm : ∀ y, 0 < K.predictive p y) {r : ℝ} (hr : totalVariation p q ≤ r) :
    finiteKL (K.predictive q) (K.predictive p) ≤
      ∑ y, ((hi y - lo y) * r)^2 / K.predictive p y := by
  apply sum_le_sum
  intro y _
  apply (cell_bound ((K.predictive q).nonneg y) (hm y)).trans
  apply div_le_div_of_nonneg_right _ (hm y).le
  have hs : |K.predictive q y - K.predictive p y| ≤
      (hi y - lo y) * totalVariation p q :=
    PolicyMargins.score_bound p q (fun s ↦ K s y) (fun s ↦ hcol s y)
  have hwidth : 0 ≤ hi y - lo y := by
    have hne : Nonempty S := by
      by_contra! he
      have h := p.sum_one
      simp at h
    obtain ⟨s⟩ := hne
    exact sub_nonneg.mpr ((hcol s y).1.trans (hcol s y).2)
  exact sq_le_sq.mpr ((hs.trans (mul_le_mul_of_nonneg_left hr hwidth)).trans (le_abs_self _))

/-- With the same initial law in both evaluations, each policy contributes
one predictive KL. The favored policy's term enters with a minus sign. -/
theorem gap_identity (M : GenerativeModel A S Y) (a b : A) (q : FiniteLaw S)
    (hpref : ∀ y, 0 < M.preferences y)
    (ha : ∀ y, 0 < predictedOutcome M a y) (hb : ∀ y, 0 < predictedOutcome M b y) :
    score M b q - score M a q =
    expectation q (fun s ↦ tangent M b s - tangent M a s) +
    finiteKL ((channel M b).predictive q) (predictedOutcome M b) -
    finiteKL ((channel M a).predictive q) (predictedOutcome M a) := by
  rw [tangent_identity M a q hpref ha, tangent_identity M b q hpref hb]
  simp only [expectation, mul_sub, sum_sub_distrib]
  ring

/-- The linearized comparison is exact at the reference belief. -/
theorem tangent_at_base (M : GenerativeModel A S Y) (a : A)
    (hpref : ∀ y, 0 < M.preferences y) (ha : ∀ y, 0 < predictedOutcome M a y) :
    expectation M.initialState (tangent M a) = expectedFreeEnergy M a := by
  have h := tangent_identity M a M.initialState hpref ha
  rw [base_prediction, finiteKL_self, add_zero] at h
  exact h.symm

/-- A uniform certificate on a closed TV ball. Only the channel of policy
a needs a range estimate. For each cap, subtract a quadratic penalty from
the clipped comparison to allow the information gain to move. -/
theorem clipped_efe_bound (M : GenerativeModel A S Y) (a b : A)
    (hpref : ∀ y, 0 < M.preferences y)
    (ha : ∀ y, 0 < predictedOutcome M a y) (hb : ∀ y, 0 < predictedOutcome M b y)
    (lo hi : Y → ℝ) (hcol : ∀ s y, channel M a s y ∈ Set.Icc (lo y) (hi y))
    (lower c : ℝ) (hlo : ∀ s, lower ≤ tangent M b s - tangent M a s) (hc : lower ≤ c)
    (q : FiniteLaw S) {r : ℝ} (hr : totalVariation M.initialState q ≤ r) :
    expectation M.initialState (fun s ↦ min (tangent M b s - tangent M a s) c) -
      (c - lower) * r - (∑ y, ((hi y - lo y) * r)^2 / predictedOutcome M a y) ≤
      score M b q - score M a q := by
  have h := predictive_KL_bound M.initialState q (channel M a) lo hi hcol
    (by rw [base_prediction]; exact ha) hr
  rw [base_prediction] at h
  rw [gap_identity M a b q hpref ha hb]
  apply sub_le_sub _ h
  exact (PolicyMargins.clipped_bound M.initialState q
    (fun s ↦ tangent M b s - tangent M a s) c hlo hc hr).trans
    (le_add_of_nonneg_right (finiteKL_nonneg _ _))

/-- A strict positive lower bound selects the same action for every
admissible belief, with information gain evaluated at that belief. -/
theorem ranking_stable (M : GenerativeModel A S Y) (a b : A)
    (hpref : ∀ y, 0 < M.preferences y)
    (ha : ∀ y, 0 < predictedOutcome M a y) (hb : ∀ y, 0 < predictedOutcome M b y)
    (lo hi : Y → ℝ) (hcol : ∀ s y, channel M a s y ∈ Set.Icc (lo y) (hi y))
    (lower c r : ℝ) (hlo : ∀ s, lower ≤ tangent M b s - tangent M a s) (hc : lower ≤ c)
    (hmargin : (c - lower) * r + (∑ y, ((hi y - lo y) * r)^2 / predictedOutcome M a y) <
      expectation M.initialState (fun s ↦ min (tangent M b s - tangent M a s) c)) :
    ∀ q : FiniteLaw S, totalVariation M.initialState q ≤ r → score M a q < score M b q := by
  intro q hq
  linarith [clipped_efe_bound M a b hpref ha hb lo hi hcol lower c hlo hc q hq]

#print axioms expectation_predictive
#print axioms base_prediction
#print axioms tangent_identity
#print axioms predictive_KL_bound
#print axioms gap_identity
#print axioms tangent_at_base
#print axioms clipped_efe_bound
#print axioms ranking_stable

end InformationMargins
