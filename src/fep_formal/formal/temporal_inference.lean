module
public import FepSketches.controlled_markov
public import FepSketches.variational_duality
public import FepSketches.decision_risk

@[expose] public section

/-!
# Finite temporal and hierarchical inference

This module develops normalized forward filtering, nonnegative backward
information messages, forward--backward smoothing, hierarchical prediction,
and Bayesian model averaging on the shared finite-law carrier.  Every
posterior or smoother exposes its positive-normalizer premise.  An asymmetric
Boolean HMM evaluates the filter, backward evidence, and smoother exactly.
-/

namespace FEP.TemporalInference

open FEP FEP.ControlledMarkov Finset
open scoped BigOperators

variable {State Observation Model Upper Middle : Type*}
  [Fintype State] [Fintype Observation] [Fintype Model]
  [Fintype Upper] [Fintype Middle]

/-- A time-homogeneous finite hidden Markov model. -/
structure FiniteHMM (State Observation : Type*)
    [Fintype State] [Fintype Observation] where
  initial : FiniteLaw State
  transition : FiniteKernel State State
  emission : FiniteKernel State Observation

/-- One hidden-state prediction step. -/
def forwardPrediction (prior : FiniteLaw State)
    (transition : FiniteKernel State State) : FiniteLaw State :=
  transition.predictive prior

/-- Evidence of one observation following a hidden-state transition. -/
def forwardEvidence (prior : FiniteLaw State)
    (transition : FiniteKernel State State)
    (emission : FiniteKernel State Observation) (observation : Observation) : ℝ :=
  emission.predictive (forwardPrediction prior transition) observation

/-- One normalized hidden-Markov forward-filtering update. -/
noncomputable def forwardFilter (prior : FiniteLaw State)
    (transition : FiniteKernel State State)
    (emission : FiniteKernel State Observation) (observation : Observation)
    (hEvidence : 0 < forwardEvidence prior transition emission observation) :
    FiniteLaw State :=
  emission.posterior (forwardPrediction prior transition) observation hEvidence

/-- The forward filter reconstructs the predicted state-observation joint. -/
theorem forwardFilter_reconstruction (prior : FiniteLaw State)
    (transition : FiniteKernel State State)
    (emission : FiniteKernel State Observation) (observation : Observation)
    (hEvidence : 0 < forwardEvidence prior transition emission observation)
    (state : State) :
    forwardFilter prior transition emission observation hEvidence state *
        forwardEvidence prior transition emission observation =
      forwardPrediction prior transition state * emission state observation := by
  exact FiniteKernel.posterior_mul_predictive
    (forwardPrediction prior transition) emission observation hEvidence state

/-- Every positive-evidence forward-filtering update is normalized. -/
theorem forwardFilter_sum_one (prior : FiniteLaw State)
    (transition : FiniteKernel State State)
    (emission : FiniteKernel State Observation) (observation : Observation)
    (hEvidence : 0 < forwardEvidence prior transition emission observation) :
    ∑ state, forwardFilter prior transition emission observation hEvidence state =
      1 :=
  (forwardFilter prior transition emission observation hEvidence).sum_one

/-- Zero observation evidence is explicitly outside the normalized forward
filter's positive-denominator construction boundary. -/
theorem forwardEvidence_zero_boundary (prior : FiniteLaw State)
    (transition : FiniteKernel State State)
    (emission : FiniteKernel State Observation) (observation : Observation)
    (hZero : forwardEvidence prior transition emission observation = 0) :
    ¬0 < forwardEvidence prior transition emission observation := by
  rw [hZero]
  exact lt_irrefl 0

/-- One backward information-message step. -/
noncomputable def backwardMessageStep (transition : FiniteKernel State State)
    (emission : FiniteKernel State Observation) (observation : Observation)
    (nextMessage : State → ℝ) (state : State) : ℝ :=
  ∑ nextState,
    transition state nextState * emission nextState observation *
      nextMessage nextState

/-- Backward recursion over a finite list of future observations. -/
noncomputable def backwardMessage (transition : FiniteKernel State State)
    (emission : FiniteKernel State Observation) :
    List Observation → State → ℝ
  | [], _ => 1
  | observation :: future, state =>
      backwardMessageStep transition emission observation
        (backwardMessage transition emission future) state

/-- Exact successor equation for the backward information recursion. -/
theorem backwardMessage_cons (transition : FiniteKernel State State)
    (emission : FiniteKernel State Observation) (observation : Observation)
    (future : List Observation) (state : State) :
    backwardMessage transition emission (observation :: future) state =
      backwardMessageStep transition emission observation
        (backwardMessage transition emission future) state :=
  rfl

/-- Nonnegative next messages produce a nonnegative backward message. -/
theorem backwardMessage_nonneg (transition : FiniteKernel State State)
    (emission : FiniteKernel State Observation) (observation : Observation)
    (nextMessage : State → ℝ) (hMessage : ∀ state, 0 ≤ nextMessage state)
    (state : State) :
    0 ≤ backwardMessageStep transition emission observation nextMessage state := by
  exact Finset.sum_nonneg fun nextState _ =>
    mul_nonneg
      (mul_nonneg (transition.nonneg state nextState)
        (emission.nonneg nextState observation))
      (hMessage nextState)

/-- Evidence evaluated from the initial law and one backward message. -/
noncomputable def backwardEvidence (prior : FiniteLaw State)
    (transition : FiniteKernel State State)
    (emission : FiniteKernel State Observation) (observation : Observation) : ℝ :=
  ∑ state, prior state *
    backwardMessageStep transition emission observation (fun _ => 1) state

/-- Forward marginalization and the one-step backward message compute the same
observation evidence. -/
theorem forward_backward_evidence_agree (prior : FiniteLaw State)
    (transition : FiniteKernel State State)
    (emission : FiniteKernel State Observation) (observation : Observation) :
    forwardEvidence prior transition emission observation =
      backwardEvidence prior transition emission observation := by
  simp only [forwardEvidence, forwardPrediction, backwardEvidence,
    backwardMessageStep, FiniteKernel.predictive_mass, mul_one]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro state _
  apply Finset.sum_congr rfl
  intro nextState _
  ring

/-- Normalizer for a filtered law tilted by a backward information message. -/
noncomputable def smoothingNormalizer (filtered : FiniteLaw State)
    (backward : State → ℝ) : ℝ :=
  ∑ state, filtered state * backward state

/-- Weighting a deterministic readout has the same normalizer as weighting its
fine law by the pulled-back message. The finite-sum identity permits signed weights. -/
theorem smoothingNormalizer_map {Label : Type*} [Fintype Label] [DecidableEq Label]
    (filtered : FiniteLaw State) (readout : State → Label) (backward : Label → ℝ) :
    smoothingNormalizer (filtered.map readout) backward =
      smoothingNormalizer filtered (fun state => backward (readout state)) := by
  unfold smoothingNormalizer
  simp only [FiniteLaw.map_mass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro state _
  simp [ite_mul, eq_comm]

/-- Normalized forward--backward smoothing marginal at positive normalizer. -/
noncomputable def forwardBackwardSmoothing (filtered : FiniteLaw State)
    (backward : State → ℝ) (hBackward : ∀ state, 0 ≤ backward state)
    (hNormalizer : 0 < smoothingNormalizer filtered backward) : FiniteLaw State where
  mass state := filtered state * backward state /
    smoothingNormalizer filtered backward
  nonneg state := div_nonneg
    (mul_nonneg (filtered.nonneg state) (hBackward state)) hNormalizer.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hNormalizer)

/-- Smoothing mass times its normalizer is the forward--backward product. -/
theorem forwardBackwardSmoothing_factorization (filtered : FiniteLaw State)
    (backward : State → ℝ) (hBackward : ∀ state, 0 ≤ backward state)
    (hNormalizer : 0 < smoothingNormalizer filtered backward) (state : State) :
    forwardBackwardSmoothing filtered backward hBackward hNormalizer state *
        smoothingNormalizer filtered backward =
      filtered state * backward state := by
  exact div_mul_cancel₀ _ (ne_of_gt hNormalizer)

/-- At positive evidence, a backward message that factors through a
deterministic readout can be applied before or after that readout. -/
theorem forwardBackwardSmoothing_map {Label : Type*} [Fintype Label] [DecidableEq Label]
    (filtered : FiniteLaw State) (readout : State → Label)
    (backward : Label → ℝ) (hBackward : ∀ label, 0 ≤ backward label)
    (hNormalizer : 0 < smoothingNormalizer (filtered.map readout) backward) :
    (forwardBackwardSmoothing filtered (fun state => backward (readout state))
      (fun state => hBackward (readout state))
      (by rw [← smoothingNormalizer_map filtered readout backward]; exact hNormalizer)).map
        readout =
      forwardBackwardSmoothing (filtered.map readout) backward hBackward hNormalizer := by
  apply FiniteLaw.ext_mass
  funext label
  change (∑ state, if readout state = label then
      filtered state * backward (readout state) /
        smoothingNormalizer filtered (fun x => backward (readout x)) else 0) =
    (filtered.map readout) label * backward label /
      smoothingNormalizer (filtered.map readout) backward
  rw [← smoothingNormalizer_map filtered readout backward, FiniteLaw.map_mass,
    Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro state _
  by_cases hs : readout state = label <;> simp [hs]

/-- Every positive-normalizer smoothing marginal sums exactly to one. -/
theorem forwardBackwardSmoothing_sum_one (filtered : FiniteLaw State)
    (backward : State → ℝ) (hBackward : ∀ state, 0 ≤ backward state)
    (hNormalizer : 0 < smoothingNormalizer filtered backward) :
    ∑ state, forwardBackwardSmoothing filtered backward hBackward hNormalizer state =
      1 :=
  (forwardBackwardSmoothing filtered backward hBackward hNormalizer).sum_one

/-- A zero smoothing normalizer cannot satisfy the construction's required
positive-evidence boundary. -/
theorem smoothingNormalizer_zero_boundary (filtered : FiniteLaw State)
    (backward : State → ℝ)
    (hZero : smoothingNormalizer filtered backward = 0) :
    ¬0 < smoothingNormalizer filtered backward := by
  rw [hZero]
  exact lt_irrefl 0

section PairedReadCalibration

/-- With cause-specific reads and conditionally independent detection, the
positive overlap of two reads identifies the latent mass of the cause. -/
theorem pairedRead_prevalence_identified
    {prevalence sensitivityOne sensitivityTwo readOne readTwo overlap : ℝ}
    (hOne : readOne = prevalence * sensitivityOne)
    (hTwo : readTwo = prevalence * sensitivityTwo)
    (hOverlap : overlap = prevalence * sensitivityOne * sensitivityTwo)
    (hPositive : 0 < overlap) :
    readOne * readTwo / overlap = prevalence := by
  apply (div_eq_iff (ne_of_gt hPositive)).2
  rw [hOne, hTwo, hOverlap]
  ring

/-- Independent reads also identify each sensitivity from the overlap and the
other read's positive marginal. -/
theorem pairedRead_sensitivities_identified
    {prevalence sensitivityOne sensitivityTwo readOne readTwo overlap : ℝ}
    (hOne : readOne = prevalence * sensitivityOne)
    (hTwo : readTwo = prevalence * sensitivityTwo)
    (hOverlap : overlap = prevalence * sensitivityOne * sensitivityTwo)
    (hPositiveOne : 0 < readOne) (hPositiveTwo : 0 < readTwo) :
    overlap / readTwo = sensitivityOne ∧ overlap / readOne = sensitivityTwo := by
  constructor
  · apply (div_eq_iff (ne_of_gt hPositiveTwo)).2
    rw [hOverlap, hTwo]
    ring
  · apply (div_eq_iff (ne_of_gt hPositiveOne)).2
    rw [hOverlap, hOne]
    ring

/-- A read restricted to a single cause has evidence equal to the mass of
that cause times its conditional read weight. -/
theorem smoothingNormalizer_eq_mul_of_specific (prior : FiniteLaw State)
    (cause : State) (weight : State → ℝ)
    (hSpecific : ∀ state, state ≠ cause → weight state = 0) :
    smoothingNormalizer prior weight = prior cause * weight cause := by
  classical
  rw [smoothingNormalizer, Finset.sum_eq_single cause]
  · intro state _ hDifferent
    rw [hSpecific state hDifferent, mul_zero]
  · simp

/-- For finite law evidence, per-cause specificity and a product likelihood
for the paired detection recover the latent cause mass. No inverse is
provided at zero paired evidence. -/
theorem pairedRead_prevalence_of_specific (prior : FiniteLaw State)
    (cause : State) (weightOne weightTwo : State → ℝ)
    (hOne : ∀ state, state ≠ cause → weightOne state = 0)
    (hTwo : ∀ state, state ≠ cause → weightTwo state = 0)
    (hPositive : 0 < smoothingNormalizer prior
      (fun state => weightOne state * weightTwo state)) :
    smoothingNormalizer prior weightOne * smoothingNormalizer prior weightTwo /
      smoothingNormalizer prior (fun state => weightOne state * weightTwo state) =
        prior cause := by
  have hBoth : ∀ state, state ≠ cause → weightOne state * weightTwo state = 0 := by
    intro state hDifferent
    simp [hOne state hDifferent]
  have hOverlap := smoothingNormalizer_eq_mul_of_specific prior cause _ hBoth
  exact pairedRead_prevalence_identified
    (smoothingNormalizer_eq_mul_of_specific prior cause weightOne hOne)
    (smoothingNormalizer_eq_mul_of_specific prior cause weightTwo hTwo)
    (hOverlap.trans (mul_assoc _ _ _).symm) hPositive

/-- The three visible cells and the hidden double miss form nonnegative joint
masses at the specified cause. The rows need no independence assumption. -/
def PairedReadCellsFeasible (prevalence readOne readTwo overlap : ℝ) : Prop :=
  ∃ oneOnly twoOnly missed : ℝ,
    0 ≤ overlap ∧ 0 ≤ oneOnly ∧ 0 ≤ twoOnly ∧ 0 ≤ missed ∧
      oneOnly + overlap = readOne ∧ twoOnly + overlap = readTwo ∧
      oneOnly + twoOnly + overlap + missed = prevalence

/-- Dependent read cells are feasible exactly when the overlap fits each
marginal and the latent prevalence covers the mass of their union. -/
theorem pairedRead_cells_feasible_iff (prevalence readOne readTwo overlap : ℝ) :
    PairedReadCellsFeasible prevalence readOne readTwo overlap ↔
      0 ≤ overlap ∧ overlap ≤ readOne ∧ overlap ≤ readTwo ∧
        readOne + readTwo - overlap ≤ prevalence := by
  constructor
  · rintro ⟨oneOnly, twoOnly, missed, hOverlap, hOneOnly, hTwoOnly, hMissed,
      hOne, hTwo, hTotal⟩
    exact ⟨hOverlap, by linarith, by linarith, by linarith⟩
  · rintro ⟨hOverlap, hOne, hTwo, hUnion⟩
    refine ⟨readOne - overlap, readTwo - overlap,
      prevalence - (readOne + readTwo - overlap),
      hOverlap, sub_nonneg.mpr hOne, sub_nonneg.mpr hTwo, sub_nonneg.mpr hUnion,
      ?_, ?_, ?_⟩ <;> ring

/-- If only the total mass of two specific causes is known, each point of the
displayed interval admits compatible dependent read cells for both causes. -/
theorem pairedRead_competing_prevalence_interval
    (total prevalence readOneA readTwoA overlapA readOneB readTwoB overlapB : ℝ)
    (hOverlapA : 0 ≤ overlapA) (hOneA : overlapA ≤ readOneA)
    (hTwoA : overlapA ≤ readTwoA)
    (hOverlapB : 0 ≤ overlapB) (hOneB : overlapB ≤ readOneB)
    (hTwoB : overlapB ≤ readTwoB) :
    (PairedReadCellsFeasible prevalence readOneA readTwoA overlapA ∧
      PairedReadCellsFeasible (total - prevalence) readOneB readTwoB overlapB) ↔
        (readOneA + readTwoA - overlapA ≤ prevalence ∧
          prevalence ≤ total - (readOneB + readTwoB - overlapB)) := by
  simp only [pairedRead_cells_feasible_iff, hOverlapA, hOneA, hTwoA,
    hOverlapB, hOneB, hTwoB, true_and]
  constructor <;> rintro ⟨hA, hB⟩ <;> exact ⟨hA, by linarith⟩

end PairedReadCalibration

section TerminalTilt

variable {Terminal : Type*} [Fintype Terminal]

/-- Tilt each transition row by a nonnegative terminal weight. A row with zero
normalizer takes the explicitly supplied fallback law. -/
noncomputable def terminalTiltKernel (transition : FiniteKernel State Terminal)
    (weight : Terminal → ℝ) (hWeight : ∀ y, 0 ≤ weight y) (fallback : FiniteLaw Terminal) :
    FiniteKernel State Terminal where
  mass x y := if h : 0 < smoothingNormalizer (transition.row x) weight then
    forwardBackwardSmoothing (transition.row x) weight hWeight h y
    else fallback y
  nonneg x y := by
    split
    · exact (forwardBackwardSmoothing (transition.row x) weight hWeight _).nonneg y
    · exact fallback.nonneg y
  sum_one x := by
    by_cases h : 0 < smoothingNormalizer (transition.row x) weight
    · simpa only [dite_eq_left h] using
        (forwardBackwardSmoothing (transition.row x) weight hWeight h).sum_one
    · simpa only [dite_eq_right h] using fallback.sum_one

/-- The tilted mass times its row normalizer recovers the original weighted mass.
Every weighted atom is zero on a zero-normalizer row, independently of fallback. -/
theorem terminalTiltKernel_factorization (transition : FiniteKernel State Terminal)
    (weight : Terminal → ℝ) (hWeight : ∀ y, 0 ≤ weight y) (fallback : FiniteLaw Terminal)
    (x : State) (y : Terminal) :
    terminalTiltKernel transition weight hWeight fallback x y *
        smoothingNormalizer (transition.row x) weight = transition x y * weight y := by
  change (if h : 0 < smoothingNormalizer (transition.row x) weight then
      forwardBackwardSmoothing (transition.row x) weight hWeight h y else fallback y) *
    smoothingNormalizer (transition.row x) weight = transition x y * weight y
  by_cases h : 0 < smoothingNormalizer (transition.row x) weight
  · rw [dite_eq_left h]
    exact forwardBackwardSmoothing_factorization (transition.row x) weight hWeight h y
  · rw [dite_eq_right h]
    have hnonneg (z : Terminal) : 0 ≤ transition x z * weight z :=
      mul_nonneg (transition.nonneg x z) (hWeight z)
    have hzero : smoothingNormalizer (transition.row x) weight = 0 :=
      le_antisymm (le_of_not_gt h) (Finset.sum_nonneg fun z _ => hnonneg z)
    have hterm : transition x y * weight y ≤ smoothingNormalizer (transition.row x) weight :=
      Finset.single_le_sum (fun z _ => hnonneg z) (Finset.mem_univ y)
    rw [hzero] at hterm
    rw [hzero, mul_zero, le_antisymm hterm (hnonneg y)]

/-- Heterogeneous backward propagation of a terminal information weight. -/
noncomputable def terminalBackwardWeight (transition : FiniteKernel State Terminal)
    (weight : Terminal → ℝ) (x : State) : ℝ :=
  smoothingNormalizer (transition.row x) weight

/-- Nonnegative endpoint weights propagate to nonnegative backward messages. -/
theorem terminalBackwardWeight_nonneg (transition : FiniteKernel State Terminal)
    (weight : Terminal → ℝ) (hWeight : ∀ y, 0 ≤ weight y) (x : State) :
    0 ≤ terminalBackwardWeight transition weight x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (transition.nonneg x y) (hWeight y)

/-- Tilting the source by its backward message and then tilting each row. -/
noncomputable def terminalTiltJoint (prior : FiniteLaw State)
    (transition : FiniteKernel State Terminal) (weight : Terminal → ℝ)
    (hWeight : ∀ y, 0 ≤ weight y)
    (hEvidence : 0 < smoothingNormalizer prior (terminalBackwardWeight transition weight))
    (fallback : FiniteLaw Terminal) : FiniteLaw (State × Terminal) :=
  FiniteKernel.joint
    (forwardBackwardSmoothing prior (terminalBackwardWeight transition weight)
      (terminalBackwardWeight_nonneg transition weight hWeight) hEvidence)
    (terminalTiltKernel transition weight hWeight fallback)

/-- Joint endpoint evidence is the source-averaged backward message. -/
theorem terminalTiltJoint_normalizer (prior : FiniteLaw State)
    (transition : FiniteKernel State Terminal) (weight : Terminal → ℝ) :
    smoothingNormalizer (FiniteKernel.joint prior transition) (fun xy => weight xy.2) =
      smoothingNormalizer prior (terminalBackwardWeight transition weight) := by
  simp only [smoothingNormalizer, FiniteKernel.joint,
    Fintype.sum_prod_type, terminalBackwardWeight, FiniteKernel.row]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- A null backward row has zero mass in the tilted source, even if reachable. -/
theorem terminalTiltSource_null (prior : FiniteLaw State)
    (transition : FiniteKernel State Terminal) (weight : Terminal → ℝ)
    (hWeight : ∀ y, 0 ≤ weight y)
    (hEvidence : 0 < smoothingNormalizer prior (terminalBackwardWeight transition weight))
    (x : State) (hNull : terminalBackwardWeight transition weight x = 0) :
    forwardBackwardSmoothing prior (terminalBackwardWeight transition weight)
      (terminalBackwardWeight_nonneg transition weight hWeight) hEvidence x = 0 := by
  change prior x * terminalBackwardWeight transition weight x / smoothingNormalizer prior (terminalBackwardWeight transition weight) = 0
  rw [hNull, mul_zero, zero_div]

/-- Exact tilted joint mass, with no positivity assumption on individual rows. -/
theorem terminalTiltJoint_mass (prior : FiniteLaw State)
    (transition : FiniteKernel State Terminal) (weight : Terminal → ℝ)
    (hWeight : ∀ y, 0 ≤ weight y)
    (hEvidence : 0 < smoothingNormalizer prior (terminalBackwardWeight transition weight))
    (fallback : FiniteLaw Terminal) (x : State) (y : Terminal) :
    terminalTiltJoint prior transition weight hWeight hEvidence fallback (x, y) =
      prior x * transition x y * weight y /
        smoothingNormalizer prior (terminalBackwardWeight transition weight) := by
  change (prior x * terminalBackwardWeight transition weight x / smoothingNormalizer prior (terminalBackwardWeight transition weight)) *
    terminalTiltKernel transition weight hWeight fallback x y = _
  calc
    _ = prior x * (terminalTiltKernel transition weight hWeight fallback x y *
        smoothingNormalizer (transition.row x) weight) / smoothingNormalizer prior (terminalBackwardWeight transition weight) := by
      unfold terminalBackwardWeight
      ring
    _ = _ := by rw [terminalTiltKernel_factorization]; ring

/-- Initial-law tilting and tilted transitions equal smoothing of the joint law. -/
theorem terminalTiltJoint_eq_smoothing (prior : FiniteLaw State)
    (transition : FiniteKernel State Terminal) (weight : Terminal → ℝ)
    (hWeight : ∀ y, 0 ≤ weight y)
    (hEvidence : 0 < smoothingNormalizer prior (terminalBackwardWeight transition weight))
    (fallback : FiniteLaw Terminal) :
    terminalTiltJoint prior transition weight hWeight hEvidence fallback =
      forwardBackwardSmoothing (FiniteKernel.joint prior transition) (fun xy => weight xy.2)
        (fun xy => hWeight xy.2)
        (by rw [terminalTiltJoint_normalizer]; exact hEvidence) := by
  apply FiniteLaw.ext_mass
  funext xy
  rcases xy with ⟨x, y⟩
  rw [show (terminalTiltJoint prior transition weight hWeight hEvidence fallback).mass (x, y) =
    prior x * transition x y * weight y / smoothingNormalizer prior (terminalBackwardWeight transition weight) from
      terminalTiltJoint_mass prior transition weight hWeight hEvidence fallback x y]
  change _ = (prior x * transition x y) * weight y /
    smoothingNormalizer (FiniteKernel.joint prior transition) (fun xy => weight xy.2)
  rw [terminalTiltJoint_normalizer]

/-- Both arbitrary fallbacks induce identically the same supported joint law. -/
theorem terminalTiltJoint_fallback_invariant (prior : FiniteLaw State)
    (transition : FiniteKernel State Terminal) (weight : Terminal → ℝ)
    (hWeight : ∀ y, 0 ≤ weight y)
    (hEvidence : 0 < smoothingNormalizer prior (terminalBackwardWeight transition weight))
    (fallback₁ fallback₂ : FiniteLaw Terminal) :
    terminalTiltJoint prior transition weight hWeight hEvidence fallback₁ =
      terminalTiltJoint prior transition weight hWeight hEvidence fallback₂ := by
  rw [terminalTiltJoint_eq_smoothing, terminalTiltJoint_eq_smoothing]

/-- A heterogeneous two-step path kernel retains the intermediate state. -/
noncomputable def terminalTwoStepKernel (earlier : FiniteKernel State Middle)
    (later : FiniteKernel Middle Terminal) : FiniteKernel State (Middle × Terminal) where
  mass x mt := earlier x mt.1 * later mt.1 mt.2
  nonneg x mt := mul_nonneg (earlier.nonneg x mt.1) (later.nonneg mt.1 mt.2)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, later.sum_one, mul_one]
    exact earlier.sum_one x

/-- The full unconditioned law on source, intermediate and terminal states. -/
noncomputable def terminalTwoStepPath (prior : FiniteLaw State)
    (earlier : FiniteKernel State Middle) (later : FiniteKernel Middle Terminal) :
    FiniteLaw (State × Middle × Terminal) :=
  FiniteKernel.joint prior (terminalTwoStepKernel earlier later)

/-- Two-step backward messages agree with propagation through the composite. -/
theorem terminalTiltTwoStep_weight (earlier : FiniteKernel State Middle)
    (later : FiniteKernel Middle Terminal) (weight : Terminal → ℝ) (x : State) :
    terminalBackwardWeight earlier (terminalBackwardWeight later weight) x =
      terminalBackwardWeight (FiniteKernel.comp later earlier) weight x := by
  simp only [terminalBackwardWeight, smoothingNormalizer, FiniteKernel.row,
    FiniteKernel.comp]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Path endpoint evidence equals the twice-propagated source normalizer. -/
theorem terminalTwoStepPath_normalizer (prior : FiniteLaw State)
    (earlier : FiniteKernel State Middle) (later : FiniteKernel Middle Terminal)
    (weight : Terminal → ℝ) :
    smoothingNormalizer (terminalTwoStepPath prior earlier later) (fun p => weight p.2.2) =
      smoothingNormalizer prior
        (terminalBackwardWeight earlier (terminalBackwardWeight later weight)) := by
  simp only [smoothingNormalizer, terminalTwoStepPath, FiniteKernel.joint,
    terminalTwoStepKernel, Fintype.sum_prod_type,
    terminalBackwardWeight, FiniteKernel.row]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Source tilt followed by the two time-inhomogeneous tilted kernels. -/
noncomputable def terminalTiltTwoStepPath (prior : FiniteLaw State)
    (earlier : FiniteKernel State Middle) (later : FiniteKernel Middle Terminal)
    (weight : Terminal → ℝ) (hWeight : ∀ y, 0 ≤ weight y)
    (hEvidence : 0 < smoothingNormalizer prior
      (terminalBackwardWeight earlier (terminalBackwardWeight later weight)))
    (middleFallback : FiniteLaw Middle) (terminalFallback : FiniteLaw Terminal) :
    FiniteLaw (State × Middle × Terminal) :=
  terminalTwoStepPath
    (forwardBackwardSmoothing prior
      (terminalBackwardWeight earlier (terminalBackwardWeight later weight))
      (terminalBackwardWeight_nonneg earlier _
        (terminalBackwardWeight_nonneg later weight hWeight)) hEvidence)
    (terminalTiltKernel earlier (terminalBackwardWeight later weight)
      (terminalBackwardWeight_nonneg later weight hWeight) middleFallback)
    (terminalTiltKernel later weight hWeight terminalFallback)

/-- Full path factorization cancels both backward messages, including null rows. -/
theorem terminalTiltTwoStepPath_mass (prior : FiniteLaw State)
    (earlier : FiniteKernel State Middle) (later : FiniteKernel Middle Terminal)
    (weight : Terminal → ℝ) (hWeight : ∀ y, 0 ≤ weight y)
    (hEvidence : 0 < smoothingNormalizer prior
      (terminalBackwardWeight earlier (terminalBackwardWeight later weight)))
    (middleFallback : FiniteLaw Middle) (terminalFallback : FiniteLaw Terminal)
    (x : State) (m : Middle) (t : Terminal) :
    terminalTiltTwoStepPath prior earlier later weight hWeight hEvidence
      middleFallback terminalFallback (x, m, t) =
      prior x * earlier x m * later m t * weight t /
        smoothingNormalizer prior
          (terminalBackwardWeight earlier (terminalBackwardWeight later weight)) := by
  let hMid := terminalBackwardWeight_nonneg later weight hWeight
  let k₁ := terminalTiltKernel earlier (terminalBackwardWeight later weight) hMid middleFallback
  let k₂ := terminalTiltKernel later weight hWeight terminalFallback
  change (prior x * terminalBackwardWeight earlier (terminalBackwardWeight later weight) x / smoothingNormalizer prior
          (terminalBackwardWeight earlier (terminalBackwardWeight later weight)))
    * (k₁ x m * k₂ m t) = _
  calc
    _ = prior x * (k₁ x m * smoothingNormalizer (earlier.row x)
        (terminalBackwardWeight later weight)) * k₂ m t / smoothingNormalizer prior
          (terminalBackwardWeight earlier (terminalBackwardWeight later weight)) := by
      unfold terminalBackwardWeight
      ring
    _ = prior x * (earlier x m * terminalBackwardWeight later weight m) * k₂ m t / smoothingNormalizer prior
          (terminalBackwardWeight earlier (terminalBackwardWeight later weight)) := by
      rw [show k₁ x m * _ = _ from terminalTiltKernel_factorization earlier _ hMid middleFallback x m]
    _ = prior x * earlier x m * (k₂ m t * smoothingNormalizer (later.row m) weight) / smoothingNormalizer prior
          (terminalBackwardWeight earlier (terminalBackwardWeight later weight)) := by
      unfold terminalBackwardWeight
      ring
    _ = _ := by
      rw [show k₂ m t * _ = _ from terminalTiltKernel_factorization later weight hWeight terminalFallback m t]
      ring

/-- Two-step tilted path law equals endpoint smoothing of the original path. -/
theorem terminalTiltTwoStepPath_eq_smoothing (prior : FiniteLaw State)
    (earlier : FiniteKernel State Middle) (later : FiniteKernel Middle Terminal)
    (weight : Terminal → ℝ) (hWeight : ∀ y, 0 ≤ weight y)
    (hEvidence : 0 < smoothingNormalizer prior
      (terminalBackwardWeight earlier (terminalBackwardWeight later weight)))
    (middleFallback : FiniteLaw Middle) (terminalFallback : FiniteLaw Terminal) :
    terminalTiltTwoStepPath prior earlier later weight hWeight hEvidence
      middleFallback terminalFallback =
    forwardBackwardSmoothing (terminalTwoStepPath prior earlier later)
      (fun p => weight p.2.2) (fun p => hWeight p.2.2)
      (by rw [terminalTwoStepPath_normalizer]; exact hEvidence) := by
  apply FiniteLaw.ext_mass
  funext ⟨x, m, t⟩
  rw [show (terminalTiltTwoStepPath prior earlier later weight hWeight hEvidence
    middleFallback terminalFallback).mass (x, m, t) = _ from
      terminalTiltTwoStepPath_mass prior earlier later weight hWeight hEvidence
        middleFallback terminalFallback x m t]
  change _ = (prior x * (earlier x m * later m t)) * weight t /
    smoothingNormalizer (terminalTwoStepPath prior earlier later) (fun p => weight p.2.2)
  rw [terminalTwoStepPath_normalizer]
  ring

/-- The complete path law is invariant to both independent null-row fallbacks. -/
theorem terminalTiltTwoStepPath_fallback_invariant (prior : FiniteLaw State)
    (earlier : FiniteKernel State Middle) (later : FiniteKernel Middle Terminal)
    (weight : Terminal → ℝ) (hWeight : ∀ y, 0 ≤ weight y)
    (hEvidence : 0 < smoothingNormalizer prior
      (terminalBackwardWeight earlier (terminalBackwardWeight later weight)))
    (middleFallback₁ middleFallback₂ : FiniteLaw Middle)
    (terminalFallback₁ terminalFallback₂ : FiniteLaw Terminal) :
    terminalTiltTwoStepPath prior earlier later weight hWeight hEvidence
      middleFallback₁ terminalFallback₁ =
    terminalTiltTwoStepPath prior earlier later weight hWeight hEvidence
      middleFallback₂ terminalFallback₂ := by
  rw [terminalTiltTwoStepPath_eq_smoothing, terminalTiltTwoStepPath_eq_smoothing]

/-- On a positive backward source row, tilting commutes with kernel composition. -/
theorem terminalTiltKernel_comp_of_pos (earlier : FiniteKernel State Middle)
    (later : FiniteKernel Middle Terminal) (weight : Terminal → ℝ)
    (hWeight : ∀ y, 0 ≤ weight y) (middleFallback : FiniteLaw Middle)
    (terminalFallback : FiniteLaw Terminal) (x : State) (t : Terminal)
    (hPos : 0 < terminalBackwardWeight earlier (terminalBackwardWeight later weight) x) :
    terminalTiltKernel (FiniteKernel.comp later earlier) weight hWeight terminalFallback x t =
      FiniteKernel.comp (terminalTiltKernel later weight hWeight terminalFallback)
        (terminalTiltKernel earlier (terminalBackwardWeight later weight)
          (terminalBackwardWeight_nonneg later weight hWeight) middleFallback) x t := by
  let hMid := terminalBackwardWeight_nonneg later weight hWeight
  let k₁ := terminalTiltKernel earlier (terminalBackwardWeight later weight) hMid middleFallback
  let k₂ := terminalTiltKernel later weight hWeight terminalFallback
  have hNorm := terminalTiltTwoStep_weight earlier later weight x
  apply (mul_right_cancel₀ (ne_of_gt hPos))
  have hComposite : terminalTiltKernel (FiniteKernel.comp later earlier) weight hWeight
      terminalFallback x t * terminalBackwardWeight earlier (terminalBackwardWeight later weight) x =
      FiniteKernel.comp later earlier x t * weight t := by
    rw [hNorm]
    exact terminalTiltKernel_factorization _ weight hWeight terminalFallback x t
  rw [hComposite]
  change _ = (∑ m, k₁ x m * k₂ m t) * _
  rw [Finset.sum_mul]
  calc
    _ = ∑ m, earlier x m * (later m t * weight t) := by
      simp only [FiniteKernel.comp]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      calc
        _ = earlier x m * (k₂ m t * smoothingNormalizer (later.row m) weight) := by
          rw [show k₂ m t * _ = _ from terminalTiltKernel_factorization later weight hWeight terminalFallback m t]
        _ = (k₁ x m * smoothingNormalizer (earlier.row x)
            (terminalBackwardWeight later weight)) * k₂ m t := by
          rw [show k₁ x m * _ = _ from terminalTiltKernel_factorization earlier _ hMid middleFallback x m]
          unfold terminalBackwardWeight
          ring
        _ = _ := by unfold terminalBackwardWeight; ring

/-- A rational terminal event with a surviving state and a null state. -/
def boolTerminalEvent (b : Bool) : ℝ := if b then 1 else 0

/-- Uniform initial preparation sees positive terminal evidence of exactly 1/2. -/
theorem boolTerminalTwoStep_evidence :
    smoothingNormalizer (FiniteLaw.uniform : FiniteLaw Bool)
      (terminalBackwardWeight (FiniteKernel.identity : FiniteKernel Bool Bool)
        (terminalBackwardWeight (FiniteKernel.identity : FiniteKernel Bool Bool)
          boolTerminalEvent)) = 1 / 2 := by
  norm_num [smoothingNormalizer, terminalBackwardWeight, FiniteLaw.uniform,
    FiniteKernel.row, FiniteKernel.identity, FiniteKernel.deterministic,
    boolTerminalEvent, Fintype.sum_bool]

/-- A reachable path survives, while another reachable intermediate row is null. -/
theorem boolTerminalTwoStep_reachable_null_witness :
    terminalTwoStepPath (FiniteLaw.uniform : FiniteLaw Bool)
      FiniteKernel.identity FiniteKernel.identity (true, true, true) = 1 / 2 ∧
    terminalTwoStepPath (FiniteLaw.uniform : FiniteLaw Bool)
      FiniteKernel.identity FiniteKernel.identity (false, false, false) = 1 / 2 ∧
    terminalBackwardWeight (FiniteKernel.identity : FiniteKernel Bool Bool)
      boolTerminalEvent false = 0 := by
  norm_num [terminalTwoStepPath, terminalTwoStepKernel, FiniteKernel.joint,
    terminalBackwardWeight, smoothingNormalizer, FiniteLaw.uniform, FiniteKernel.row,
    FiniteKernel.identity, FiniteKernel.deterministic, boolTerminalEvent, Fintype.sum_bool]

/-- The surviving tilted path has mass one for either choice of fallbacks. -/
theorem boolTerminalTwoStep_positive_path (middleFallback terminalFallback : FiniteLaw Bool) :
    terminalTiltTwoStepPath (FiniteLaw.uniform : FiniteLaw Bool)
      FiniteKernel.identity FiniteKernel.identity boolTerminalEvent
      (by intro b; cases b <;> norm_num [boolTerminalEvent])
      (by rw [boolTerminalTwoStep_evidence]; norm_num)
      middleFallback terminalFallback (true, true, true) = 1 := by
  rw [terminalTiltTwoStepPath_mass, boolTerminalTwoStep_evidence]
  norm_num [FiniteLaw.uniform, FiniteKernel.identity, FiniteKernel.deterministic,
    boolTerminalEvent]

/-- Concrete fallback invariance uses provably distinct middle and terminal laws. -/
theorem boolTerminalTwoStep_distinct_fallbacks :
    (FiniteLaw.pointMass true : FiniteLaw Bool) ≠ FiniteLaw.pointMass false ∧
    terminalTiltTwoStepPath (FiniteLaw.uniform : FiniteLaw Bool)
      FiniteKernel.identity FiniteKernel.identity boolTerminalEvent
      (by intro b; cases b <;> norm_num [boolTerminalEvent])
      (by rw [boolTerminalTwoStep_evidence]; norm_num)
      (FiniteLaw.pointMass true) (FiniteLaw.pointMass true) =
    terminalTiltTwoStepPath (FiniteLaw.uniform : FiniteLaw Bool)
      FiniteKernel.identity FiniteKernel.identity boolTerminalEvent
      (by intro b; cases b <;> norm_num [boolTerminalEvent])
      (by rw [boolTerminalTwoStep_evidence]; norm_num)
      (FiniteLaw.pointMass false) (FiniteLaw.pointMass false) := by
  constructor
  · intro h
    have := congrArg (fun p : FiniteLaw Bool => p true) h
    norm_num [FiniteLaw.pointMass] at this
  · exact terminalTiltTwoStepPath_fallback_invariant _ _ _ _ _ _ _ _ _ _

end TerminalTilt

/-- One normalized variational state update, expressed as a prior-weighted
Boltzmann tilt on the shared finite-law carrier. -/
noncomputable def variationalStateUpdate (prior : FiniteLaw State)
    (energy : State → ℝ) : FiniteLaw State :=
  boltzmannPosterior prior energy

/-- A one-step finite variational state update is normalized. -/
theorem variationalStateUpdate_sum_one (prior : FiniteLaw State)
    (energy : State → ℝ) :
    ∑ state, variationalStateUpdate prior energy state = 1 :=
  (variationalStateUpdate prior energy).sum_one

/-- A normalized variational state mass reconstructs its unnormalized tilt. -/
theorem variationalStateUpdate_reconstruction (prior : FiniteLaw State)
    (energy : State → ℝ) (state : State) :
    variationalStateUpdate prior energy state * boltzmannPartition prior energy =
      boltzmannWeight prior energy state :=
  boltzmannPosterior_mul_partition prior energy state

/-- Zero variational energy is the identity update on every finite prior. -/
theorem variationalStateUpdate_zero_energy (prior : FiniteLaw State) :
    variationalStateUpdate prior (fun _ => 0) = prior := by
  exact boltzmannPosterior_zero_energy prior

/-- Predict through a two-level finite hierarchy. -/
def hierarchicalPredictive (top : FiniteLaw Upper)
    (upperKernel : FiniteKernel Upper Middle)
    (lowerKernel : FiniteKernel Middle Observation) : FiniteLaw Observation :=
  lowerKernel.predictive (upperKernel.predictive top)

/-- Two-level hierarchical prediction is prediction through the composed
normalized kernel. -/
theorem hierarchicalPredictive_eq (top : FiniteLaw Upper)
    (upperKernel : FiniteKernel Upper Middle)
    (lowerKernel : FiniteKernel Middle Observation) :
    hierarchicalPredictive top upperKernel lowerKernel =
      (FiniteKernel.comp lowerKernel upperKernel).predictive top := by
  exact (FiniteKernel.predictive_comp top lowerKernel upperKernel).symm

/-- Pointwise two-level predictive factorization. -/
theorem hierarchicalPredictive_mass (top : FiniteLaw Upper)
    (upperKernel : FiniteKernel Upper Middle)
    (lowerKernel : FiniteKernel Middle Observation) (observation : Observation) :
    hierarchicalPredictive top upperKernel lowerKernel observation =
      ∑ middle,
        (∑ upper, top upper * upperKernel upper middle) *
          lowerKernel middle observation :=
  rfl

/-- Bayesian model-averaged predictive law. -/
def modelAverage (modelPrior : FiniteLaw Model)
    (modelPredictive : FiniteKernel Model Observation) : FiniteLaw Observation :=
  modelPredictive.predictive modelPrior

/-- Bayesian model averaging expands into its finite predictive mixture. -/
theorem modelAverage_mass (modelPrior : FiniteLaw Model)
    (modelPredictive : FiniteKernel Model Observation)
    (observation : Observation) :
    modelAverage modelPrior modelPredictive observation =
      ∑ model, modelPrior model * modelPredictive model observation :=
  rfl

/-- Every Bayesian model-averaged predictive law is normalized. -/
theorem modelAverage_sum_one (modelPrior : FiniteLaw Model)
    (modelPredictive : FiniteKernel Model Observation) :
    ∑ observation, modelAverage modelPrior modelPredictive observation = 1 :=
  (modelAverage modelPrior modelPredictive).sum_one

/-! ## Exact asymmetric Boolean HMM witness -/

/-- Boolean initial state with mass `3/4` on `true`. -/
noncomputable def boolInitialLaw : FiniteLaw Bool where
  mass state := if state then 3 / 4 else 1 / 4
  nonneg state := by cases state <;> norm_num
  sum_one := by rw [Fintype.sum_bool]; norm_num

/-- Sticky Boolean transition: stay with probability `3/4`. -/
noncomputable def boolStickyTransition : FiniteKernel Bool Bool where
  mass state nextState := if nextState = state then 3 / 4 else 1 / 4
  nonneg state nextState := by split <;> norm_num
  sum_one state := by cases state <;> rw [Fintype.sum_bool] <;> norm_num

/-- Accurate Boolean emission: report the state with probability `4/5`. -/
noncomputable def boolAccurateEmission : FiniteKernel Bool Bool where
  mass state observation := if observation = state then 4 / 5 else 1 / 5
  nonneg state observation := by split <;> norm_num
  sum_one state := by cases state <;> rw [Fintype.sum_bool] <;> norm_num

/-- Nontrivial asymmetric Boolean hidden Markov model. -/
noncomputable def boolHMM : FiniteHMM Bool Bool where
  initial := boolInitialLaw
  transition := boolStickyTransition
  emission := boolAccurateEmission

/-- The asymmetric Boolean model mixture predicts `true` with mass `13/20`. -/
theorem boolModelAverage_true_mass :
    modelAverage boolInitialLaw boolAccurateEmission true = 13 / 20 := by
  norm_num [modelAverage, FiniteKernel.predictive_mass, boolInitialLaw,
    boolAccurateEmission, Fintype.sum_bool]

/-- The asymmetric Boolean model mixture predicts `false` with mass `7/20`. -/
theorem boolModelAverage_false_mass :
    modelAverage boolInitialLaw boolAccurateEmission false = 7 / 20 := by
  norm_num [modelAverage, FiniteKernel.predictive_mass, boolInitialLaw,
    boolAccurateEmission, Fintype.sum_bool]

/-- After one sticky transition, predicted mass of `true` is `5/8`. -/
theorem boolPrediction_true_mass :
    forwardPrediction boolInitialLaw boolStickyTransition true = 5 / 8 := by
  norm_num [forwardPrediction, FiniteKernel.predictive_mass, boolInitialLaw,
    boolStickyTransition, Fintype.sum_bool]

/-- After one sticky transition, predicted mass of `false` is `3/8`. -/
theorem boolPrediction_false_mass :
    forwardPrediction boolInitialLaw boolStickyTransition false = 3 / 8 := by
  norm_num [forwardPrediction, FiniteKernel.predictive_mass, boolInitialLaw,
    boolStickyTransition, Fintype.sum_bool]

/-- Evidence of a `true` report is exactly `23/40`. -/
theorem boolForwardEvidence_true :
    forwardEvidence boolInitialLaw boolStickyTransition boolAccurateEmission true =
      23 / 40 := by
  norm_num [forwardEvidence, forwardPrediction, FiniteKernel.predictive_mass,
    boolInitialLaw, boolStickyTransition, boolAccurateEmission,
    Fintype.sum_bool]

/-- The Boolean witness's selected observation has positive evidence. -/
theorem boolForwardEvidence_true_pos :
    0 < forwardEvidence boolInitialLaw boolStickyTransition
      boolAccurateEmission true := by
  rw [boolForwardEvidence_true]
  norm_num

/-- Normalized forward filter after observing `true`. -/
noncomputable def boolForwardFilter : FiniteLaw Bool :=
  forwardFilter boolInitialLaw boolStickyTransition boolAccurateEmission true
    boolForwardEvidence_true_pos

/-- The filtered mass of `true` is exactly `20/23`. -/
theorem boolForwardFilter_true_mass :
    boolForwardFilter true = 20 / 23 := by
  have hReconstruction := forwardFilter_reconstruction boolInitialLaw
    boolStickyTransition boolAccurateEmission true
    boolForwardEvidence_true_pos true
  rw [boolForwardEvidence_true, boolPrediction_true_mass] at hReconstruction
  norm_num [boolForwardFilter, boolAccurateEmission] at hReconstruction ⊢
  linarith

/-- The filtered mass of `false` is exactly `3/23`. -/
theorem boolForwardFilter_false_mass :
    boolForwardFilter false = 3 / 23 := by
  have hReconstruction := forwardFilter_reconstruction boolInitialLaw
    boolStickyTransition boolAccurateEmission true
    boolForwardEvidence_true_pos false
  rw [boolForwardEvidence_true, boolPrediction_false_mass] at hReconstruction
  norm_num [boolForwardFilter, boolAccurateEmission] at hReconstruction ⊢
  linarith

/-- Exact Boolean forward-filter normalization. -/
theorem boolForwardFilter_sum_one :
    boolForwardFilter false + boolForwardFilter true = 1 := by
  rw [boolForwardFilter_false_mass, boolForwardFilter_true_mass]
  norm_num

/-- One-step Boolean backward information message for a `true` report. -/
noncomputable def boolBackwardMessage (state : Bool) : ℝ :=
  backwardMessageStep boolStickyTransition boolAccurateEmission true
    (fun _ => 1) state

/-- Backward message at `true` is exactly `13/20`. -/
theorem boolBackwardMessage_true_mass :
    boolBackwardMessage true = 13 / 20 := by
  norm_num [boolBackwardMessage, backwardMessageStep, boolStickyTransition,
    boolAccurateEmission, Fintype.sum_bool]

/-- Backward message at `false` is exactly `7/20`. -/
theorem boolBackwardMessage_false_mass :
    boolBackwardMessage false = 7 / 20 := by
  norm_num [boolBackwardMessage, backwardMessageStep, boolStickyTransition,
    boolAccurateEmission, Fintype.sum_bool]

/-- The Boolean backward message is nonnegative at every state. -/
theorem boolBackwardMessage_nonneg (state : Bool) :
    0 ≤ boolBackwardMessage state := by
  cases state <;>
    norm_num [boolBackwardMessage_false_mass, boolBackwardMessage_true_mass]

/-- The backward calculation agrees with forward evidence at `23/40`. -/
theorem boolBackwardEvidence_eq :
    backwardEvidence boolInitialLaw boolStickyTransition
        boolAccurateEmission true = 23 / 40 := by
  rw [← forward_backward_evidence_agree, boolForwardEvidence_true]

/-- The Boolean smoothing normalizer is the same `23/40` evidence. -/
theorem boolSmoothingNormalizer_eq :
    smoothingNormalizer boolInitialLaw boolBackwardMessage = 23 / 40 := by
  rw [smoothingNormalizer, Fintype.sum_bool,
    boolBackwardMessage_false_mass, boolBackwardMessage_true_mass]
  norm_num [boolInitialLaw]

/-- The Boolean smoothing normalizer is strictly positive. -/
theorem boolSmoothingNormalizer_pos :
    0 < smoothingNormalizer boolInitialLaw boolBackwardMessage := by
  rw [boolSmoothingNormalizer_eq]
  norm_num

/-- Smoothed initial-state law given the next `true` observation. -/
noncomputable def boolSmoothing : FiniteLaw Bool :=
  forwardBackwardSmoothing boolInitialLaw boolBackwardMessage
    boolBackwardMessage_nonneg boolSmoothingNormalizer_pos

/-- Smoothed mass of the initial `true` state is exactly `39/46`. -/
theorem boolSmoothing_true_mass :
    boolSmoothing true = 39 / 46 := by
  have hFactorization := forwardBackwardSmoothing_factorization
    boolInitialLaw boolBackwardMessage boolBackwardMessage_nonneg
    boolSmoothingNormalizer_pos true
  rw [boolSmoothingNormalizer_eq, boolBackwardMessage_true_mass]
    at hFactorization
  norm_num [boolSmoothing, boolInitialLaw] at hFactorization ⊢
  linarith

/-- Smoothed mass of the initial `false` state is exactly `7/46`. -/
theorem boolSmoothing_false_mass :
    boolSmoothing false = 7 / 46 := by
  have hFactorization := forwardBackwardSmoothing_factorization
    boolInitialLaw boolBackwardMessage boolBackwardMessage_nonneg
    boolSmoothingNormalizer_pos false
  rw [boolSmoothingNormalizer_eq, boolBackwardMessage_false_mass]
    at hFactorization
  norm_num [boolSmoothing, boolInitialLaw] at hFactorization ⊢
  linarith

/-- Exact Boolean forward--backward smoothing normalization. -/
theorem boolSmoothing_sum_one :
    boolSmoothing false + boolSmoothing true = 1 := by
  rw [boolSmoothing_false_mass, boolSmoothing_true_mass]
  norm_num

/-! ## Sum-product message passing on finite rooted trees

A `PTree S` is a finite rooted tree of variables over the finite state space
`S`.  Each node carries a nonnegative node potential and, for each of its
children, an edge potential indexed by (parent state, child state).  The
joint weight of a configuration is the product of all node and edge
potentials; the exact marginal is obtained by brute-force summation over every
configuration.  Sum-product messages are defined by structural recursion on the
tree, and `rootBelief_eq_exactMarginal` states that the normalized product of
incoming messages at the root is that exact marginal.  A three-cycle witness
shows that the same one-pass message product is not the marginal on a loopy
graph.  The theorems certify exact finite sum-product identities for these
potentials only; they are not a statement about convergence of loopy belief
propagation. -/

universe uS

/-- A finite rooted tree of variables over the state space `S`: a node
potential, a finite number of children, and an edge potential
(parent state, child state) for each child. -/
inductive PTree (S : Type uS) where
  | node (potential : S → ℝ) (arity : ℕ) (edge : Fin arity → S → S → ℝ)
      (child : Fin arity → PTree S) : PTree S

namespace PTree

variable {S : Type uS}

/-- A leaf: a node with no children. -/
def leaf (potential : S → ℝ) : PTree S :=
  node potential 0 (fun i => i.elim0) (fun i => i.elim0)

/-- All potentials of the tree are nonnegative. -/
def Nonneg : PTree S → Prop
  | node φ n ψ c =>
    (∀ s, 0 ≤ φ s) ∧ (∀ i s y, 0 ≤ ψ i s y) ∧ ∀ i : Fin n, Nonneg (c i)

/-- Joint configurations: one state per node of the tree. -/
def Conf : PTree S → Type uS
  | node _ n _ c => S × ∀ i : Fin n, Conf (c i)

/-- The state a configuration assigns to the root. -/
def Conf.root : (t : PTree S) → Conf t → S
  | node _ _ _ _, x => x.1

/-- Finiteness of the configuration space. -/
@[instance_reducible]
def fintypeConf [Fintype S] : (t : PTree S) → Fintype (Conf t)
  | node _ n _ c =>
    haveI : ∀ i : Fin n, Fintype (Conf (c i)) := fun i => fintypeConf (c i)
    inferInstanceAs (Fintype (S × ∀ i : Fin n, Conf (c i)))

attribute [instance] fintypeConf

/-- Unnormalised joint weight: the product of every node and edge potential. -/
noncomputable def weight : (t : PTree S) → Conf t → ℝ
  | node φ n ψ c, x =>
    φ x.1 * ∏ i : Fin n,
      ψ i x.1 (Conf.root (c i) (x.2 i)) * weight (c i) (x.2 i)

section Messages

variable [Fintype S]

/-- Brute-force unnormalised marginal: the total weight of all
configurations whose root is in state `s`. -/
noncomputable def bruteMass [DecidableEq S] (t : PTree S) (s : S) : ℝ :=
  ∑ x : Conf t, if Conf.root t x = s then weight t x else 0

/-- Total weight of all configurations. -/
noncomputable def totalWeight (t : PTree S) : ℝ := ∑ x : Conf t, weight t x

/-- Exact marginal at the root, computed by brute-force summation. -/
noncomputable def exactMarginal [DecidableEq S] (t : PTree S) (s : S) : ℝ :=
  bruteMass t s / totalWeight t

/-- Unnormalised sum-product belief at a node: its potential times the
product of the messages from its children. -/
noncomputable def msg : PTree S → S → ℝ
  | node φ n ψ c, s => φ s * ∏ i : Fin n, ∑ y, ψ i s y * msg (c i) y

/-- The message sent by child `i` of a node to that node, as a function of the
parent state. -/
noncomputable def childMessage (ψ : S → S → ℝ) (child : PTree S) (s : S) : ℝ :=
  ∑ y, ψ s y * msg child y

/-- Normalizer of the root belief. -/
noncomputable def beliefNormalizer (t : PTree S) : ℝ := ∑ y, msg t y

/-- Normalized product of incoming messages at the root. -/
noncomputable def rootBelief (t : PTree S) (s : S) : ℝ :=
  msg t s / beliefNormalizer t

/-- The root belief of a node is its potential times the product of the
incoming child messages, normalized. -/
theorem rootBelief_node (φ : S → ℝ) (n : ℕ) (ψ : Fin n → S → S → ℝ)
    (c : Fin n → PTree S) (s : S) :
    rootBelief (node φ n ψ c) s =
      (φ s * ∏ i : Fin n, childMessage (ψ i) (c i) s) /
        ∑ y, φ y * ∏ i : Fin n, childMessage (ψ i) (c i) y :=
  rfl

/-- Summing a root-dependent weight over configurations groups them by root
state. -/
theorem sum_root_weight [DecidableEq S] (t : PTree S) (F : S → ℝ) :
    ∑ x : Conf t, F (Conf.root t x) * weight t x =
      ∑ y, F y * bruteMass t y := by
  simp only [bruteMass, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_ite]

/-- Total weight is the sum of the brute-force root masses. -/
theorem totalWeight_eq_sum_bruteMass [DecidableEq S] (t : PTree S) :
    totalWeight t = ∑ y, bruteMass t y := by
  simpa [totalWeight] using sum_root_weight t (fun _ => 1)

/-- Sum-product messages compute the brute-force unnormalised marginal. -/
theorem msg_eq_bruteMass [DecidableEq S] (t : PTree S) (s : S) :
    msg t s = bruteMass t s := by
  induction t generalizing s with
  | node φ n ψ c ih =>
    have hsum : ∑ x : Conf (node φ n ψ c),
        (if Conf.root (node φ n ψ c) x = s then
          weight (node φ n ψ c) x else 0) =
        ∑ f : (∀ i : Fin n, Conf (c i)),
          φ s * ∏ i : Fin n,
            ψ i s (Conf.root (c i) (f i)) * weight (c i) (f i) := by
      change ∑ x : S × (∀ i : Fin n, Conf (c i)),
        (if x.1 = s then φ x.1 * ∏ i : Fin n,
          ψ i x.1 (Conf.root (c i) (x.2 i)) * weight (c i) (x.2 i) else 0) = _
      rw [Fintype.sum_prod_type]
      simp
    rw [bruteMass, hsum, ← Finset.mul_sum]
    have hprod := Finset.prod_univ_sum (fun i : Fin n => (Finset.univ : Finset (Conf (c i))))
      (fun i x => ψ i s (Conf.root (c i) x) * weight (c i) x)
    rw [Fintype.piFinset_univ] at hprod
    rw [← hprod, msg]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sum_root_weight (c i) (fun y => ψ i s y)]
    exact Finset.sum_congr rfl fun y _ => by rw [ih i y]

/-- The normalizer of the root belief is the total configuration weight. -/
theorem beliefNormalizer_eq_totalWeight [DecidableEq S] (t : PTree S) :
    beliefNormalizer t = totalWeight t := by
  rw [totalWeight_eq_sum_bruteMass, beliefNormalizer]
  exact Finset.sum_congr rfl fun y _ => msg_eq_bruteMass t y

/-- Sum-product exactness on finite trees: the normalized product of incoming
messages at the root equals the exact marginal of the joint
`∝ ∏ node potentials · ∏ edge potentials` computed by brute-force summation
over all configurations. -/
theorem rootBelief_eq_exactMarginal [DecidableEq S] (t : PTree S) (s : S) :
    rootBelief t s = exactMarginal t s := by
  rw [rootBelief, exactMarginal, msg_eq_bruteMass, beliefNormalizer_eq_totalWeight]

/-- Messages are nonnegative when all potentials are. -/
theorem msg_nonneg : (t : PTree S) → t.Nonneg → ∀ s, 0 ≤ msg t s
  | node φ n ψ c, ⟨hφ, hψ, hc⟩, s => by
    rw [msg]
    exact mul_nonneg (hφ s) (Finset.prod_nonneg fun i _ =>
      Finset.sum_nonneg fun y _ => mul_nonneg (hψ i s y) (msg_nonneg (c i) (hc i) y))

/-- With nonnegative potentials and positive total weight, the root belief is
a probability law. -/
theorem rootBelief_sum_one [DecidableEq S] (t : PTree S) (hpos : 0 < totalWeight t) :
    ∑ s, rootBelief t s = 1 := by
  have h : beliefNormalizer t ≠ 0 := by
    rw [beliefNormalizer_eq_totalWeight]; exact hpos.ne'
  simp only [rootBelief]
  rw [← Finset.sum_div]
  exact div_self h

/-- Root beliefs are nonnegative for nonnegative potentials. -/
theorem rootBelief_nonneg (t : PTree S) (ht : t.Nonneg) (s : S) :
    0 ≤ rootBelief t s := by
  refine div_nonneg (msg_nonneg t ht s) ?_
  exact Finset.sum_nonneg fun y _ => msg_nonneg t ht y

end Messages

end PTree

/-! ### A three-node star witness and a three-cycle countermodel -/

open PTree

/-- Leaf potential on `Bool`: weight `3` on `true`, `1` on `false`. -/
def spLeafPotential (b : Bool) : ℝ := if b then 3 else 1

/-- Ferromagnetic edge potential: `2` for agreement, `1` for disagreement. -/
def spEdge (x y : Bool) : ℝ := if x = y then 2 else 1

/-- A three-node star: a root with unit potential and two leaves. -/
def spStar : PTree Bool :=
  PTree.node (fun _ => 1) 2 (fun _ => spEdge) (fun _ => PTree.leaf spLeafPotential)

/-- Explicit joint weight of the star on `(root, leaf₁, leaf₂)`. -/
def spStarJoint (x₀ x₁ x₂ : Bool) : ℝ :=
  spEdge x₀ x₁ * spEdge x₀ x₂ * spLeafPotential x₁ * spLeafPotential x₂

/-- Explicit joint weight of the three-cycle on `(x₀, x₁, x₂)`: the star
weight together with the closing edge between the two leaves. -/
def spCycleJoint (x₀ x₁ x₂ : Bool) : ℝ :=
  spStarJoint x₀ x₁ x₂ * spEdge x₁ x₂

/-- The star's sum-product message at root state `true`. -/
theorem spStar_msg_true : PTree.msg spStar true = 49 := by
  norm_num [spStar, PTree.leaf, PTree.msg, Fin.prod_univ_two, Fintype.sum_bool,
    spEdge, spLeafPotential]

/-- The star's sum-product message at root state `false`. -/
theorem spStar_msg_false : PTree.msg spStar false = 25 := by
  norm_num [spStar, PTree.leaf, PTree.msg, Fin.prod_univ_two, Fintype.sum_bool,
    spEdge, spLeafPotential]

/-- The star root belief at `true` is `49/74`. -/
theorem spStar_rootBelief_true : PTree.rootBelief spStar true = 49 / 74 := by
  rw [PTree.rootBelief, PTree.beliefNormalizer, Fintype.sum_bool,
    spStar_msg_true, spStar_msg_false]
  norm_num

/-- Brute-force enumeration of all eight configurations of the star gives the
root marginal `49/74` at `true`, independently of the message recursion. -/
theorem spStar_bruteForce_true :
    (∑ x₁ : Bool, ∑ x₂ : Bool, spStarJoint true x₁ x₂) /
        (∑ x₀ : Bool, ∑ x₁ : Bool, ∑ x₂ : Bool, spStarJoint x₀ x₁ x₂) =
      49 / 74 := by
  norm_num [Fintype.sum_bool, spStarJoint, spEdge, spLeafPotential]

/-- The tree-recursion exact marginal of the star agrees with the explicit
eight-configuration enumeration. -/
theorem spStar_exactMarginal_true : PTree.exactMarginal spStar true = 49 / 74 := by
  rw [← PTree.rootBelief_eq_exactMarginal, spStar_rootBelief_true]

/-- True marginal of node `0` on the three-cycle, by brute force over all
eight configurations: `43/62`. -/
theorem spCycle_marginal_true :
    (∑ x₁ : Bool, ∑ x₂ : Bool, spCycleJoint true x₁ x₂) /
        (∑ x₀ : Bool, ∑ x₁ : Bool, ∑ x₂ : Bool, spCycleJoint x₀ x₁ x₂) =
      43 / 62 := by
  norm_num [Fintype.sum_bool, spCycleJoint, spStarJoint, spEdge, spLeafPotential]

/-- Countermodel: on the loopy three-cycle the naive message product (the
star belief that ignores the closing edge) is not the true marginal. -/
theorem spCycle_naive_message_product_ne_marginal :
    PTree.rootBelief spStar true ≠
      (∑ x₁ : Bool, ∑ x₂ : Bool, spCycleJoint true x₁ x₂) /
        (∑ x₀ : Bool, ∑ x₁ : Bool, ∑ x₂ : Bool, spCycleJoint x₀ x₁ x₂) := by
  rw [spStar_rootBelief_true, spCycle_marginal_true]
  norm_num

/-! ### The fep-007 local update as a one-edge sum-product instance -/

/-- Normalized local sum-product update on an arbitrary finite carrier:
the edge potential times the incoming message, normalized over the selected
neighbour support and extended by zero outside it.  On `Fin 8` this is the
fep-007 normalized message. -/
noncomputable def localUpdate {S : Type uS} [DecidableEq S]
    (ψ : S → S → ℝ) (incoming : S → ℝ) (neighbors : Finset S) (i j : S) : ℝ :=
  if j ∈ neighbors then
    ψ i j * incoming j / ∑ k ∈ neighbors, ψ i k * incoming k
  else 0

/-- The one-edge tree: root `j` carries the incoming message restricted to the
neighbour support, and its single child carries the point mass at `i`. -/
noncomputable def oneEdgeTree {S : Type uS} [DecidableEq S]
    (ψ : S → S → ℝ) (incoming : S → ℝ) (neighbors : Finset S) (i : S) : PTree S :=
  PTree.node (fun s => if s ∈ neighbors then incoming s else 0) 1
    (fun _ s y => ψ y s) (fun _ => PTree.leaf (fun y => if y = i then 1 else 0))

/-- The fep-007 local update is the root belief of a one-edge tree, on any
finite carrier. -/
theorem localUpdate_eq_oneEdge_rootBelief {S : Type uS} [Fintype S] [DecidableEq S]
    (ψ : S → S → ℝ) (incoming : S → ℝ) (neighbors : Finset S) (i j : S) :
    localUpdate ψ incoming neighbors i j =
      PTree.rootBelief (oneEdgeTree ψ incoming neighbors i) j := by
  have hmsg : ∀ s, PTree.msg (oneEdgeTree ψ incoming neighbors i) s =
      if s ∈ neighbors then ψ i s * incoming s else 0 := by
    intro s
    by_cases hs : s ∈ neighbors <;>
      simp [oneEdgeTree, PTree.leaf, PTree.msg, hs, mul_comm]
  have hnorm : PTree.beliefNormalizer (oneEdgeTree ψ incoming neighbors i) =
      ∑ k ∈ neighbors, ψ i k * incoming k := by
    rw [PTree.beliefNormalizer]
    simp_rw [hmsg]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [localUpdate, PTree.rootBelief, hmsg, hnorm]
  by_cases hj : j ∈ neighbors <;> simp [hj]

/-- The fep-007 local update equals the brute-force exact marginal of the
one-edge model, on any finite carrier. -/
theorem localUpdate_eq_oneEdge_exactMarginal {S : Type uS} [Fintype S] [DecidableEq S]
    (ψ : S → S → ℝ) (incoming : S → ℝ) (neighbors : Finset S) (i j : S) :
    localUpdate ψ incoming neighbors i j =
      PTree.exactMarginal (oneEdgeTree ψ incoming neighbors i) j := by
  rw [localUpdate_eq_oneEdge_rootBelief, PTree.rootBelief_eq_exactMarginal]


/-! ### Inhomogeneous finite paths and division-free smoothing -/

namespace WeightedPath

variable {S : Type*} [Fintype S] {n : ℕ}

/-- Passive mass on the entire trajectory, including the initial state. -/
noncomputable def mass (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S)
    (ω : Fin (n + 1) → S) : ℝ :=
  μ (ω 0) * ∏ t, K t (ω t.castSucc) (ω t.succ)

/-- Integrating a function of the first state recovers the initial law. -/
theorem initial_sum (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S) (f : S → ℝ) :
    ∑ ω, mass μ K ω * f (ω 0) = ∑ x, μ x * f x := by
  induction n generalizing μ f with
  | zero =>
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ (fun x => μ x * f x)
      (fun ω => by simp [mass])]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 2) => S).sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    let T := fun i : Fin n => K i.succ
    have split (ω : Fin (n + 1) → S) :
        mass μ K ((Fin.consEquiv fun _ : Fin (n + 2) => S) (x, ω)) *
          f (((Fin.consEquiv fun _ : Fin (n + 2) => S) (x, ω)) 0) =
          μ x * f x * (mass ((K 0).row x) T ω * 1) := by
      change mass μ K (Fin.cons (α := fun _ => S) x ω) * f x = _
      unfold mass
      rw [Fin.prod_univ_succ]
      simp only [← Fin.succ_castSucc, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero,
        FiniteKernel.row, T]
      ring
    simp_rw [split]
    rw [← Finset.mul_sum, ih ((K 0).row x) T (fun _ => 1)]
    simp [FiniteLaw.sum_one]

/-- The normalized inhomogeneous law includes the horizon-zero experiment. -/
noncomputable def law (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S) :
    FiniteLaw (Fin (n + 1) → S) where
  mass := mass μ K
  nonneg ω := mul_nonneg (μ.nonneg _) (prod_nonneg fun t _ => (K t).nonneg _ _)
  sum_one := by simpa [μ.sum_one] using initial_sum μ K (fun _ => 1)

theorem initial_map [DecidableEq S] (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S) :
    FiniteLaw.map (fun ω => ω 0) (law μ K) = μ := by
  apply FiniteLaw.ext_mass
  funext x
  rw [FiniteLaw.map_mass]
  simpa [mul_ite, law] using initial_sum μ K (fun y => if y = x then 1 else 0)

/-- Each message includes its own site potential. -/
noncomputable def message (K : Fin n → FiniteKernel S S) (g : Fin (n + 1) → S → ℝ) :
    Fin (n + 1) → S → ℝ :=
  Fin.reverseInduction (motive := fun _ => S → ℝ) (g (Fin.last n))
    (fun t h x => g t.castSucc x * smoothingNormalizer ((K t).row x) h)

theorem message_last (K : Fin n → FiniteKernel S S) (g : Fin (n + 1) → S → ℝ) :
    message K g (Fin.last n) = g (Fin.last n) := Fin.reverseInduction_last

theorem message_step (K : Fin n → FiniteKernel S S) (g : Fin (n + 1) → S → ℝ)
    (t : Fin n) (x : S) :
    message K g t.castSucc x =
      g t.castSucc x * smoothingNormalizer ((K t).row x) (message K g t.succ) := by
  unfold message
  rw [Fin.reverseInduction_castSucc]

theorem message_nonneg (K : Fin n → FiniteKernel S S) {g : Fin (n + 1) → S → ℝ}
    (hg : ∀ i x, 0 ≤ g i x) (i : Fin (n + 1)) (x : S) : 0 ≤ message K g i x := by
  induction i using Fin.reverseInduction generalizing x with
  | last => rw [message_last]; exact hg _ _
  | cast t ih =>
    rw [message_step]
    exact mul_nonneg (hg _ _) (terminalBackwardWeight_nonneg _ _ ih _)

/-- A local change of measure telescopes without division, including null rows. -/
private theorem telescope {a b : Fin n → ℝ} {h g : Fin (n + 1) → ℝ}
    (last : h (Fin.last n) = g (Fin.last n))
    (step : ∀ t : Fin n, h t.castSucc * a t = g t.castSucc * b t * h t.succ) :
    h 0 * ∏ t, a t = (∏ t, b t) * ∏ t, g t := by
  induction n with
  | zero => simpa using last
  | succ n ih =>
    have tail := ih (a := fun i => a i.succ) (b := fun i => b i.succ)
      (h := fun i => h i.succ) (g := fun i => g i.succ) last (fun i => step i.succ)
    rw [Fin.prod_univ_succ a, Fin.prod_univ_succ b, Fin.prod_univ_succ g, ← mul_assoc]
    rw [show h 0 * a 0 = g 0 * b 0 * h (0 : Fin (n + 1)).succ from step 0,
      mul_assoc, tail]
    ring

/-- Arbitrary stochastic rows are used only when the local denominator vanishes. -/
noncomputable def tilt (K : Fin n → FiniteKernel S S) {g : Fin (n + 1) → S → ℝ}
    (hg : ∀ i x, 0 ≤ g i x) (fallback : Fin n → FiniteLaw S) (t : Fin n) :
    FiniteKernel S S :=
  terminalTiltKernel (K t) (message K g t.succ) (message_nonneg K hg _) (fallback t)

theorem factor (K : Fin n → FiniteKernel S S) {g : Fin (n + 1) → S → ℝ}
    (hg : ∀ i x, 0 ≤ g i x) (fallback : Fin n → FiniteLaw S) (ω : Fin (n + 1) → S) :
    message K g 0 (ω 0) * ∏ t, tilt K hg fallback t (ω t.castSucc) (ω t.succ) =
      (∏ t, K t (ω t.castSucc) (ω t.succ)) * ∏ i, g i (ω i) := by
  apply telescope (h := fun i => message K g i (ω i)) (g := fun i => g i (ω i))
  · rw [message_last]
  intro t
  rw [message_step, mul_assoc, mul_comm (smoothingNormalizer ..)]
  unfold tilt
  rw [terminalTiltKernel_factorization, mul_assoc]

/-- Total evidence, including the case of a completely null observation. -/
theorem partition (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S)
    {g : Fin (n + 1) → S → ℝ} (hg : ∀ i x, 0 ≤ g i x) :
    smoothingNormalizer μ (message K g 0) =
      ∑ ω, law μ K ω * ∏ i, g i (ω i) := by
  let F : Fin n → FiniteLaw S := fun _ => μ
  rw [smoothingNormalizer, ← initial_sum μ (tilt K hg F)]
  apply sum_congr rfl
  intro ω _
  change _ = mass μ K ω * _
  unfold mass
  rw [mul_assoc, mul_comm _ (message ..), factor, mul_assoc]

/-- Tilt both the initial distribution and the transition kernels. -/
noncomputable def smooth (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S)
    {g : Fin (n + 1) → S → ℝ} (hg : ∀ i x, 0 ≤ g i x)
    (hz : 0 < smoothingNormalizer μ (message K g 0)) (F : Fin n → FiniteLaw S) :=
  law (forwardBackwardSmoothing μ _ (message_nonneg K hg 0) hz) (tilt K hg F)

theorem smooth_mass (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S)
    {g : Fin (n + 1) → S → ℝ} (hg : ∀ i x, 0 ≤ g i x)
    (hz : 0 < smoothingNormalizer μ (message K g 0)) (F : Fin n → FiniteLaw S)
    (ω : Fin (n + 1) → S) :
    smooth μ K hg hz F ω =
      (law μ K ω * ∏ i, g i (ω i)) / smoothingNormalizer μ (message K g 0) := by
  unfold smooth law mass forwardBackwardSmoothing
  dsimp only
  rw [div_mul_eq_mul_div, mul_assoc, factor, mul_assoc]

theorem fallback_invariant (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S)
    {g : Fin (n + 1) → S → ℝ} (hg : ∀ i x, 0 ≤ g i x)
    (hz : 0 < smoothingNormalizer μ (message K g 0)) (F G : Fin n → FiniteLaw S) :
    smooth μ K hg hz F = smooth μ K hg hz G := by
  apply FiniteLaw.ext_mass
  funext ω
  rw [smooth_mass, smooth_mass]

/-- A different fallback may be chosen for every pair of time and source state. -/
noncomputable def rowTilt (K : Fin n → FiniteKernel S S) {g : Fin (n + 1) → S → ℝ}
    (hg : ∀ i x, 0 ≤ g i x) (F : Fin n → S → FiniteLaw S) (t : Fin n) :
    FiniteKernel S S where
  mass x := (tilt K hg (fun s => F s x) t).mass x
  nonneg x := (tilt K hg (fun s => F s x) t).nonneg x
  sum_one x := (tilt K hg (fun s => F s x) t).sum_one x

/-- Each path uses one row per transition time. Specializing the time-only
formula on that path gives the same law for every row assignment. -/
theorem row_fallback_invariant (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S)
    {g : Fin (n + 1) → S → ℝ} (hg : ∀ i x, 0 ≤ g i x)
    (hz : 0 < smoothingNormalizer μ (message K g 0)) (F : Fin n → S → FiniteLaw S)
    (G : Fin n → FiniteLaw S) :
    law (forwardBackwardSmoothing μ _ (message_nonneg K hg 0) hz) (rowTilt K hg F) =
      smooth μ K hg hz G := by
  apply FiniteLaw.ext_mass
  funext ω
  let H := fun t : Fin n => F t (ω t.castSucc)
  rw [← fallback_invariant μ K hg hz H G]
  rfl

theorem zero_terminal (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S)
    {g : Fin (n + 1) → S → ℝ} (hg : ∀ i x, 0 ≤ g i x)
    (hzero : ∀ x, g (Fin.last n) x = 0) : smoothingNormalizer μ (message K g 0) = 0 := by
  rw [partition μ K hg]
  apply sum_eq_zero
  intro ω _
  rw [prod_eq_zero (mem_univ (Fin.last n)) (hzero _), mul_zero]

theorem horizon_zero (μ : FiniteLaw S) (K : Fin 0 → FiniteKernel S S)
    (g : Fin 1 → S → ℝ) :
    smoothingNormalizer μ (message K g 0) = ∑ x, μ x * g 0 x := by
  rw [show message K g 0 = g 0 from message_last K g]
  rfl

/-- Terminal-only weighting gives the older same-state two-step smoother. -/
theorem two_steps (μ : FiniteLaw S) (A B : FiniteKernel S S)
    (w : S → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hz : 0 < smoothingNormalizer μ (terminalBackwardWeight A (terminalBackwardWeight B w)))
    (g : Fin 3 → S → ℝ) (hg : ∀ i x, 0 ≤ g i x)
    (h₀ : g 0 = fun _ => 1) (h₁ : g 1 = fun _ => 1) (h₂ : g 2 = w)
    (F : Fin 2 → FiniteLaw S) (ω : Fin 3 → S) :
    ∃ hp : 0 < smoothingNormalizer μ (message ![A,B] g 0),
      smooth μ ![A,B] hg hp F ω =
        terminalTiltTwoStepPath μ A B w hw hz (F 0) (F 1) (ω 0, ω 1, ω 2) := by
  have m₂ : message ![A,B] g 2 = w := (message_last ![A,B] g).trans h₂
  have m₁ : message ![A,B] g 1 = terminalBackwardWeight B w := by
    funext x
    exact (message_step ![A,B] g 1 x).trans (by
      change g 1 x * smoothingNormalizer (B.row x) (message ![A,B] g 2) = _
      rw [h₁, m₂, one_mul]; rfl)
  have m₀ : message ![A,B] g 0 = terminalBackwardWeight A (terminalBackwardWeight B w) := by
    funext x
    exact (message_step ![A,B] g 0 x).trans (by
      change g 0 x * smoothingNormalizer (A.row x) (message ![A,B] g 1) = _
      rw [h₀, m₁, one_mul]; rfl)
  refine ⟨by rwa [m₀], ?_⟩
  rw [smooth_mass, terminalTiltTwoStepPath_mass, m₀]
  simp [law, mass, Fin.prod_univ_two, Fin.prod_univ_three, h₀, h₁, h₂, mul_assoc]

/-- Draw a fair bit once and then copy twice. -/
noncomputable def drawCopy : Fin 3 → FiniteKernel Bool Bool :=
  ![⟨fun _ => FiniteLaw.uniform.mass, fun _ => FiniteLaw.uniform.nonneg,
    fun _ => FiniteLaw.uniform.sum_one⟩, FiniteKernel.identity, FiniteKernel.identity]

def finalTrue : Fin 4 → Bool → ℝ := ![fun _ => 1, fun _ => 1, fun _ => 1, boolTerminalEvent]

theorem finalTrue_nonneg (t : Fin 4) (x : Bool) : 0 ≤ finalTrue t x := by
  fin_cases t <;> cases x <;> norm_num [finalTrue, boolTerminalEvent]

theorem drawCopy_evidence :
    smoothingNormalizer (FiniteLaw.pointMass false) (message drawCopy finalTrue 0) = 1 / 2 ∧
    message drawCopy finalTrue 1 false = 0 := by
  have h₃ : message drawCopy finalTrue 3 = boolTerminalEvent := message_last _ _
  have h₂ : message drawCopy finalTrue 2 = boolTerminalEvent := by
    funext x
    refine (message_step drawCopy finalTrue 2 x).trans ?_
    change 1 * smoothingNormalizer (FiniteKernel.identity.row x)
      (message drawCopy finalTrue 3) = _
    rw [h₃]
    simp [smoothingNormalizer, FiniteKernel.row, FiniteKernel.identity, FiniteKernel.deterministic]
  have h₁ : message drawCopy finalTrue 1 = boolTerminalEvent := by
    funext x
    refine (message_step drawCopy finalTrue 1 x).trans ?_
    change 1 * smoothingNormalizer (FiniteKernel.identity.row x)
      (message drawCopy finalTrue 2) = _
    rw [h₂]
    simp [smoothingNormalizer, FiniteKernel.row, FiniteKernel.identity, FiniteKernel.deterministic]
  have h₀ : message drawCopy finalTrue 0 false = 1 / 2 := by
    refine (message_step drawCopy finalTrue 0 false).trans ?_
    change 1 * smoothingNormalizer FiniteLaw.uniform (message drawCopy finalTrue 1) = _
    rw [h₁]
    norm_num [smoothingNormalizer, FiniteLaw.uniform, Fintype.sum_bool, boolTerminalEvent]
  refine ⟨?_, by rw [h₁]; rfl⟩
  simpa [smoothingNormalizer, FiniteLaw.pointMass] using h₀

theorem drawCopy_null :
    let μ := FiniteLaw.pointMass false
    let h : 0 < smoothingNormalizer μ (message drawCopy finalTrue 0) :=
      drawCopy_evidence.1.symm ▸ (by norm_num : (0 : ℝ) < 1 / 2)
    let Q := fun b => smooth μ drawCopy finalTrue_nonneg h (fun _ => FiniteLaw.pointMass b)
    law μ drawCopy (fun _ => false) = 1 / 2 ∧
    Q false (fun _ => false) = 0 ∧ Q false = Q true := by
  dsimp only
  refine ⟨?_, ?_, fallback_invariant ..⟩
  · norm_num [law, mass, drawCopy, Fin.prod_univ_three, FiniteLaw.pointMass,
      FiniteLaw.uniform, FiniteKernel.identity, FiniteKernel.deterministic]
  · rw [smooth_mass, prod_eq_zero (mem_univ 3) (by rfl), mul_zero, zero_div]

end WeightedPath

/-! ### Path-space control with a fixed initial distribution -/

namespace WeightedPath

open FEP.VariationalDuality FEP.FiniteInformation

variable {S A : Type*} [Fintype S] [Fintype A] {n : ℕ}

theorem normalizer_pos (p : FiniteLaw A) {f : A → ℝ} (hf : ∀ x, 0 < f x) :
    0 < smoothingNormalizer p f := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < p x := by
    by_contra! hn
    have : (∑ x, p x) ≤ 0 := Finset.sum_nonpos fun x _ => hn x
    rw [p.sum_one] at this
    norm_num at this
  exact Finset.sum_pos' (fun y _ => mul_nonneg (p.nonneg _) (hf _).le)
    ⟨x, mem_univ x, mul_pos hx (hf x)⟩

theorem message_pos (K : Fin n → FiniteKernel S S) {g : Fin (n + 1) → S → ℝ}
    (hg : ∀ i x, 0 < g i x) (i : Fin (n + 1)) (x : S) : 0 < message K g i x := by
  induction i using Fin.reverseInduction generalizing x with
  | last => rw [message_last]; exact hg _ _
  | cast t ih =>
    rw [message_step]
    exact mul_pos (hg _ _) (normalizer_pos _ ih)

/-- Log ratio on occupied atoms suffices. Costs and offsets may be signed. -/
theorem objective_gap (Q R P : FiniteLaw A) (τ : ℝ) (C V : A → ℝ)
    (hR : ∀ x, Q x ≠ 0 → 0 < R x) (hP : ∀ x, Q x ≠ 0 → 0 < P x)
    (h : ∀ x, Q x ≠ 0 → τ * (Real.log (P x) - Real.log (R x)) = V x - C x) :
    expectation Q C + τ * finiteKL Q R - expectation Q V = τ * finiteKL Q P := by
  rw [finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ hR,
    finiteKL_eq_crossEntropy_sub_entropy_of_relativeSupport _ _ hP]
  suffices expectation Q C - expectation Q V =
      τ * (crossEntropy Q P - crossEntropy Q R) by linarith
  unfold expectation crossEntropy
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : Q x = 0
  · simp [hx]
  linear_combination Q x * h x hx

/-- Exponential site weights, including the cost at the terminal time. -/
noncomputable def weight (τ : ℝ) (c : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) (x : S) :=
  Real.exp (-(c i x / τ))

omit [Fintype S] in
theorem weight_pos (τ : ℝ) (c : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) (x : S) :
    0 < weight τ c i x := Real.exp_pos _

noncomputable def value (τ : ℝ) (K : Fin n → FiniteKernel S S)
    (c : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) (x : S) :=
  -τ * Real.log (message K (weight τ c) i x)

theorem backup (τ : ℝ) (K : Fin n → FiniteKernel S S) (c : Fin (n + 1) → S → ℝ)
    (t : Fin n) :
    message K (weight τ c) t.castSucc =
      desirabilityStep (K t) (fun x => c t.castSucc x / τ) (message K (weight τ c) t.succ) ∧
    ∀ x, 0 < smoothingNormalizer ((K t).row x) (message K (weight τ c) t.succ) := by
  exact ⟨funext (message_step _ _ _), fun _ => normalizer_pos _ (message_pos K (weight_pos τ c) _)⟩

/-- Passive and optimal path laws start from exactly the same law. -/
noncomputable def optimal (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S)
    (τ : ℝ) (c : Fin (n + 1) → S → ℝ) :=
  law μ (tilt K (fun i x => (weight_pos τ c i x).le) (fun _ => μ))

theorem conditional_factor (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S)
    (τ : ℝ) (c : Fin (n + 1) → S → ℝ) (ω : Fin (n + 1) → S) :
    optimal μ K τ c ω * message K (weight τ c) 0 (ω 0) =
      law μ K ω * Real.exp (-(∑ i, c i (ω i)) / τ) := by
  unfold optimal law mass
  dsimp only
  rw [mul_assoc, mul_comm _ (message ..), factor, mul_assoc]
  simp_rw [weight, ← Real.exp_sum, sum_neg_distrib, ← Finset.sum_div, neg_div]

theorem optimal_support (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S)
    (τ : ℝ) (c : Fin (n + 1) → S → ℝ) (ω : Fin (n + 1) → S) :
    0 < optimal μ K τ c ω ↔ 0 < law μ K ω := by
  rw [← mul_pos_iff_of_pos_right (message_pos K (weight_pos τ c) 0 (ω 0)),
    conditional_factor, mul_pos_iff_of_pos_right (Real.exp_pos _)]

/-- Every competitor with the right initial law is allowed, including non-Markov laws. -/
theorem path_gap [DecidableEq S] (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S)
    {τ : ℝ} (hτ : 0 < τ) (c : Fin (n + 1) → S → ℝ) (Q : FiniteLaw (Fin (n + 1) → S))
    (hμ : FiniteLaw.map (fun ω => ω 0) Q = μ) (hs : ∀ ω, Q ω ≠ 0 → 0 < law μ K ω) :
    expectation Q (fun ω => ∑ i, c i (ω i)) + τ * finiteKL Q (law μ K) -
      expectation μ (value τ K c 0) = τ * finiteKL Q (optimal μ K τ c) := by
  have hc : expectation μ (value τ K c 0) = expectation Q (fun ω => value τ K c 0 (ω 0)) := by
    rw [← hμ]
    exact smoothingNormalizer_map Q _ _
  rw [hc]
  have hp := fun ω h => (optimal_support μ K τ c ω).mpr (hs ω h)
  apply objective_gap _ _ _ _ _ _ hs hp
  intro ω hω
  have e := congrArg Real.log (conditional_factor μ K τ c ω)
  rw [Real.log_mul (hp ω hω).ne' (message_pos K (weight_pos τ c) _ _).ne',
    Real.log_mul (hs ω hω).ne' (Real.exp_pos _).ne', Real.log_exp] at e
  unfold value
  rw [show Real.log (optimal μ K τ c ω) - Real.log (law μ K ω) =
    -(∑ i, c i (ω i)) / τ - Real.log (message K (weight τ c) 0 (ω 0)) by linarith]
  field_simp
  ring

theorem unique_optimum [DecidableEq S] (μ : FiniteLaw S) (K : Fin n → FiniteKernel S S)
    {τ : ℝ} (hτ : 0 < τ) (c : Fin (n + 1) → S → ℝ) :
    let P := optimal μ K τ c
    FiniteLaw.map (fun ω => ω 0) P = μ ∧ (∀ ω, P ω ≠ 0 → 0 < law μ K ω) ∧
    ∀ Q : FiniteLaw (Fin (n + 1) → S), FiniteLaw.map (fun ω => ω 0) Q = μ →
      (∀ ω, Q ω ≠ 0 → 0 < law μ K ω) →
      let J := expectation Q (fun ω => ∑ i, c i (ω i)) + τ * finiteKL Q (law μ K)
      expectation μ (value τ K c 0) ≤ J ∧ (J = expectation μ (value τ K c 0) ↔ Q = P) := by
  refine ⟨initial_map .., fun ω h => (optimal_support ..).mp
    (lt_of_le_of_ne ((optimal μ K τ c).nonneg ω) (Ne.symm h)), ?_⟩
  intro Q hμ hs
  dsimp only
  rw [← sub_nonneg, path_gap μ K hτ c Q hμ hs, ← sub_eq_zero, path_gap μ K hτ c Q hμ hs]
  exact ⟨mul_nonneg hτ.le (finiteKL_nonneg _ _), by
    rw [mul_eq_zero, or_iff_right hτ.ne', finiteKL_eq_zero_iff]⟩

/-- A tilted row is feasible, attains the Bellman bound, and is its unique minimizer. -/
theorem bellman (K : Fin n → FiniteKernel S S) {τ : ℝ} (hτ : 0 < τ)
    (c : Fin (n + 1) → S → ℝ) (F : Fin n → FiniteLaw S) (t : Fin n) (x : S) :
    let R := (K t).row x
    let P := (tilt K (fun i y => (weight_pos τ c i y).le) F t).row x
    (∀ y, P y ≠ 0 → 0 < R y) ∧
    ∀ q : FiniteLaw S, (∀ y, q y ≠ 0 → 0 < R y) →
      let J := c t.castSucc x + expectation q (value τ K c t.succ) + τ * finiteKL q R
      J - value τ K c t.castSucc x = τ * finiteKL q P ∧
      value τ K c t.castSucc x ≤ J ∧ (J = value τ K c t.castSucc x ↔ q = P) := by
  intro R P
  let z := message K (weight τ c)
  have hz := message_pos K (weight_pos τ c)
  have hb := (backup τ K c t).2 x
  have fact (y : S) : P y * smoothingNormalizer R (z t.succ) = R y * z t.succ y :=
    terminalTiltKernel_factorization _ _ (message_nonneg K (fun i y =>
      (weight_pos τ c i y).le) _) (F t) x y
  have sup (y : S) : 0 < P y ↔ 0 < R y := by
    rw [← mul_pos_iff_of_pos_right (show 0 < smoothingNormalizer R (z t.succ) from hb),
      fact, mul_pos_iff_of_pos_right (show 0 < z t.succ y from hz _ _)]
  refine ⟨fun y h => (sup y).mp (lt_of_le_of_ne (P.nonneg y) (Ne.symm h)), ?_⟩
  intro q hq J
  have hp := fun y h => (sup y).mpr (hq y h)
  have gap : J - value τ K c t.castSucc x = τ * finiteKL q P := by
    have h := objective_gap q R P τ (value τ K c t.succ)
      (fun _ => value τ K c t.castSucc x - c t.castSucc x) hq hp
    have eq : (∀ y, q y ≠ 0 → τ * (Real.log (P y) - Real.log (R y)) =
        value τ K c t.castSucc x - c t.castSucc x - value τ K c t.succ y) := by
      intro y hy
      have e := congrArg Real.log (fact y)
      rw [Real.log_mul (hp y hy).ne' hb.ne', Real.log_mul (hq y hy).ne' (hz _ _).ne'] at e
      unfold value
      rw [message_step, Real.log_mul (weight_pos ..).ne' hb.ne', weight, Real.log_exp]
      change Real.log (P y) + Real.log (smoothingNormalizer ((K t).row x)
        (message K (weight τ c) t.succ)) =
        Real.log (R y) + Real.log (message K (weight τ c) t.succ y) at e
      rw [show Real.log (P y) - Real.log (R y) = Real.log (message K (weight τ c) t.succ y) -
        Real.log (smoothingNormalizer ((K t).row x) (message K (weight τ c) t.succ)) by linarith]
      field_simp
      ring
    specialize h eq
    rw [show expectation q (fun _ => value τ K c t.castSucc x - c t.castSucc x) =
      value τ K c t.castSucc x - c t.castSucc x by
        unfold expectation; rw [← sum_mul, q.sum_one, one_mul]] at h
    unfold J
    linarith
  refine ⟨gap, sub_nonneg.mp (gap.symm ▸ mul_nonneg hτ.le (finiteKL_nonneg q P)), ?_⟩
  rw [← sub_eq_zero, gap, mul_eq_zero, or_iff_right hτ.ne', finiteKL_eq_zero_iff]

/-! #### A fair passive row and the cost of preserving the initial marginal -/

noncomputable def logCost : Fin 2 → Bool → ℝ :=
  ![fun _ => 0, fun b => if b then Real.log 3 else 0]

noncomputable def fairRow : Fin 1 → FiniteKernel Bool Bool := fun _ => drawCopy 0

private theorem low_high :
    weight 1 logCost 1 false = 1 ∧ weight 1 logCost 1 true = 1 / 3 := by
  norm_num [weight, logCost, Real.exp_neg, Real.exp_log]

private theorem one_step (K : Fin 1 → FiniteKernel Bool Bool) (x : Bool) :
    message K (weight 1 logCost) 0 x = K 0 x false + K 0 x true / 3 := by
  have ht : message K (weight 1 logCost) 1 = weight 1 logCost 1 := message_last _ _
  refine (message_step K (weight 1 logCost) 0 x).trans ?_
  change weight 1 logCost 0 x * smoothingNormalizer ((K 0).row x)
    (message K (weight 1 logCost) 1) = _
  rw [ht, smoothingNormalizer, Fintype.sum_bool, low_high.1, low_high.2]
  norm_num [weight, logCost, FiniteKernel.row]
  ring

theorem fair_control :
    let P := optimal (FiniteLaw.pointMass false) fairRow 1 logCost
    P ![false,false] = 3 / 4 ∧ P ![false,true] = 1 / 4 ∧
      value 1 fairRow logCost 0 false = Real.log (3 / 2) := by
  have hz : message fairRow (weight 1 logCost) 0 false = 2/3 := by
    rw [one_step]; norm_num [fairRow, drawCopy, FiniteLaw.uniform]
  refine ⟨?_, ?_, ?_⟩
  · apply mul_right_cancel₀ (show message fairRow (weight 1 logCost) 0 false ≠ 0 by rw [hz]; norm_num)
    erw [conditional_factor, hz, Fin.sum_univ_succ]
    norm_num [law, mass, fairRow, drawCopy, FiniteLaw.uniform, FiniteLaw.pointMass, logCost]
  · apply mul_right_cancel₀ (show message fairRow (weight 1 logCost) 0 false ≠ 0 by rw [hz]; norm_num)
    erw [conditional_factor, hz, Fin.sum_univ_succ]
    norm_num [law, mass, fairRow, drawCopy, FiniteLaw.uniform, FiniteLaw.pointMass,
      logCost, Real.exp_neg, Real.exp_log]
  · rw [value, hz, neg_one_mul, ← Real.log_inv]
    norm_num

noncomputable def copyBit : Fin 1 → FiniteKernel Bool Bool := fun _ => FiniteKernel.identity

/-- The global tilt puts 3/4 mass on an initial false. The fixed-initial law stays fair. -/
theorem fixed_initial_witness :
    let μ : FiniteLaw Bool := FiniteLaw.uniform
    let g := weight 1 logCost
    let hp : 0 < smoothingNormalizer μ (message copyBit g 0) :=
      normalizer_pos μ (message_pos copyBit (weight_pos 1 logCost) 0)
    let G := smooth μ copyBit (fun i x => (weight_pos 1 logCost i x).le) hp (fun _ => μ)
    let P := optimal μ copyBit 1 logCost
    FiniteLaw.map (fun ω => ω 0) P = μ ∧
      expectation μ (value 1 copyBit logCost 0) = Real.log 3 / 2 ∧
      FiniteLaw.map (fun ω => ω 0) G false = 3 / 4 ∧
      FiniteLaw.map (fun ω => ω 0) G true = 1 / 4 := by
  intro μ g hp G P
  refine ⟨initial_map .., ?_, ?_⟩
  · norm_num [expectation, Fintype.sum_bool, μ, FiniteLaw.uniform, value, one_step,
      copyBit, FiniteKernel.identity, FiniteKernel.deterministic, one_div, Real.log_inv]
    rw [one_div (3 : ℝ), Real.log_inv]
    ring
  · unfold G smooth
    rw [initial_map]
    norm_num [forwardBackwardSmoothing, smoothingNormalizer, Fintype.sum_bool,
      μ, FiniteLaw.uniform, g, one_step, copyBit, FiniteKernel.identity,
      FiniteKernel.deterministic]

theorem unreachable_controllers :
    let K : Fin 1 → FiniteKernel Bool Bool := fun _ => FiniteKernel.deterministic (fun _ => false)
    K ≠ copyBit ∧ law (FiniteLaw.pointMass false) K = law (FiniteLaw.pointMass false) copyBit := by
  intro K
  constructor
  · intro h
    have he := congrArg (fun k : Fin 1 → FiniteKernel Bool Bool => k 0 true true) h
    norm_num [K, copyBit, FiniteKernel.identity, FiniteKernel.deterministic] at he
  · apply FiniteLaw.ext_mass
    funext ω
    cases h : ω 0 <;> simp [law, mass, K, copyBit, FiniteKernel.identity,
      FiniteKernel.deterministic, FiniteLaw.pointMass, h]

end WeightedPath

/-! ### Finite Schrödinger bridges

The endpoint projection works for rectangular tables. The lift needs positivity
only on the readout space, so passive paths may have zero probability.
-/

namespace Bridge

open FEP.VariationalDuality FEP.FiniteInformation FEP.DecisionRisk

variable {X Y Ω : Type*} [Fintype X] [Fintype Y] [Fintype Ω]

def Coupling (p : FiniteLaw (X × Y)) (a : FiniteLaw X) (b : FiniteLaw Y) : Prop :=
  p.fstMarginal = a ∧ p.sndMarginal = b

/-- A multiplicative representation includes strict positivity of both potentials. -/
def Scaling (r p : FiniteLaw (X × Y)) (u : X → ℝ) (v : Y → ℝ) : Prop :=
  (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ ∀ i j, p (i,j) = u i * r (i,j) * v j

theorem scaling_exists (r : FiniteLaw (X × Y)) (a : FiniteLaw X) (b : FiniteLaw Y)
    (hr : ∀ z, 0 < r z) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    ∃ p : FiniteLaw (X × Y), Coupling p a b ∧ ∃ u v, Scaling r p u v := by
  classical
  let T : X ⊕ Y → X × Y → ℝ := Sum.elim
    (fun i z => if z.1 = i then 1 else 0) (fun j z => if z.2 = j then 1 else 0)
  let d : X ⊕ Y → ℝ := Sum.elim a.mass b.mass
  have left (p : FiniteLaw (X × Y)) (i : X) : expectation p (T (.inl i)) = p.fstMarginal i := by
    simp [expectation, T, Fintype.sum_prod_type, mul_ite, FiniteLaw.fstMarginal]
    rw [Finset.sum_comm]
    simp
  have right (p : FiniteLaw (X × Y)) (j : Y) : expectation p (T (.inr j)) = p.sndMarginal j := by
    simp [expectation, T, Fintype.sum_prod_type, mul_ite, FiniteLaw.sndMarginal]
  have feasible (k : X ⊕ Y) : expectation (a.product b) (T k) = d k := by
    cases k with
    | inl i => exact (left _ i).trans (FiniteLaw.product_fstMarginal_mass a b i)
    | inr j => exact (right _ j).trans (FiniteLaw.product_sndMarginal_mass a b j)
  obtain ⟨p, hp, hm, c, l, he⟩ := interior_moment_projection r hr T d (a.product b)
    (fun z => mul_pos (ha z.1) (hb z.2)) feasible
  let k := c - ∑ j, l j * d j
  refine ⟨p, ⟨FiniteLaw.ext_mass (funext fun i => (left p i).symm.trans (hm (.inl i))),
    FiniteLaw.ext_mass (funext fun j => (right p j).symm.trans (hm (.inr j)))⟩,
    fun i => Real.exp (k + l (.inl i)), fun j => Real.exp (l (.inr j)),
    fun _ => Real.exp_pos _, fun _ => Real.exp_pos _, ?_⟩
  intro i j
  have eq := he (i,j)
  simp_rw [mul_sub] at eq
  rw [sum_sub_distrib, Fintype.sum_sum_type] at eq
  have e : Real.log (p (i,j) / r (i,j)) = k + l (.inl i) + l (.inr j) := by
    simp only [T, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, mem_univ, ite_true] at eq
    unfold k
    linarith
  have m := congrArg Real.exp e
  rw [Real.exp_log (div_pos (hp _) (hr _)), Real.exp_add, div_eq_iff (hr _).ne'] at m
  rw [m]; ring

/-- Full endpoint support leaves exactly one reciprocal scalar freedom. -/
theorem potentials_unique {r p : FiniteLaw (X × Y)} {u u' : X → ℝ} {v v' : Y → ℝ}
    (hr : ∀ z, 0 < r z) (h : Scaling r p u v) (h' : Scaling r p u' v') :
    ∃ c : ℝ, 0 < c ∧ (∀ i, u' i = c * u i) ∧ (∀ j, v' j = v j / c) := by
  obtain ⟨⟨i₀,j₀⟩, _⟩ : ∃ z, 0 < r z := by
    by_contra! hn
    have hi := Finset.sum_nonpos (s := Finset.univ) (fun z _ => hn z)
    rw [r.sum_one] at hi
    norm_num at hi
  have eq (i : X) (j : Y) : u i * v j = u' i * v' j := by
    apply mul_right_cancel₀ (hr (i,j)).ne'
    rw [mul_right_comm, ← h.2.2, h'.2.2, mul_right_comm]
  refine ⟨v j₀ / v' j₀, div_pos (h.2.1 _) (h'.2.1 _), ?_, ?_⟩
  · intro i
    field_simp [(h'.2.1 j₀).ne']
    linarith [eq i j₀]
  · intro j
    field_simp [(h.2.1 j₀).ne', (h'.2.1 j₀).ne']
    apply mul_left_cancel₀ (h.1 i₀).ne'
    linear_combination v' j * eq i₀ j₀ - v' j₀ * eq i₀ j

variable [DecidableEq X] [DecidableEq Y]

/-- The passive conditional bridge, mixed with an arbitrary endpoint table. -/
noncomputable def lift (R : FiniteLaw Ω) (f : Ω → X × Y)
    (hr : ∀ z, 0 < R.map f z) (p : FiniteLaw (X × Y)) : FiniteLaw Ω where
  mass ω := R ω * (p (f ω) / R.map f (f ω))
  nonneg ω := mul_nonneg (R.nonneg _) (div_nonneg (p.nonneg _) (hr _).le)
  sum_one := by
    change smoothingNormalizer R (fun ω => p (f ω) / R.map f (f ω)) = 1
    rw [← smoothingNormalizer_map R f (fun z => p z / R.map f z)]
    unfold smoothingNormalizer
    rw [← p.sum_one]
    apply sum_congr rfl
    exact fun z _ => mul_div_cancel₀ _ (hr z).ne'

theorem lift_map (R : FiniteLaw Ω) (f : Ω → X × Y)
    (hr : ∀ z, 0 < R.map f z) (p : FiniteLaw (X × Y)) : (lift R f hr p).map f = p := by
  apply FiniteLaw.ext_mass
  funext z
  calc
    _ = R.map f z * (p z / R.map f z) := by
      rw [FiniteLaw.map_mass, FiniteLaw.map_mass f R z, sum_mul]
      apply sum_congr rfl
      intro ω _
      by_cases h : f ω = z <;> simp [lift, h]
    _ = p z := mul_div_cancel₀ _ (hr z).ne'

theorem lift_supported (R : FiniteLaw Ω) (f : Ω → X × Y)
    (hr : ∀ z, 0 < R.map f z) (p : FiniteLaw (X × Y)) (ω : Ω)
    (h : lift R f hr p ω ≠ 0) : 0 < R ω :=
  lt_of_le_of_ne (R.nonneg _) (Ne.symm (mul_ne_zero_iff.mp h).1)

theorem det_map (Q : FiniteLaw Ω) (f : Ω → X × Y) :
    (FiniteKernel.deterministic f).predictive Q = Q.map f := by
  apply FiniteLaw.ext_mass
  funext z
  simp [FiniteKernel.predictive_mass, FiniteKernel.deterministic,
    FiniteLaw.map_mass, eq_comm, mul_ite]

/-- Conditioning on any occupied endpoint pair gives the passive conditional path law. -/
theorem conditional_lift (R : FiniteLaw Ω) (f : Ω → X × Y)
    (hr : ∀ z, 0 < R.map f z) (p : FiniteLaw (X × Y)) (z : X × Y) (hz : p z ≠ 0) :
    (bayesReverse (lift R f hr p) (FiniteKernel.deterministic f) (fun _ => R)).row z =
    (bayesReverse R (FiniteKernel.deterministic f) (fun _ => R)).row z := by
  apply FiniteLaw.ext_mass
  funext ω
  let K := FiniteKernel.deterministic f
  change bayesReverse (lift R f hr p) K (fun _ => R) z ω = bayesReverse R K (fun _ => R) z ω
  have left := bayesReverse_joint (lift R f hr p) K (fun _ => R) z ω
  have right := bayesReverse_joint R K (fun _ => R) z ω
  rw [show K.predictive _ = _ from det_map (lift R f hr p) f, lift_map] at left
  rw [show K.predictive _ = _ from det_map R f] at right
  apply mul_left_cancel₀ hz
  rw [left]
  by_cases h : f ω = z
  · change R ω * (p (f ω) / R.map f (f ω)) * K ω z = _
    rw [h]
    rw [mul_right_comm, ← right, mul_right_comm, mul_div_cancel₀ _ (hr z).ne']
  · have hk : K ω z = 0 := ite_eq_right (Ne.symm h)
    rw [hk, mul_zero] at right
    rw [hk, mul_zero, (mul_eq_zero.mp right).resolve_left (hr z).ne', mul_zero]

theorem endpoint_chain (Q R : FiniteLaw Ω) (f : Ω → X × Y)
    (hs : ∀ ω, Q ω ≠ 0 → 0 < R ω) :
    finiteKL Q R - finiteKL (Q.map f) (R.map f) =
      conditionalKL (Q.map f)
        (bayesReverse Q (FiniteKernel.deterministic f) (fun _ => R))
        (bayesReverse R (FiniteKernel.deterministic f) (fun _ => R)) := by
  simpa only [det_map] using finiteKL_gap_eq_posterior Q R
    (FiniteKernel.deterministic f) hs (fun _ => R) (fun _ => R)

theorem lift_kl (R : FiniteLaw Ω) (f : Ω → X × Y)
    (hr : ∀ z, 0 < R.map f z) (p : FiniteLaw (X × Y)) :
    finiteKL (lift R f hr p) R = finiteKL p (R.map f) := by
  have e := endpoint_chain (lift R f hr p) R f (lift_supported R f hr p)
  rw [lift_map] at e
  rw [← sub_eq_zero, e, conditionalKL]
  apply sum_eq_zero
  intro z _
  by_cases hz : p z = 0
  · exact mul_eq_zero_of_left hz _
  rw [conditional_lift R f hr p z hz, finiteKL_self, mul_zero]

end Bridge

namespace Bridge

open FEP.VariationalDuality FEP.FiniteInformation

variable {X Y Ω : Type*} [Fintype X] [Fintype Y] [Fintype Ω]
  [DecidableEq X] [DecidableEq Y]

theorem scaled_mass (R : FiniteLaw Ω) (f : Ω → X × Y)
    (hr : ∀ z, 0 < R.map f z) {p : FiniteLaw (X × Y)}
    {u : X → ℝ} {v : Y → ℝ} (h : Scaling (R.map f) p u v) (ω : Ω) :
    lift R f hr p ω = u (f ω).1 * R ω * v (f ω).2 := by
  change R ω * (p (f ω) / R.map f (f ω)) = _
  rw [show p (f ω) = _ from h.2.2 (f ω).1 (f ω).2, mul_right_comm, mul_div_cancel_right₀ _ (hr _).ne']
  ring

private theorem expected_log (Q : FiniteLaw Ω) (f : Ω → X × Y)
    {a : FiniteLaw X} {b : FiniteLaw Y} (h : Coupling (Q.map f) a b)
    (u : X → ℝ) (v : Y → ℝ) :
    expectation Q (fun ω => Real.log (u (f ω).1) + Real.log (v (f ω).2)) =
      expectation a (fun i => Real.log (u i)) + expectation b (fun j => Real.log (v j)) := by
  rw [← h.1, ← h.2]
  change smoothingNormalizer Q (fun ω => Real.log (u (f ω).1) + Real.log (v (f ω).2)) = _
  rw [← smoothingNormalizer_map Q f (fun z => Real.log (u z.1) + Real.log (v z.2))]
  unfold smoothingNormalizer expectation FiniteLaw.fstMarginal FiniteLaw.sndMarginal
  dsimp only
  rw [Fintype.sum_prod_type]
  simp_rw [mul_add, sum_add_distrib, sum_mul]
  congr 1
  rw [sum_comm]

/-- All competitors with the prescribed marginals have the same log-density integral. -/
private theorem constant_gap (R Q : FiniteLaw Ω) (f : Ω → X × Y)
    (hr : ∀ z, 0 < R.map f z) {a : FiniteLaw X} {b : FiniteLaw Y}
    {p : FiniteLaw (X × Y)} {u : X → ℝ} {v : Y → ℝ}
    (h : Scaling (R.map f) p u v) (hQ : Coupling (Q.map f) a b)
    (hs : ∀ ω, Q ω ≠ 0 → 0 < R ω) :
    finiteKL Q R - finiteKL Q (lift R f hr p) =
      expectation a (fun i => Real.log (u i)) + expectation b (fun j => Real.log (v j)) := by
  have hp (ω : Ω) (hω : Q ω ≠ 0) : 0 < lift R f hr p ω := by
    rw [scaled_mass R f hr h]
    exact mul_pos (mul_pos (h.1 _) (hs _ hω)) (h.2.1 _)
  have e := WeightedPath.objective_gap Q R _ 1 (fun _ => 0)
    (fun ω => Real.log (u (f ω).1) + Real.log (v (f ω).2)) hs hp (by
      intro ω hω
      rw [scaled_mass R f hr h, Real.log_mul (mul_pos (h.1 _) (hs ω hω)).ne' (h.2.1 _).ne',
        Real.log_mul (h.1 _).ne' (hs ω hω).ne']
      ring)
  rw [expected_log Q f hQ u v, show expectation Q (fun _ => 0) = 0 by simp [expectation]] at e
  linarith

theorem path_pythagoras (R Q : FiniteLaw Ω) (f : Ω → X × Y)
    (hr : ∀ z, 0 < R.map f z) {a : FiniteLaw X} {b : FiniteLaw Y}
    {p : FiniteLaw (X × Y)} {u : X → ℝ} {v : Y → ℝ}
    (hp : Coupling p a b) (h : Scaling (R.map f) p u v) (hQ : Coupling (Q.map f) a b)
    (hs : ∀ ω, Q ω ≠ 0 → 0 < R ω) :
    finiteKL Q R = finiteKL Q (lift R f hr p) + finiteKL (lift R f hr p) R := by
  have c : Coupling ((lift R f hr p).map f) a b := by rwa [lift_map]
  have he := (constant_gap R Q f hr h hQ hs).trans
    (constant_gap R _ f hr h c (lift_supported R f hr p)).symm
  rw [finiteKL_self] at he
  linarith

/-- Static and dynamic minima agree. Both are attained uniquely, as laws. -/
theorem bridge_minimum (R : FiniteLaw Ω) (f : Ω → X × Y)
    (hr : ∀ z, 0 < R.map f z) {a : FiniteLaw X} {b : FiniteLaw Y}
    {p : FiniteLaw (X × Y)} {u : X → ℝ} {v : Y → ℝ}
    (hp : Coupling p a b) (h : Scaling (R.map f) p u v) :
    let P := lift R f hr p
    P.map f = p ∧ finiteKL P R = finiteKL p (R.map f) ∧
    (∀ Q : FiniteLaw Ω, Coupling (Q.map f) a b → (∀ ω, Q ω ≠ 0 → 0 < R ω) →
      finiteKL P R ≤ finiteKL Q R ∧ (finiteKL Q R = finiteKL P R ↔ Q = P)) ∧
    (∀ q, Coupling q a b → finiteKL p (R.map f) ≤ finiteKL q (R.map f) ∧
      (finiteKL q (R.map f) = finiteKL p (R.map f) ↔ q = p)) := by
  intro P
  have opt (Q : FiniteLaw Ω) (hq : Coupling (Q.map f) a b)
      (hs : ∀ ω, Q ω ≠ 0 → 0 < R ω) :
      finiteKL P R ≤ finiteKL Q R ∧ (finiteKL Q R = finiteKL P R ↔ Q = P) := by
    rw [path_pythagoras R Q f hr hp h hq hs]
    exact ⟨le_add_of_nonneg_left (finiteKL_nonneg _ _),
      by rw [add_eq_right, finiteKL_eq_zero_iff]⟩
  refine ⟨lift_map .., lift_kl .., opt, ?_⟩
  intro q hq
  have e := opt (lift R f hr q) (by rwa [lift_map]) (lift_supported R f hr q)
  unfold P at e
  rw [lift_kl, lift_kl] at e
  refine ⟨e.1, e.2.trans ⟨?_, by rintro rfl; rfl⟩⟩
  intro H
  simpa only [lift_map] using congrArg (FiniteLaw.map f) H

end Bridge

namespace Bridge

open WeightedPath

variable {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}

/-- Read the first and last coordinates of a path with at least one transition. -/
def endpoints (ω : Fin (n + 2) → S) := (ω 0, ω (Fin.last (n + 1)))

/-- The initial and terminal potentials are separated by unit site weights. -/
noncomputable def sites (u v : S → ℝ) : Fin (n + 2) → S → ℝ :=
  Fin.cons u (Fin.snoc (α := fun _ => S → ℝ) (fun _ : Fin n => fun _ => 1) v)

omit [Fintype S] [DecidableEq S] in
theorem endpoint_product (u v : S → ℝ) (ω : Fin (n + 2) → S) :
    (∏ i, sites u v i (ω i)) = u (endpoints ω).1 * v (endpoints ω).2 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp [sites, endpoints, Fin.succ_last]

theorem markov_realization (μ : FiniteLaw S) (K : Fin (n + 1) → FiniteKernel S S)
    (hr : ∀ z, 0 < (law μ K).map endpoints z)
    {p : FiniteLaw (S × S)} {u v : S → ℝ}
    (h : Scaling ((law μ K).map endpoints) p u v) (F : Fin (n + 1) → FiniteLaw S) :
    ∃ hg : ∀ i x, 0 ≤ sites (n := n) u v i x,
      smoothingNormalizer μ (message K (sites u v) 0) = 1 ∧
      lift (law μ K) endpoints hr p =
        law p.fstMarginal (tilt K hg F) := by
  let R := law μ K
  let P := lift R endpoints hr p
  have hg : ∀ i x, 0 ≤ sites (n := n) u v i x := by
    intro i x
    cases i using Fin.cases with
    | zero => exact (h.1 x).le
    | succ i =>
      cases i using Fin.lastCases with
      | last => simpa [sites] using (h.2.1 x).le
      | cast i => simp [sites]
  have eq (ω : Fin (n + 2) → S) : R ω * (∏ i, sites u v i (ω i)) = P ω := by
    unfold P
    rw [endpoint_product, scaled_mass R endpoints hr h]
    ring
  have norm : smoothingNormalizer μ (message K (sites u v) 0) = 1 := by
    rw [partition μ K hg]
    exact (sum_congr rfl (fun ω _ => eq ω)).trans P.sum_one
  refine ⟨hg, norm, ?_⟩
  let α := forwardBackwardSmoothing μ _ (message_nonneg K hg 0) (show 0 < _ by rw [norm]; norm_num)
  have hs : P = law α (tilt K hg F) := by
    apply FiniteLaw.ext_mass
    funext ω
    change P ω = smooth μ K hg (by rw [norm]; norm_num) F ω
    rw [smooth_mass, norm, div_one]
    exact (eq ω).symm
  have first : p.fstMarginal = α := by
    have proj : p.map Prod.fst = p.fstMarginal := by
      apply FiniteLaw.ext_mass
      funext i
      rw [FiniteLaw.map_mass, Fintype.sum_prod_type, sum_comm]
      simp [FiniteLaw.fstMarginal]
    rw [← proj, ← lift_map R endpoints hr p, FiniteLaw.map_comp]
    change P.map (fun ω => ω 0) = α
    rw [hs, initial_map]
  rw [first]
  exact hs

end Bridge

namespace Bridge

open WeightedPath FEP.DecisionRisk

/-- A Boolean channel with symmetric error probability. -/
def flipKernel (ε : ℝ) (h : 0 ≤ ε) (h' : ε ≤ 1) : FiniteKernel Bool Bool where
  mass i j := if i = j then 1 - ε else ε
  nonneg i j := by split <;> linarith
  sum_one i := by cases i <;> simp

noncomputable def bitReference : FiniteLaw (Fin 3 → Bool) :=
  law FiniteLaw.uniform ![flipKernel (1/6) (by norm_num) (by norm_num),
    flipKernel (1/4) (by norm_num) (by norm_num)]

noncomputable def bitCoupling : FiniteLaw (Bool × Bool) where
  mass z := if z.1 = false ∧ z.2 = true then 1 / 13 else 4 / 13
  nonneg z := by split <;> norm_num
  sum_one := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

theorem bit_endpoints (z : Bool × Bool) :
    bitReference.map endpoints z = if z.1 = z.2 then 2 / 6 else 1 / 6 := by
  rw [FiniteLaw.map_mass, ← (Fin.consEquiv fun _ : Fin 3 => Bool).sum_comp,
    Fintype.sum_prod_type]
  simp_rw [← (Fin.consEquiv fun _ : Fin 2 => Bool).sum_comp, Fintype.sum_prod_type,
    ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  rcases z with ⟨i,j⟩
  cases i <;> cases j <;> norm_num [Fintype.sum_bool, Fin.consEquiv, endpoints,
    bitReference, law, mass, FiniteLaw.uniform, Fin.prod_univ_two, flipKernel, Equiv.funUnique]

theorem bit_reference_pos (z : Bool × Bool) : 0 < bitReference.map endpoints z := by
  rw [bit_endpoints]; split <;> norm_num

theorem bit_scaling :
    Scaling (bitReference.map endpoints) bitCoupling
      (fun i => if i then 12 / 13 else 6 / 13) (fun j => if j then 1 else 2) ∧
    (bitCoupling.fstMarginal false, bitCoupling.fstMarginal true) = (5/13, 8/13) ∧
    (bitCoupling.sndMarginal false, bitCoupling.sndMarginal true) = (8/13, 5/13) := by
  refine ⟨⟨fun i => by cases i <;> norm_num, fun j => by cases j <;> norm_num, ?_⟩, ?_⟩
  · intro i j
    rw [bit_endpoints]
    cases i <;> cases j <;> norm_num [bitCoupling]
  · norm_num [FiniteLaw.fstMarginal, FiniteLaw.sndMarginal, Fintype.sum_bool, bitCoupling]

theorem middle_given_ends :
    let P := lift bitReference endpoints bit_reference_pos bitCoupling
    let B := fun Q => (bayesReverse Q (FiniteKernel.deterministic endpoints)
      (fun _ => bitReference)).row (false,false)
    let mid := fun ω : Fin 3 → Bool => ω 1
    (B bitReference).map mid true = 1/16 ∧ (B P).map mid true = 1/16 := by
  intro P B mid
  have he : B P = B bitReference :=
    conditional_lift bitReference endpoints bit_reference_pos bitCoupling _ (by norm_num [bitCoupling])
  rw [he, and_self, FiniteLaw.map_mass,
    ← (Fin.consEquiv fun _ : Fin 3 => Bool).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (Fin.consEquiv fun _ : Fin 2 => Bool).sum_comp, Fintype.sum_prod_type,
    ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  have hK := det_map bitReference endpoints
  have h : 0 < (FiniteKernel.deterministic endpoints).predictive bitReference (false,false) := by
    rw [hK]; exact bit_reference_pos _
  simp only [B, FiniteKernel.row, bayesReverse, dite_eq_left h, FiniteKernel.posterior]
  simp_rw [hK, bit_endpoints]
  norm_num [Fintype.sum_bool, Fin.consEquiv, endpoints, mid, FiniteKernel.deterministic,
    bitReference, law, mass, FiniteLaw.uniform, Fin.prod_univ_two, flipKernel, Equiv.funUnique]

theorem identity_infeasible {S : Type*} [Fintype S] [DecidableEq S]
    (μ a b : FiniteLaw S) (hne : a ≠ b) (Q : FiniteLaw (Fin 2 → S))
    (hs : ∀ ω, Q ω ≠ 0 → 0 < law μ (fun _ : Fin 1 => FiniteKernel.identity) ω) :
    ¬ Coupling (Q.map endpoints) a b := by
  intro hc
  have off (x y : S) (h : x ≠ y) : Q.map endpoints (x,y) = 0 := by
    rw [FiniteLaw.map_mass]
    apply sum_eq_zero
    intro ω _
    split
    · next he =>
        by_contra hn
        have hxy : ω 1 ≠ ω 0 := by
          change (ω 0, ω 1) = (x,y) at he
          exact fun e => h ((congrArg Prod.fst he).symm.trans
            (e.symm.trans (congrArg Prod.snd he)))
        have hi := hs ω hn
        simp [law, mass, FiniteKernel.identity, FiniteKernel.deterministic, hxy] at hi
    · rfl
  apply hne
  rw [← hc.1, ← hc.2]
  apply FiniteLaw.ext_mass
  funext i
  change (∑ j, Q.map endpoints (i,j)) = ∑ j, Q.map endpoints (j,i)
  apply sum_congr rfl
  intro j _
  by_cases h : i = j
  · rw [h]
  rw [off _ _ h, off _ _ (Ne.symm h)]

end Bridge

namespace Bridge

open FEP.VariationalDuality Filter Topology

variable {X Y Ω : Type*} [Fintype X] [Fintype Y] [Fintype Ω]
  [DecidableEq X] [DecidableEq Y]

/-- Mixing the same family of conditional bridges preserves TV exactly, because
different endpoint pairs have disjoint fibers. -/
theorem lift_tv (R : FiniteLaw Ω) (f : Ω → X × Y)
    (hr : ∀ z, 0 < R.map f z) (p q : FiniteLaw (X × Y)) :
    Sinkhorn.tv (lift R f hr p) (lift R f hr q) = Sinkhorn.tv p q := by
  let d := fun z => |p z - q z| / R.map f z
  have e (ω : Ω) : |lift R f hr p ω - lift R f hr q ω| = R ω * d (f ω) := by
    unfold lift d
    dsimp only
    rw [← mul_sub, ← sub_div, abs_mul, abs_of_nonneg (R.nonneg _), abs_div, abs_of_pos (hr _)]
  unfold Sinkhorn.tv
  simp_rw [e]
  congr 1
  change smoothingNormalizer R (fun ω => d (f ω)) = _
  rw [← smoothingNormalizer_map R f d]
  apply sum_congr rfl
  intro z _
  exact mul_div_cancel₀ _ (hr z).ne'

/-- The entire sequence of lifted tables converges to the unique path optimizer. -/
theorem lift_converges [Nonempty X] [Nonempty Y]
    (R : FiniteLaw Ω) (f : Ω → X × Y) (hr : ∀ z, 0 < R.map f z)
    {a : FiniteLaw X} {b : FiniteLaw Y} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {p : FiniteLaw (X × Y)} {u : X → ℝ} {v : Y → ℝ}
    (hp : Coupling p a b) (h : Scaling (R.map f) p u v) :
    Tendsto (fun k => Sinkhorn.tv (lift R f hr (Sinkhorn.law (R.map f) a b hr ha hb k))
      (lift R f hr p)) atTop (𝓝 0) := by
  simp_rw [lift_tv]
  exact Sinkhorn.tendsto_tv _ _ _ _ hr ha hb hp.1 hp.2 u v h.1 h.2.1 h.2.2

end Bridge

end FEP.TemporalInference
