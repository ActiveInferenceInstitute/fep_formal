module
public import FepSketches.controlled_markov
public import FepSketches.variational_duality

@[expose] public section

/-!
# Finite closed-loop policy trees

The carrier is indexed by its finite remaining depth.  Every internal node
chooses an action and supplies one continuation for each possible observation.
Observation laws and belief updates stay on the shared `FiniteLaw` substrate;
the recursive optimum uses the existing finite argmin owner.
-/

namespace FEP.PolicyTrees

open FEP FEP.ActiveInference FEP.ControlledMarkov Finset
open scoped BigOperators

universe uBelief uState uAction uObservation

variable {Belief : Type uBelief} {State : Type uState}
  {Action : Type uAction} {Observation : Type uObservation}
  [Fintype Belief] [Fintype State] [Fintype Action] [Fintype Observation]

/-! ## Depth-indexed carrier and evaluation -/

/-- A finite policy tree: a leaf at depth zero, and otherwise an action paired
with an observation-indexed continuation of one smaller depth. -/
def PolicyTree (Action : Type uAction) (Observation : Type uObservation) :
    ℕ → Type (max uAction uObservation)
  | 0 => PUnit
  | depth + 1 => Action × (Observation → PolicyTree Action Observation depth)

noncomputable instance instFintypePolicyTree (depth : ℕ) :
    Fintype (PolicyTree Action Observation depth) := by
  induction depth with
  | zero =>
      exact inferInstanceAs (Fintype PUnit)
  | succ depth inductionHypothesis =>
      classical
      letI : Fintype (PolicyTree Action Observation depth) :=
        inductionHypothesis
      exact inferInstanceAs
        (Fintype (Action × (Observation → PolicyTree Action Observation depth)))

instance instNonemptyPolicyTree [Nonempty Action] (depth : ℕ) :
    Nonempty (PolicyTree Action Observation depth) := by
  induction depth with
  | zero => exact inferInstanceAs (Nonempty PUnit)
  | succ depth inductionHypothesis =>
      change Nonempty
        (Action × (Observation → PolicyTree Action Observation depth))
      obtain ⟨action⟩ := (inferInstance : Nonempty Action)
      obtain ⟨tail⟩ := inductionHypothesis
      exact ⟨(action, fun _ => tail)⟩

/-- Belief-indexed observation law, deterministic belief update, and
stage-dependent finite-horizon cost. -/
structure PolicyTreeModel
    (Belief Action Observation : Type*)
    [Fintype Belief] [Fintype Action] [Fintype Observation] where
  observationLaw : Belief → Action → FiniteLaw Observation
  update : Belief → Action → Observation → Belief
  stageCost : ℕ → Belief → Action → ℝ

/-- Recursive value of one observation-contingent policy tree. -/
noncomputable def policyTreeValue
    (model : PolicyTreeModel Belief Action Observation) :
    {depth : ℕ} → PolicyTree Action Observation depth → Belief → ℝ
  | 0, _, _ => 0
  | depth + 1, tree, belief =>
      model.stageCost depth belief tree.1 +
        ∑ observation,
          model.observationLaw belief tree.1 observation *
            policyTreeValue model (tree.2 observation)
              (model.update belief tree.1 observation)

/-- Exact node recursion, including observation-weighted continuation. -/
theorem policyTreeValue_node
    (model : PolicyTreeModel Belief Action Observation)
    {depth : ℕ} (action : Action)
    (continuation : Observation → PolicyTree Action Observation depth)
    (belief : Belief) :
    policyTreeValue (depth := depth + 1) model (action, continuation) belief =
      model.stageCost depth belief action +
        ∑ observation,
          model.observationLaw belief action observation *
            policyTreeValue model (continuation observation)
              (model.update belief action observation) :=
  rfl

/-! ## Finite Bellman optimum -/

/-- Backward-inducted optimal value, selecting a finite action minimizer at
every reachable observation branch. -/
noncomputable def optimalTreeValue [Nonempty Action]
    (model : PolicyTreeModel Belief Action Observation) : ℕ → Belief → ℝ
  | 0, _ => 0
  | depth + 1, belief =>
      let objective := fun action =>
        model.stageCost depth belief action +
          ∑ observation,
            model.observationLaw belief action observation *
              optimalTreeValue model depth
                (model.update belief action observation)
      objective (finiteArgmin objective)

/-- Action attaining the finite Bellman minimum at one tree node. -/
noncomputable def optimalTreeAction [Nonempty Action]
    (model : PolicyTreeModel Belief Action Observation)
    (depth : ℕ) (belief : Belief) : Action :=
  finiteArgmin fun action =>
    model.stageCost depth belief action +
      ∑ observation,
        model.observationLaw belief action observation *
          optimalTreeValue model depth
            (model.update belief action observation)

/-- The optimal value exposes the exact action minimum and
observation-weighted continuation at every successor depth. -/
theorem optimalTreeValue_eq_min [Nonempty Action]
    (model : PolicyTreeModel Belief Action Observation)
    (depth : ℕ) (belief : Belief) :
    optimalTreeValue model (depth + 1) belief =
      model.stageCost depth belief (optimalTreeAction model depth belief) +
        ∑ observation,
          model.observationLaw belief (optimalTreeAction model depth belief)
              observation *
            optimalTreeValue model depth
              (model.update belief (optimalTreeAction model depth belief)
                observation) :=
  rfl

/-- The chosen Bellman action is no worse than any alternative action. -/
theorem optimalTreeAction_le [Nonempty Action]
    (model : PolicyTreeModel Belief Action Observation)
    (depth : ℕ) (belief : Belief) (alternative : Action) :
    model.stageCost depth belief (optimalTreeAction model depth belief) +
        ∑ observation,
          model.observationLaw belief (optimalTreeAction model depth belief)
              observation *
            optimalTreeValue model depth
              (model.update belief (optimalTreeAction model depth belief)
                observation) ≤
      model.stageCost depth belief alternative +
        ∑ observation,
          model.observationLaw belief alternative observation *
            optimalTreeValue model depth
              (model.update belief alternative observation) := by
  let objective : Action → ℝ := fun action =>
    model.stageCost depth belief action +
      ∑ observation,
        model.observationLaw belief action observation *
          optimalTreeValue model depth
            (model.update belief action observation)
  change objective (finiteArgmin objective) ≤ objective alternative
  exact finiteArgmin_le objective alternative

/-- A concrete optimal tree obtained by backward induction. -/
noncomputable def optimalPolicyTree [Nonempty Action]
    (model : PolicyTreeModel Belief Action Observation) :
    (depth : ℕ) → Belief → PolicyTree Action Observation depth
  | 0, _ => PUnit.unit
  | depth + 1, belief =>
      let action := optimalTreeAction model depth belief
      (action, fun observation =>
        optimalPolicyTree model depth (model.update belief action observation))

/-- The backward-inducted tree attains the recursively defined optimum. -/
theorem optimalPolicyTree_value [Nonempty Action]
    (model : PolicyTreeModel Belief Action Observation) :
    ∀ (depth : ℕ) (belief : Belief),
      policyTreeValue model (optimalPolicyTree model depth belief) belief =
        optimalTreeValue model depth belief
  | 0, _ => rfl
  | depth + 1, belief => by
      rw [optimalTreeValue_eq_min]
      change
        model.stageCost depth belief (optimalTreeAction model depth belief) +
            ∑ observation,
              model.observationLaw belief
                  (optimalTreeAction model depth belief) observation *
                policyTreeValue model
                  (optimalPolicyTree model depth
                    (model.update belief
                      (optimalTreeAction model depth belief) observation))
                  (model.update belief
                    (optimalTreeAction model depth belief) observation) = _
      apply congrArg
      apply Finset.sum_congr rfl
      intro observation _
      rw [optimalPolicyTree_value model depth]

/-- The recursive Bellman value is below the value of every tree on the same
finite depth carrier. -/
theorem optimalTreeValue_le_tree [Nonempty Action]
    (model : PolicyTreeModel Belief Action Observation) :
    ∀ {depth : ℕ} (tree : PolicyTree Action Observation depth)
      (belief : Belief),
      optimalTreeValue model depth belief ≤ policyTreeValue model tree belief
  | 0, _, _ => le_rfl
  | depth + 1, tree, belief => by
      let objective : Action → ℝ := fun action =>
        model.stageCost depth belief action +
          ∑ observation,
            model.observationLaw belief action observation *
              optimalTreeValue model depth
                (model.update belief action observation)
      change objective (finiteArgmin objective) ≤
        model.stageCost depth belief tree.1 +
          ∑ observation,
            model.observationLaw belief tree.1 observation *
              policyTreeValue model (tree.2 observation)
                (model.update belief tree.1 observation)
      calc
        objective (finiteArgmin objective) ≤ objective tree.1 :=
          finiteArgmin_le objective tree.1
        _ ≤ model.stageCost depth belief tree.1 +
            ∑ observation,
              model.observationLaw belief tree.1 observation *
                policyTreeValue model (tree.2 observation)
                  (model.update belief tree.1 observation) := by
          change
            model.stageCost depth belief tree.1 +
                ∑ observation,
                  model.observationLaw belief tree.1 observation *
                    optimalTreeValue model depth
                      (model.update belief tree.1 observation) ≤
              model.stageCost depth belief tree.1 +
                ∑ observation,
                  model.observationLaw belief tree.1 observation *
                    policyTreeValue model (tree.2 observation)
                      (model.update belief tree.1 observation)
          apply add_le_add (le_refl _)
          apply Finset.sum_le_sum
          intro observation _
          exact mul_le_mul_of_nonneg_left
            (optimalTreeValue_le_tree model (tree.2 observation)
              (model.update belief tree.1 observation))
            ((model.observationLaw belief tree.1).nonneg observation)

/-- An optimal finite policy tree exists and attains a value no larger than
every alternative tree at the same depth. -/
theorem exists_optimalPolicyTree [Nonempty Action]
    (model : PolicyTreeModel Belief Action Observation)
    (depth : ℕ) (belief : Belief) :
    ∃ tree : PolicyTree Action Observation depth,
      policyTreeValue model tree belief = optimalTreeValue model depth belief ∧
        ∀ alternative : PolicyTree Action Observation depth,
          policyTreeValue model tree belief ≤
            policyTreeValue model alternative belief := by
  refine ⟨optimalPolicyTree model depth belief,
    optimalPolicyTree_value model depth belief, ?_⟩
  intro alternative
  rw [optimalPolicyTree_value model depth belief]
  exact optimalTreeValue_le_tree model alternative belief

/-! ## Open-loop embedding and dominance -/

/-- A depth-indexed open-loop action plan. -/
def OpenLoopPlan (Action : Type uAction) : ℕ → Type uAction
  | 0 => PUnit
  | depth + 1 => Action × OpenLoopPlan Action depth

/-- Embed an open-loop plan by reusing the same continuation after every
possible observation. -/
def openLoopEmbedding :
    {depth : ℕ} → OpenLoopPlan Action depth → PolicyTree Action Observation depth
  | 0, _ => PUnit.unit
  | _depth + 1, plan =>
      (plan.1, fun _ => openLoopEmbedding plan.2)

/-- Recursive value of an observation-ignoring action plan. -/
noncomputable def openLoopValue
    (model : PolicyTreeModel Belief Action Observation) :
    {depth : ℕ} → OpenLoopPlan Action depth → Belief → ℝ
  | 0, _, _ => 0
  | depth + 1, plan, belief =>
      model.stageCost depth belief plan.1 +
        ∑ observation,
          model.observationLaw belief plan.1 observation *
            openLoopValue model plan.2
              (model.update belief plan.1 observation)

/-- Observation-ignoring tree continuations preserve the open-loop value. -/
theorem openLoopEmbedding_value
    (model : PolicyTreeModel Belief Action Observation) :
    ∀ {depth : ℕ} (plan : OpenLoopPlan Action depth) (belief : Belief),
      policyTreeValue model (openLoopEmbedding plan) belief =
        openLoopValue model plan belief
  | 0, _, _ => rfl
  | depth + 1, plan, belief => by
      change
        model.stageCost depth belief plan.1 +
            ∑ observation,
              model.observationLaw belief plan.1 observation *
                policyTreeValue model (openLoopEmbedding plan.2)
                  (model.update belief plan.1 observation) = _
      apply congrArg
      apply Finset.sum_congr rfl
      intro observation _
      rw [openLoopEmbedding_value model plan.2]

/-- The closed-loop optimum is no worse than every embedded open-loop plan. -/
theorem optimalTree_le_openLoop [Nonempty Action]
    (model : PolicyTreeModel Belief Action Observation)
    {depth : ℕ} (plan : OpenLoopPlan Action depth) (belief : Belief) :
    optimalTreeValue model depth belief ≤ openLoopValue model plan belief := by
  rw [← openLoopEmbedding_value model plan belief]
  exact optimalTreeValue_le_tree model (openLoopEmbedding plan) belief

/-! ## Treewise expected-free-energy decomposition -/

/-- A belief-indexed finite generative model and observation update used to
lift the one-step full-support EFE identity through a policy tree. -/
structure EFEPolicyTreeModel
    (Belief State Action Observation : Type*)
    [Fintype Belief] [Fintype State] [Fintype Action] [Fintype Observation] where
  generative : Belief → GenerativeModel Action State Observation
  update : Belief → Action → Observation → Belief
  support : ∀ belief, FullSupport (generative belief)

/-- Tree model whose stage cost is one-step expected free energy. -/
noncomputable def efePolicyTreeModel
    (model : EFEPolicyTreeModel Belief State Action Observation) :
    PolicyTreeModel Belief Action Observation where
  observationLaw belief action :=
    predictedOutcome (model.generative belief) action
  update := model.update
  stageCost _ belief action :=
    expectedFreeEnergy (model.generative belief) action

/-- Same observation dynamics with stage cost written as risk plus ambiguity. -/
noncomputable def riskAmbiguityPolicyTreeModel
    (model : EFEPolicyTreeModel Belief State Action Observation) :
    PolicyTreeModel Belief Action Observation where
  observationLaw belief action :=
    predictedOutcome (model.generative belief) action
  update := model.update
  stageCost _ belief action :=
    risk (model.generative belief) action +
      ambiguity (model.generative belief) action

/-- The one-step full-support EFE identity lifts through every branch of a
finite policy tree. -/
theorem policyTree_efe_eq_risk_add_ambiguity
    (model : EFEPolicyTreeModel Belief State Action Observation) :
    ∀ {depth : ℕ} (tree : PolicyTree Action Observation depth)
      (belief : Belief),
      policyTreeValue (efePolicyTreeModel model) tree belief =
        policyTreeValue (riskAmbiguityPolicyTreeModel model) tree belief
  | 0, _, _ => rfl
  | depth + 1, tree, belief => by
      change
        expectedFreeEnergy (model.generative belief) tree.1 +
            ∑ observation,
              predictedOutcome (model.generative belief) tree.1 observation *
                policyTreeValue (efePolicyTreeModel model) (tree.2 observation)
                  (model.update belief tree.1 observation) =
          (risk (model.generative belief) tree.1 +
              ambiguity (model.generative belief) tree.1) +
            ∑ observation,
              predictedOutcome (model.generative belief) tree.1 observation *
                policyTreeValue (riskAmbiguityPolicyTreeModel model)
                  (tree.2 observation)
                  (model.update belief tree.1 observation)
      rw [expectedFreeEnergy_eq_risk_add_ambiguity
        (model.generative belief) tree.1 (model.support belief)]
      apply congrArg
      apply Finset.sum_congr rfl
      intro observation _
      rw [policyTree_efe_eq_risk_add_ambiguity model
        (tree.2 observation)]

/-- Since every tree has equal EFE and risk-plus-ambiguity values, their finite
optimal values agree as well. -/
theorem optimalEFEValue_eq_riskAmbiguity [Nonempty Action]
    (model : EFEPolicyTreeModel Belief State Action Observation)
    (depth : ℕ) (belief : Belief) :
    optimalTreeValue (efePolicyTreeModel model) depth belief =
      optimalTreeValue (riskAmbiguityPolicyTreeModel model) depth belief := by
  apply le_antisymm
  · calc
      optimalTreeValue (efePolicyTreeModel model) depth belief ≤
          policyTreeValue (efePolicyTreeModel model)
            (optimalPolicyTree (riskAmbiguityPolicyTreeModel model)
              depth belief) belief :=
        optimalTreeValue_le_tree _ _ _
      _ = policyTreeValue (riskAmbiguityPolicyTreeModel model)
            (optimalPolicyTree (riskAmbiguityPolicyTreeModel model)
              depth belief) belief :=
        policyTree_efe_eq_risk_add_ambiguity model _ _
      _ = optimalTreeValue (riskAmbiguityPolicyTreeModel model)
            depth belief :=
        optimalPolicyTree_value _ _ _
  · calc
      optimalTreeValue (riskAmbiguityPolicyTreeModel model) depth belief ≤
          policyTreeValue (riskAmbiguityPolicyTreeModel model)
            (optimalPolicyTree (efePolicyTreeModel model) depth belief) belief :=
        optimalTreeValue_le_tree _ _ _
      _ = policyTreeValue (efePolicyTreeModel model)
            (optimalPolicyTree (efePolicyTreeModel model) depth belief) belief :=
        (policyTree_efe_eq_risk_add_ambiguity model _ _).symm
      _ = optimalTreeValue (efePolicyTreeModel model) depth belief :=
        optimalPolicyTree_value _ _ _

/-! ## Exact Boolean feedback witness -/

/-- A fair first observation followed by a terminal Boolean mismatch cost. -/
noncomputable def boolFeedbackModel : PolicyTreeModel Bool Bool Bool where
  observationLaw _ _ := fairBoolLaw
  update _ _ observation := observation
  stageCost depth belief action :=
    if depth = 0 then boolMismatchCost belief action else 0

/-- The feedback tree chooses its second action from the first observation. -/
noncomputable def boolFeedbackTree : PolicyTree Bool Bool 2 :=
  (false, fun observation =>
    (observation, fun _ => PUnit.unit))

/-- A two-step open-loop plan with an arbitrary fixed second action. -/
noncomputable def boolOpenLoopPlan (action : Bool) : OpenLoopPlan Bool 2 :=
  (false, (action, PUnit.unit))

/-- Observation-contingent feedback has exact value zero. -/
theorem boolFeedbackTree_value_zero :
    policyTreeValue boolFeedbackModel boolFeedbackTree false = 0 := by
  norm_num [policyTreeValue, boolFeedbackModel, boolFeedbackTree,
    fairBoolLaw, boolMismatchCost, Fintype.sum_bool]

/-- Every fixed open-loop second action has exact value one half. -/
theorem boolOpenLoop_value_half (action : Bool) :
    openLoopValue boolFeedbackModel (boolOpenLoopPlan action) false = 1 / 2 := by
  cases action <;>
    norm_num [openLoopValue, boolFeedbackModel, boolOpenLoopPlan,
      fairBoolLaw, boolMismatchCost, Fintype.sum_bool]

/-- The closed-loop Boolean tree strictly improves on every fixed open-loop
continuation. -/
theorem boolFeedbackTree_strictlyBetter (action : Bool) :
    policyTreeValue boolFeedbackModel boolFeedbackTree false <
      openLoopValue boolFeedbackModel (boolOpenLoopPlan action) false := by
  rw [boolFeedbackTree_value_zero, boolOpenLoop_value_half]
  norm_num

/-! ## Static hidden state, adaptive sensing, and complete observation transcripts

The policy chooses the next channel from earlier observations. Conditional
on the hidden state and those choices, its next observation is a new draw.
Histories are stored most recent first. No distribution over all beliefs
and no finite enumeration of the belief simplex enter the construction.
-/

section AdaptiveSensing
omit [Fintype Action]

variable {n : ℕ}

/-- Split an ordered transcript into one observation and the contingent suffix. -/
theorem sum_transcript_succ (f : (Fin (n+1) → Observation) → ℝ) :
    ∑ w, f w = ∑ y : Observation, ∑ v : Fin n → Observation, f (Fin.cons y v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Observation)) f,
    Fintype.sum_prod_type]
  rfl

/-- Ordered-history likelihood given the same latent state at all stages. -/
noncomputable def transcriptKernel (K : Action → FiniteKernel State Observation) :
    (n : ℕ) → PolicyTree Action Observation n → FiniteKernel State (Fin n → Observation)
  | 0, _ => ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩
  | n+1, t =>
    ⟨fun x w => K t.1 x (w 0) * transcriptKernel K n (t.2 (w 0)) x (Fin.tail w),
     fun x w => mul_nonneg ((K t.1).nonneg x (w 0))
       ((transcriptKernel K n (t.2 (w 0))).nonneg x (Fin.tail w)),
     fun x => by
       rw [sum_transcript_succ]
       simp only [Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, FiniteKernel.sum_one, mul_one]⟩

/-- Bayes on occupied observations, an arbitrary specified law otherwise. -/
noncomputable def sensedBelief (p : FiniteLaw State) (L : FiniteKernel State Observation)
    (y : Observation) (fallback : FiniteLaw State) : FiniteLaw State :=
  if h : 0 < L.predictive p y then L.posterior p y h else fallback

/-- Reconstruct the joint atom even on null branches. -/
theorem sensedBelief_reconstruction (p : FiniteLaw State) (L : FiniteKernel State Observation)
    (y : Observation) (fallback : FiniteLaw State) (x : State) :
    L.predictive p y * sensedBelief p L y fallback x = p x * L x y := by
  rcases (L.predictive p).nonneg y |>.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact le_antisymm (mul_nonneg (p.nonneg x) (L.nonneg x y))
      ((Finset.single_le_sum (fun z _ => mul_nonneg (p.nonneg z) (L.nonneg z y))
        (Finset.mem_univ x)).trans_eq h.symm)
  · rw [sensedBelief, dite_eq_left h, mul_comm, FiniteKernel.posterior_mul_predictive]

/-- Predicting the transcript factors through the posterior of the first reading. -/
theorem transcript_predictive_step (K : Action → FiniteKernel State Observation)
    (t : PolicyTree Action Observation (n+1)) (p fallback : FiniteLaw State)
    (w : Fin (n+1) → Observation) :
    (transcriptKernel K (n+1) t).predictive p w =
      (K t.1).predictive p (w 0) *
        (transcriptKernel K n (t.2 (w 0))).predictive
          (sensedBelief p (K t.1) (w 0) fallback) (Fin.tail w) := by
  rw [FiniteKernel.predictive_mass, FiniteKernel.predictive_mass
    (sensedBelief _ _ _ _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc _ (sensedBelief _ _ _ _ x), sensedBelief_reconstruction,
    mul_assoc, transcriptKernel]

/-- Sequential Bayes posterior along a transcript, including configurable
fallbacks indexed by the entire history on zero-probability branches. -/
noncomputable def leafBelief (K : Action → FiniteKernel State Observation)
    (f : List Observation → FiniteLaw State) :
    (n : ℕ) → PolicyTree Action Observation n → List Observation →
      FiniteLaw State → (Fin n → Observation) → FiniteLaw State
  | 0, _, _, p, _ => p
  | n+1, t, h, p, w =>
    leafBelief K f n (t.2 (w 0)) (w 0 :: h)
      (sensedBelief p (K t.1) (w 0) (f (w 0 :: h))) (Fin.tail w)

/-- The sequential posterior reconstructs the joint of the hidden state and
the complete transcript. Apply at any depth to obtain prefix reconstruction. -/
theorem leafBelief_reconstruction (K : Action → FiniteKernel State Observation)
    (f : List Observation → FiniteLaw State)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State)
    (w : Fin n → Observation) (x : State) :
    (transcriptKernel K n t).predictive p w * leafBelief K f n t h p w x =
      p x * transcriptKernel K n t x w := by
  induction n generalizing p h with
  | zero =>
    simp [transcriptKernel, FiniteKernel.predictive_mass, leafBelief, p.sum_one]
  | succ n ih =>
    rw [transcript_predictive_step K t p (f (w 0 :: h)), leafBelief,
      mul_assoc, ih, ← mul_assoc, sensedBelief_reconstruction, mul_assoc, transcriptKernel]

/-- The posterior on each occupied transcript is independent of every fallback. -/
theorem leafBelief_fallback_independent (K : Action → FiniteKernel State Observation)
    (f g : List Observation → FiniteLaw State)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State)
    (w : Fin n → Observation) (hw : 0 < (transcriptKernel K n t).predictive p w) :
    leafBelief K f n t h p w = leafBelief K g n t h p w := by
  apply FiniteLaw.ext_mass
  funext x
  apply mul_left_cancel₀ hw.ne'
  rw [leafBelief_reconstruction, leafBelief_reconstruction]

/-- Each node contributes its stage value times the probability of reaching
that history. Recurse at the updated posterior, with the actual branch action. -/
noncomputable def historySum (K : Action → FiniteKernel State Observation)
    (f : List Observation → FiniteLaw State)
    (stage : List Observation → FiniteLaw State → FiniteKernel State Observation → ℝ) :
    (n : ℕ) → PolicyTree Action Observation n → List Observation → FiniteLaw State → ℝ
  | 0, _, _, _ => 0
  | n+1, t, h, p =>
    stage h p (K t.1) + ∑ y, (K t.1).predictive p y *
      historySum K f stage n (t.2 y) (y :: h) (sensedBelief p (K t.1) y (f (y :: h)))

/-- Any real stage score has the same history-weighted sum for all null-row choices. -/
theorem historySum_fallback_independent (K : Action → FiniteKernel State Observation)
    (f g : List Observation → FiniteLaw State)
    (stage : List Observation → FiniteLaw State → FiniteKernel State Observation → ℝ)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    historySum K f stage n t h p = historySum K g stage n t h p := by
  induction n generalizing p h with
  | zero => rfl
  | succ n ih =>
    rw [historySum, historySum]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : 0 < (K t.1).predictive p y
    · simp only [sensedBelief, dite_eq_left hy]
      rw [ih]
    · have hz := le_antisymm (le_of_not_gt hy) (((K t.1).predictive p).nonneg y)
      rw [hz, zero_mul, zero_mul]

/-- Integrate a function of the first output and the remaining transcript. -/
theorem transcript_expectation_step (K : Action → FiniteKernel State Observation)
    (f : Observation → FiniteLaw State) (t : PolicyTree Action Observation (n+1))
    (p : FiniteLaw State) (g : (Fin (n+1) → Observation) → ℝ) :
    ∑ w, (transcriptKernel K (n+1) t).predictive p w * g w =
      ∑ y, (K t.1).predictive p y *
        ∑ v, (transcriptKernel K n (t.2 y)).predictive
          (sensedBelief p (K t.1) y (f y)) v * g (Fin.cons y v) := by
  rw [sum_transcript_succ]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [transcript_predictive_step K t p (f y), Fin.cons_zero, Fin.tail_cons, mul_assoc]

/-- The preference cost of a transcript uses the preference at each actual history. -/
noncomputable def transcriptSurprisal (c : List Observation → FiniteLaw Observation) :
    (n : ℕ) → List Observation → (Fin n → Observation) → ℝ
  | 0, _, _ => 0
  | n+1, h, w => -Real.log (c h (w 0)) + transcriptSurprisal c n (w 0 :: h) (Fin.tail w)

/-- Averaging the pathwise preference cost equals averaging the one-step
cross-entropies over histories. Real logs here use the totalized convention. -/
theorem transcript_expected_surprisal (K : Action → FiniteKernel State Observation)
    (f : List Observation → FiniteLaw State) (c : List Observation → FiniteLaw Observation)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    ∑ w, (transcriptKernel K n t).predictive p w * transcriptSurprisal c n h w =
      historySum K f (fun u q L => FiniteInformation.crossEntropy (L.predictive q) (c u))
        n t h p := by
  induction n generalizing p h with
  | zero => simp [transcriptSurprisal, historySum]
  | succ n ih =>
    rw [transcript_expectation_step K (fun y => f (y :: h)), historySum,
      FiniteInformation.crossEntropy, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    simp only [transcriptSurprisal, Fin.cons_zero, Fin.tail_cons, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, FiniteLaw.sum_one, one_mul, ih]
    ring

/-- Linearity of history averaging for differences of one-step scores. -/
theorem historySum_sub (K : Action → FiniteKernel State Observation)
    (f : List Observation → FiniteLaw State)
    (u v : List Observation → FiniteLaw State → FiniteKernel State Observation → ℝ)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    historySum K f (fun s q L => u s q L - v s q L) n t h p =
      historySum K f u n t h p - historySum K f v n t h p := by
  induction n generalizing h p with
  | zero => simp [historySum]
  | succ n ih =>
    simp only [historySum, ih, mul_sub, Finset.sum_sub_distrib]
    ring

end AdaptiveSensing

/-! ## Information about an evolving hidden state

At each node the action chooses a transition and a sensor. The state changes
before the reading. All expectations use the posterior for that branch.
Information here compares the next state and its reading conditional on the
past. It need not be information about the initial state.
-/

section EvolvingState
omit [Fintype Action]
open FiniteInformation VariationalDuality

variable {n : ℕ}

/-- Read the joint in the reverse order using any reconstructed posterior.
The weighted entropies at unused observations vanish. -/
theorem information_eq_entropy_sub_sensed_mean
    (p : FiniteLaw State) (L : FiniteKernel State Observation)
    (b : Observation → FiniteLaw State)
    (hb : ∀ y x, L.predictive p y * b y x = p x * L x y) :
    mutualInformation (L.joint p) =
      entropy p - ∑ y, L.predictive p y * entropy (b y) := by
  let R : FiniteKernel Observation State :=
    ⟨fun y => (b y).mass, fun y => (b y).nonneg, fun y => (b y).sum_one⟩
  have hfirst : (L.joint p).fstMarginal = p :=
    FiniteLaw.ext_mass (funext (FiniteKernel.joint_fstMarginal_mass _ _))
  have hswap : entropy (L.joint p) = entropy (R.joint (L.predictive p)) := by
    rw [entropy, entropy, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun x _ => congrArg Real.negMulLog (hb y x).symm
  rw [mutualInformation_eq_entropy_marginals_without_support, hfirst, hswap,
    entropy_joint_eq_add_conditional]
  change entropy p + entropy (L.predictive p) -
    (entropy (L.predictive p) + ∑ y, L.predictive p y * entropy (b y)) = _
  ring

/-- The expected sum of stage values and a terminal value under the actual
observation history. The newest reading is first in the history list. The
fallback at a zero-mass reading may depend on the entire history. -/
noncomputable def filterValue
    (T : Action → FiniteKernel State State) (L : Action → FiniteKernel State Observation)
    (f : List Observation → FiniteLaw State)
    (stage : List Observation → FiniteLaw State → Action → ℝ)
    (terminal : List Observation → FiniteLaw State → ℝ) :
    (n : ℕ) → PolicyTree Action Observation n → List Observation → FiniteLaw State → ℝ
  | 0, _, h, p => terminal h p
  | n+1, t, h, p =>
    stage h p t.1 + ∑ y, (L t.1).predictive ((T t.1).predictive p) y *
      filterValue T L f stage terminal n (t.2 y) (y :: h)
        (sensedBelief ((T t.1).predictive p) (L t.1) y (f (y :: h)))

/-- Transition uncertainty left in the old state after seeing the new state.
This reverse experiment conditions on the next state before any sensor noise. -/
noncomputable def forgottenEntropy (p : FiniteLaw State) (K : FiniteKernel State State) : ℝ :=
  ∑ x, K.predictive p x * entropy (sensedBelief p K x p)

/-- A prediction adds forward conditional entropy and loses the reverse
conditional entropy. This holds even for unused rows or columns. -/
theorem predictive_entropy_change (p : FiniteLaw State) (K : FiniteKernel State State) :
    entropy (K.predictive p) - entropy p = conditionalEntropy p K - forgottenEntropy p K := by
  have h := information_eq_entropy_sub_sensed_mean p K (fun x => sensedBelief p K x p)
    (fun x => sensedBelief_reconstruction _ _ x _)
  have hfirst : (K.joint p).fstMarginal = p :=
    FiniteLaw.ext_mass (funext (FiniteKernel.joint_fstMarginal_mass _ _))
  rw [mutualInformation_eq_entropy_marginals_without_support, hfirst,
    entropy_joint_eq_add_conditional] at h
  change entropy p + entropy (K.predictive p) - (entropy p + conditionalEntropy p K) =
    entropy p - forgottenEntropy p K at h
  linarith

variable (T : Action → FiniteKernel State State)
  (L : Action → FiniteKernel State Observation)
  (f : List Observation → FiniteLaw State)

/-- The expected sum of stage and terminal values is independent of fallback
choices at null histories. -/
theorem filterValue_fallback_independent (g : List Observation → FiniteLaw State)
    (stage : List Observation → FiniteLaw State → Action → ℝ)
    (terminal : List Observation → FiniteLaw State → ℝ)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    filterValue T L f stage terminal n t h p = filterValue T L g stage terminal n t h p := by
  induction n generalizing h p with
  | zero => rfl
  | succ n ih =>
    rw [filterValue, filterValue]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    rcases ((L t.1).predictive ((T t.1).predictive p)).nonneg y |>.eq_or_lt with hy | hy
    · rw [← hy, zero_mul, zero_mul]
    · simp only [sensedBelief, dite_eq_left hy, ih]

/-- An expectation of nonnegative stage and terminal values is nonnegative. -/
theorem filterValue_nonneg
    (stage : List Observation → FiniteLaw State → Action → ℝ)
    (terminal : List Observation → FiniteLaw State → ℝ)
    (hs : ∀ h p a, 0 ≤ stage h p a) (ht : ∀ h p, 0 ≤ terminal h p)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    0 ≤ filterValue T L f stage terminal n t h p := by
  induction n generalizing h p with
  | zero => exact ht h p
  | succ n ih =>
    rw [filterValue]
    exact add_nonneg (hs _ _ _) (Finset.sum_nonneg fun y _ =>
      mul_nonneg (((L t.1).predictive _).nonneg y) (ih _ _ _))

/-- Integrate a stage score over all histories, without a terminal payment. -/
noncomputable def filterSum
    (stage : List Observation → FiniteLaw State → Action → ℝ) :=
  filterValue T L f stage (fun _ _ => 0)

/-- Linearity holds with the same action and Bayes update in both summands. -/
theorem filterSum_sub (u v : List Observation → FiniteLaw State → Action → ℝ)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    filterSum T L f (fun s q a => u s q a - v s q a) n t h p =
      filterSum T L f u n t h p - filterSum T L f v n t h p := by
  unfold filterSum
  induction n generalizing h p with
  | zero => simp [filterValue]
  | succ n ih =>
    simp only [filterValue, ih, mul_sub, Finset.sum_sub_distrib]
    ring

/-- Information between the new state and its reading, given the history
and its chosen action. The prior here describes the state before transition. -/
noncomputable def sensingInformation (_ : List Observation) (p : FiniteLaw State) (a : Action) :
    ℝ :=
  mutualInformation ((L a).joint ((T a).predictive p))

/-- Expected posterior entropy at the leaves, integrated once along every branch. -/
noncomputable def terminalEntropy :=
  filterValue T L f (fun _ _ _ => 0) (fun _ p => entropy p)

/-- Each prediction changes the entropy available to the next reading.
Intermediate posterior entropies cancel with the actual branch probabilities. -/
theorem filter_information_telescope
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    filterSum T L f (sensingInformation T L) n t h p =
      entropy p - terminalEntropy T L f n t h p +
        filterSum T L f (fun _ q a => entropy ((T a).predictive q) - entropy q) n t h p := by
  unfold filterSum terminalEntropy
  induction n generalizing h p with
  | zero => simp [filterValue]
  | succ n ih =>
    rw [filterValue, filterValue, filterValue, sensingInformation,
      information_eq_entropy_sub_sensed_mean _ _
        (fun y => sensedBelief ((T t.1).predictive p) (L t.1) y (f (y :: h)))
        (fun y => sensedBelief_reconstruction _ _ y _)]
    simp only [ih, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring

/-- The sum of conditional sensing information plus the two losses equals
the initial entropy plus the fresh uncertainty generated by transitions. -/
theorem filter_information_balance
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    filterSum T L f (sensingInformation T L) n t h p + terminalEntropy T L f n t h p +
      filterSum T L f (fun _ q a => forgottenEntropy q (T a)) n t h p =
      entropy p + filterSum T L f (fun _ q a => conditionalEntropy q (T a)) n t h p := by
  rw [filter_information_telescope]
  simp_rw [predictive_entropy_change]
  rw [filterSum_sub T L f (fun _ q a => conditionalEntropy q (T a))
    (fun _ q a => forgottenEntropy q (T a))]
  ring

/-- Forward transition uncertainty bounds how much information can be
gained beyond the initial entropy. -/
theorem filter_information_bounds
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    0 ≤ filterSum T L f (sensingInformation T L) n t h p ∧
    filterSum T L f (sensingInformation T L) n t h p ≤
      entropy p + filterSum T L f (fun _ q a => conditionalEntropy q (T a)) n t h p := by
  constructor
  · exact filterValue_nonneg T L f _ _ (fun _ _ _ => mutualInformation_nonneg _)
      (fun _ _ => le_rfl) t h p
  · rw [← filter_information_balance]
    refine le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right ?_)
    · exact filterValue_nonneg T L f _ _ (fun _ _ _ => le_rfl)
        (fun _ _ => entropy_nonneg _) t h p
    · exact filterValue_nonneg T L f _ _ (fun _ q a => Finset.sum_nonneg fun x _ =>
        mul_nonneg (((T a).predictive q).nonneg x) (entropy_nonneg _))
        (fun _ _ => le_rfl) t h p

/-- Identity transitions recover the original static sensing experiment on
every policy tree, including trees with unreachable observations. -/
theorem filter_information_static [DecidableEq State]
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    filterSum (fun _ => FiniteKernel.identity) L f
        (sensingInformation (fun _ => FiniteKernel.identity) L) n t h p =
      historySum L f (fun _ q K => mutualInformation (K.joint q)) n t h p := by
  unfold filterSum
  induction n generalizing h p with
  | zero => rfl
  | succ n ih =>
    simp only [filterValue, historySum, FiniteKernel.predictive_identity, ih]
    simp only [sensingInformation, FiniteKernel.predictive_identity]

private theorem deterministic_conditional_entropy [DecidableEq State]
    (p : FiniteLaw State) (d : State → State) :
    conditionalEntropy p (FiniteKernel.deterministic d) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro y _
  by_cases hy : y = d x <;> simp [FiniteKernel.row, FiniteKernel.deterministic, hy]

/-- Deterministic controlled transitions, even noninvertible ones, cannot
raise the sensing budget above the initial entropy. -/
theorem filter_information_deterministic_le_entropy [DecidableEq State]
    (d : Action → State → State)
    (t : PolicyTree Action Observation n) (h : List Observation) (p : FiniteLaw State) :
    let D := fun a => FiniteKernel.deterministic (d a)
    filterSum D L f (sensingInformation D L) n t h p ≤ entropy p := by
  let D := fun a => FiniteKernel.deterministic (d a)
  have hz : filterSum D L f (fun _ q a => conditionalEntropy q (D a)) n t h p = 0 := by
    unfold filterSum
    induction n generalizing h p with
    | zero => rfl
    | succ n ih =>
      simp only [filterValue, ih, mul_zero, Finset.sum_const_zero, add_zero]
      exact deterministic_conditional_entropy _ _
  simpa only [hz, add_zero] using (filter_information_bounds D L f t h p).2

/-! ### Fresh state uncertainty and feedback from the sensor -/

/-- A fresh fair bit, independent of the input. -/
noncomputable def freshBitKernel : FiniteKernel Bool Bool :=
  ⟨fun _ => fairBoolLaw.mass, fun _ => fairBoolLaw.nonneg, fun _ => fairBoolLaw.sum_one⟩

/-- Keep the old bit on false, replace it by an independent fair bit on true. -/
noncomputable def resetOnTrue (a : Bool) : FiniteKernel Bool Bool :=
  if a then freshBitKernel else FiniteKernel.identity

private theorem identity_information [DecidableEq State] (p : FiniteLaw State) :
    mutualInformation (FiniteKernel.identity.joint p) = entropy p := by
  have hfirst : (FiniteKernel.identity.joint p).fstMarginal = p :=
    FiniteLaw.ext_mass (funext (FiniteKernel.joint_fstMarginal_mass _ _))
  rw [mutualInformation_eq_entropy_marginals_without_support, hfirst,
    entropy_joint_eq_add_conditional, FiniteKernel.identity,
    deterministic_conditional_entropy]
  change entropy p + entropy (FiniteKernel.identity.predictive p) - (entropy p + 0) = _
  rw [FiniteKernel.predictive_identity]
  ring

/-- Reveal a fair bit and reset it only if the first report is true. That
branch contributes half a bit to the average beyond the full initial bit. -/
theorem resetOnTrue_information :
    let L := fun _ : Bool => (FiniteKernel.identity : FiniteKernel Bool Bool)
    let I := filterSum resetOnTrue L (fun _ => fairBoolLaw)
      (sensingInformation resetOnTrue L) 2 boolFeedbackTree [] fairBoolLaw
    entropy fairBoolLaw = Real.log 2 ∧ I = 3 * Real.log 2 / 2 ∧ entropy fairBoolLaw < I := by
  dsimp only
  have hf : entropy fairBoolLaw = Real.log 2 := by
    norm_num [entropy, fairBoolLaw, Fintype.sum_bool, Real.negMulLog_eq_neg,
      show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]
    ring
  refine ⟨hf, ?_⟩
  suffices hs : filterSum resetOnTrue (fun _ => FiniteKernel.identity) (fun _ => fairBoolLaw)
      (sensingInformation resetOnTrue (fun _ => FiniteKernel.identity))
      2 boolFeedbackTree [] fairBoolLaw = 3 * Real.log 2 / 2 from
    ⟨hs, by rw [hf, hs]; linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]⟩
  have hr (q : FiniteLaw Bool) : freshBitKernel.predictive q = fairBoolLaw := by
    apply FiniteLaw.ext_mass
    funext x
    simp only [FiniteKernel.predictive_mass, freshBitKernel, ← Finset.sum_mul, q.sum_one, one_mul]
  simp only [filterSum, filterValue, sensingInformation, boolFeedbackTree, identity_information,
    Fintype.sum_bool, mul_zero, add_zero, resetOnTrue, Bool.false_eq_true, ↓reduceIte,
    FiniteKernel.predictive_identity, hr, hf]
  norm_num [sensedBelief, FiniteKernel.posterior, FiniteKernel.predictive_mass,
    FiniteKernel.identity, FiniteKernel.deterministic, fairBoolLaw, Fintype.sum_bool,
    entropy, Real.negMulLog_eq_neg]
  ring

/-- Joint law of the two post-transition states and both reports. The first
report selects the second action before the second state is sampled. -/
noncomputable def twoStepPathJoint (t : PolicyTree Action Observation 2) (p : FiniteLaw State) :
    FiniteLaw ((State × State) × (Observation × Observation)) where
  mass := fun ((x, z), (y, w)) =>
    (T t.1).predictive p x * L t.1 x y * T (t.2 y).1 x z * L (t.2 y).1 z w
  nonneg xy := mul_nonneg (mul_nonneg
    (mul_nonneg (((T t.1).predictive p).nonneg _) ((L t.1).nonneg _ _))
    ((T _).nonneg _ _)) ((L _).nonneg _ _)
  sum_one := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, FiniteKernel.sum_one, mul_one]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) ((T t.1).predictive p).sum_one
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, FiniteKernel.sum_one, mul_one]

/-- Both readings are independent of the state they sense. The first is
then copied into the second state by feedback, so ordinary path mutual
information counts one bit although the sensing information is zero. -/
theorem feedback_path_information :
    let L := fun _ : Bool => freshBitKernel
    let I := filterSum boolActionTransition L (fun _ => fairBoolLaw)
      (sensingInformation boolActionTransition L) 2 boolFeedbackTree [] fairBoolLaw
    let J := twoStepPathJoint boolActionTransition L boolFeedbackTree fairBoolLaw
    I = 0 ∧ mutualInformation J = Real.log 2 ∧ I < mutualInformation J := by
  have hi (q : FiniteLaw Bool) : mutualInformation (freshBitKernel.joint q) = 0 :=
    mutualInformation_product_eq_zero q fairBoolLaw
  dsimp only
  have hz : filterSum boolActionTransition (fun _ => freshBitKernel) (fun _ => fairBoolLaw)
      (sensingInformation boolActionTransition (fun _ => freshBitKernel))
      2 boolFeedbackTree [] fairBoolLaw = 0 := by
    simp only [filterSum, filterValue, sensingInformation, hi, mul_zero, Finset.sum_const_zero,
      add_zero]
  rw [hz]
  suffices hj : mutualInformation (twoStepPathJoint boolActionTransition
      (fun _ => freshBitKernel) boolFeedbackTree fairBoolLaw) = Real.log 2 from
    ⟨rfl, hj, hj.symm ▸ Real.log_pos (by norm_num)⟩
  rw [mutualInformation_eq_entropy_marginals_without_support]
  have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h4 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  norm_num [entropy, FiniteLaw.fstMarginal, FiniteLaw.sndMarginal, twoStepPathJoint,
    boolActionTransition, boolFeedbackTree, freshBitKernel, fairBoolLaw,
    FiniteKernel.predictive_mass, FiniteKernel.deterministic, Fintype.sum_prod_type,
    Fintype.sum_bool, Real.negMulLog_eq_neg, h2, h4]
  ring

end EvolvingState

end FEP.PolicyTrees
