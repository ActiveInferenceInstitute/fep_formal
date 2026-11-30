module
public import FepSketches.gnn_denotation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# GNN factorized discrete payloads and their joint payload

`FEP.GnnDenotation.DiscreteConforms` relates a GNN document to a payload with one
state space, one outcome space and one policy space. A factorized discrete
document carries one likelihood for each outcome modality and one transition
tensor, prior and habit for each state factor. This module states the payload
and document conditions for that layout and relates them to the single-space
predicate through a joint payload.

Contents:

  - `FactorizedPayload`: tables for a family of state factors `F` and a family of
    modalities `M`. A likelihood reads an outcome of its modality and a state of
    every factor; a transition tensor is ordered `(next, previous, action)`.
  - `FactorizedPayload.joint`: the `DiscretePayload` on the products of the state
    factors, the modalities and the policies, each entry the product of the
    components' entries. It extends `FiniteLaw.product` and
    `CollectiveInference.productKernel` from two components to a finite family,
    with likelihoods that may read every factor.
  - `vectorLaw_pi_iff`: for nonnegative entries, a product over a finite family
    is a vector law exactly when the product of the factors' totals is `1`; the
    factors themselves need not be vector laws.
  - `joint_likelihoodPayload`, `joint_kernelPayload`, `joint_preferences`,
    `joint_initialState`, `joint_habit`: each payload condition of the joint
    payload follows from the same condition on every component.
  - `FactorizedPayload.Lawful.joint`: lawful components give a joint payload that
    meets every payload field of `DiscreteConforms`.
  - `FactorizedConforms`: the document is well formed, declares and parameterizes
    each named tensor with the dimensions of the carriers, and the tables are
    lawful.
  - `twoFactorDoc`, `twoFactorConforms`: an exemplar document with two Boolean
    state factors and one Boolean modality, and its conformance.

Boundaries. The implication runs from the components to the joint payload only:
two priors with totals `2` and `1 / 2` have a joint payload that is a law.
`vectorLaw_pi_iff` gives the exact condition for a single such product field (a
prior or a preference vector, not the whole `FactorizedPayload.Lawful`
structure, which also carries likelihood and kernel payload conditions): the
factors' totals multiply to `1`, whether or not each factor is itself a law.
The joint payload is a construction on tables; this module does not build a
`GenerativeModel` from it, and it states nothing about the ontology annotation of
a factorized document, for which the GNN corpus has no fixed terms. A likelihood
that reads only some factors is a table that is constant in the others.
Compilation establishes the exemplar and the stated implications only. It
establishes nothing about GNN pipeline behavior.
-/

namespace FEP.GnnFactorized

open FEP FEP.GnnDocument FEP.GnnDenotation Finset
open scoped BigOperators

/-! ## Payload -/

/-- Numeric payload tables for a factorized discrete document: one likelihood and
one preference vector for each modality, and one transition tensor, initial
vector and habit vector for each state factor. -/
structure FactorizedPayload {F M : Type*} (State : F → Type*) (Outcome : M → Type*)
    (Policy : F → Type*) where
  aLikelihood : (m : M) → Outcome m → ((f : F) → State f) → ℝ
  bTransition : (f : F) → State f → State f → Policy f → ℝ
  cPreferences : (m : M) → Outcome m → ℝ
  dInitialState : (f : F) → State f → ℝ
  eHabit : (f : F) → Policy f → ℝ

variable {F M : Type*} [Fintype F] [DecidableEq F] [Fintype M] [DecidableEq M]
  {State : F → Type*} {Outcome : M → Type*} {Policy : F → Type*}
  [∀ f, Fintype (State f)] [∀ m, Fintype (Outcome m)] [∀ f, Fintype (Policy f)]

/-- The joint payload on the products of the state factors, the modalities and
the policies: each entry is the product of the components' entries. -/
noncomputable def FactorizedPayload.joint (p : FactorizedPayload State Outcome Policy) :
    DiscretePayload ((f : F) → State f) ((m : M) → Outcome m) ((f : F) → Policy f) where
  aLikelihood outcome state := ∏ m, p.aLikelihood m (outcome m) state
  bTransition next previous policy :=
    ∏ f, p.bTransition f (next f) (previous f) (policy f)
  cPreferences outcome := ∏ m, p.cPreferences m (outcome m)
  dInitialState state := ∏ f, p.dInitialState f (state f)
  eHabit policy := ∏ f, p.eHabit f (policy f)

/-- The sum over a finite product of index types of a product of entries is the
product of the sums. -/
theorem sum_pi_prod {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (g : (i : I) → X i → ℝ) :
    ∑ x : (i : I) → X i, ∏ i, g i (x i) = ∏ i, ∑ y, g i y := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- A product of vector laws over a finite family is a vector law on the product. -/
theorem vectorLaw_pi {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (v : (i : I) → X i → ℝ) (h : ∀ i, VectorLaw (v i)) :
    VectorLaw (fun x : (i : I) → X i => ∏ i, v i (x i)) := by
  refine ⟨fun x => Finset.prod_nonneg fun i _ => (h i).1 (x i), ?_⟩
  rw [sum_pi_prod v]
  exact Finset.prod_eq_one fun i _ => (h i).2

/-- For nonnegative entries, the product over a finite family is a vector law on
the product exactly when the product of the factors' totals is `1`. The factors
themselves need not be vector laws: two totals such as `2` and `1 / 2` multiply
to `1`. -/
theorem vectorLaw_pi_iff {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (v : (i : I) → X i → ℝ) (hnonneg : ∀ i x, 0 ≤ v i x) :
    VectorLaw (fun x : (i : I) → X i => ∏ i, v i (x i)) ↔ ∏ i, ∑ y, v i y = 1 := by
  constructor
  · intro h
    rw [← sum_pi_prod v]
    exact h.2
  · intro h
    refine ⟨fun x => Finset.prod_nonneg fun i _ => hnonneg i (x i), ?_⟩
    rw [sum_pi_prod v]
    exact h

variable (p : FactorizedPayload State Outcome Policy)

omit [DecidableEq F] [(f : F) → Fintype (State f)] [(f : F) → Fintype (Policy f)] in
/-- The joint likelihood is column-stochastic when every modality's likelihood is. -/
theorem joint_likelihoodPayload (h : ∀ m, LikelihoodPayload (p.aLikelihood m)) :
    LikelihoodPayload p.joint.aLikelihood := by
  refine ⟨fun outcome state => Finset.prod_nonneg fun m _ => (h m).1 (outcome m) state,
    fun state => ?_⟩
  change ∑ outcome : (m : M) → Outcome m, ∏ m, p.aLikelihood m (outcome m) state = 1
  rw [sum_pi_prod fun m y => p.aLikelihood m y state]
  exact Finset.prod_eq_one fun m _ => (h m).2 state

omit [DecidableEq M] [(m : M) → Fintype (Outcome m)] [(f : F) → Fintype (Policy f)] in
/-- The joint transition is a kernel payload when every factor's transition is. -/
theorem joint_kernelPayload (h : ∀ f, KernelPayload (p.bTransition f)) :
    KernelPayload p.joint.bTransition := by
  refine ⟨fun next previous policy =>
      Finset.prod_nonneg fun f _ => (h f).1 (next f) (previous f) (policy f),
    fun policy previous => ?_⟩
  change ∑ next : (f : F) → State f,
    ∏ f, p.bTransition f (next f) (previous f) (policy f) = 1
  rw [sum_pi_prod fun f y => p.bTransition f y (previous f) (policy f)]
  exact Finset.prod_eq_one fun f _ => (h f).2 (policy f) (previous f)

omit [DecidableEq F] [(f : F) → Fintype (State f)] [(f : F) → Fintype (Policy f)] in
/-- The joint preference vector is a law when every modality's is. -/
theorem joint_preferences (h : ∀ m, VectorLaw (p.cPreferences m)) :
    VectorLaw p.joint.cPreferences :=
  vectorLaw_pi p.cPreferences h

omit [DecidableEq M] [(m : M) → Fintype (Outcome m)] [(f : F) → Fintype (Policy f)] in
/-- The joint initial vector is a law when every factor's is. -/
theorem joint_initialState (h : ∀ f, VectorLaw (p.dInitialState f)) :
    VectorLaw p.joint.dInitialState :=
  vectorLaw_pi p.dInitialState h

omit [DecidableEq M] [(f : F) → Fintype (State f)] [(m : M) → Fintype (Outcome m)] in
/-- The joint habit vector is a law when every factor's is. -/
theorem joint_habit (h : ∀ f, VectorLaw (p.eHabit f)) :
    VectorLaw p.joint.eHabit :=
  vectorLaw_pi p.eHabit h

/-- The carrier normalization conditions on every component of a factorized
payload. -/
structure FactorizedPayload.Lawful (p : FactorizedPayload State Outcome Policy) : Prop where
  aPayload : ∀ m, LikelihoodPayload (p.aLikelihood m)
  bPayload : ∀ f, KernelPayload (p.bTransition f)
  cPayload : ∀ m, VectorLaw (p.cPreferences m)
  dPayload : ∀ f, VectorLaw (p.dInitialState f)
  ePayload : ∀ f, VectorLaw (p.eHabit f)

/-- Lawful components give a joint payload that meets every payload field of
`DiscreteConforms`. -/
theorem FactorizedPayload.Lawful.joint {p : FactorizedPayload State Outcome Policy}
    (h : p.Lawful) :
    LikelihoodPayload p.joint.aLikelihood ∧ KernelPayload p.joint.bTransition ∧
      VectorLaw p.joint.cPreferences ∧ VectorLaw p.joint.dInitialState ∧
      VectorLaw p.joint.eHabit :=
  ⟨joint_likelihoodPayload p h.aPayload, joint_kernelPayload p h.bPayload,
    joint_preferences p h.cPayload, joint_initialState p h.dPayload,
    joint_habit p h.ePayload⟩

/-! ## Document conformance -/

/-- The names a factorized document gives its tensors, and the order in which a
likelihood's state axes list the factors. -/
structure Naming (F M : Type*) where
  nameA : M → String
  nameB : F → String
  nameC : M → String
  nameD : F → String
  nameE : F → String
  factorOrder : List F

/-- Conformance of a factorized discrete document and payload: the document is
well formed; each likelihood is declared with its outcome dimension followed by
the state dimensions in `factorOrder`, each transition with
`(next, previous, action)` dimensions, and each vector with its carrier
cardinality; every named tensor is parameterized; and the tables are lawful. -/
structure FactorizedConforms (doc : GnnDocument) (names : Naming F M)
    (p : FactorizedPayload State Outcome Policy) : Prop where
  docWellFormed : WellFormed doc
  declA : ∀ m, declDims doc (names.nameA m) =
    some (Fintype.card (Outcome m) :: names.factorOrder.map fun f => Fintype.card (State f))
  declB : ∀ f, declDims doc (names.nameB f) =
    some [Fintype.card (State f), Fintype.card (State f), Fintype.card (Policy f)]
  declC : ∀ m, declDims doc (names.nameC m) = some [Fintype.card (Outcome m)]
  declD : ∀ f, declDims doc (names.nameD f) = some [Fintype.card (State f)]
  declE : ∀ f, declDims doc (names.nameE f) = some [Fintype.card (Policy f)]
  paramA : ∀ m, parameterizes doc (names.nameA m) = true
  paramB : ∀ f, parameterizes doc (names.nameB f) = true
  paramC : ∀ m, parameterizes doc (names.nameC m) = true
  paramD : ∀ f, parameterizes doc (names.nameD f) = true
  paramE : ∀ f, parameterizes doc (names.nameE f) = true
  lawful : p.Lawful

/-- The joint payload of a conforming factorized document meets every payload
field of `DiscreteConforms`. -/
theorem FactorizedConforms.joint {doc : GnnDocument} {names : Naming F M}
    {p : FactorizedPayload State Outcome Policy} (h : FactorizedConforms doc names p) :
    LikelihoodPayload p.joint.aLikelihood ∧ KernelPayload p.joint.bTransition ∧
      VectorLaw p.joint.cPreferences ∧ VectorLaw p.joint.dInitialState ∧
      VectorLaw p.joint.eHabit :=
  h.lawful.joint

/-! ## Exemplar: two Boolean state factors and one Boolean modality -/

/-- A factorized document with state factors `f0` and `f1`, each with two states
and one action, and one modality `m0` with two outcomes. -/
def twoFactorDoc : GnnDocument where
  sections :=
    [ .gnnSection "FepFormalTwoFactor"
    , .gnnVersionAndFlags .v1 []
    , .modelName "FEP_Formal Two-Factor Boolean Generative Model"
    , .modelAnnotation
        "Exemplar for the factorized discrete layout: two Boolean state factors \
         with one action each and one Boolean outcome modality."
    , .stateSpaceBlock
        [ ⟨"A_m0", [.lit 2, .lit 2, .lit 2], .floatT, none⟩
        , ⟨"B_f0", [.lit 2, .lit 2, .lit 1], .floatT, none⟩
        , ⟨"B_f1", [.lit 2, .lit 2, .lit 1], .floatT, none⟩
        , ⟨"C_m0", [.lit 2], .floatT, none⟩
        , ⟨"D_f0", [.lit 2], .floatT, none⟩
        , ⟨"D_f1", [.lit 2], .floatT, none⟩
        , ⟨"E_f0", [.lit 1], .floatT, none⟩
        , ⟨"E_f1", [.lit 1], .floatT, none⟩
        , ⟨"s_f0", [.lit 2, .lit 1], .floatT, none⟩
        , ⟨"s_f1", [.lit 2, .lit 1], .floatT, none⟩
        , ⟨"o_m0", [.lit 2, .lit 1], .floatT, none⟩
        , ⟨"t", [.lit 1], .intT, none⟩ ]
    , .connections
        [ ⟨"D_f0", .directed, "s_f0", none⟩
        , ⟨"D_f1", .directed, "s_f1", none⟩
        , ⟨"s_f0", .undirected, "A_m0", none⟩
        , ⟨"s_f1", .undirected, "A_m0", none⟩
        , ⟨"A_m0", .directed, "o_m0", none⟩
        , ⟨"s_f0", .undirected, "B_f0", none⟩
        , ⟨"s_f1", .undirected, "B_f1", none⟩ ]
    , .initialParameterization
        [ ⟨"A_m0", "{((0.5, 0.5), (0.5, 0.5)), ((0.5, 0.5), (0.5, 0.5))}"⟩
        , ⟨"B_f0", "{((1.0), (0.0)), ((0.0), (1.0))}"⟩
        , ⟨"B_f1", "{((1.0), (0.0)), ((0.0), (1.0))}"⟩
        , ⟨"C_m0", "{(0.5, 0.5)}"⟩
        , ⟨"D_f0", "{(0.5, 0.5)}"⟩
        , ⟨"D_f1", "{(0.25, 0.75)}"⟩
        , ⟨"E_f0", "{(1.0)}"⟩
        , ⟨"E_f1", "{(1.0)}"⟩ ]
    , .equations
        "predictedOutcome p(o) = Σ_{s0,s1} A_m0[o,s0,s1] D_f0[s0] D_f1[s1]."
    , .time
        [ ⟨"Time", some "t"⟩, ⟨"Dynamic", none⟩, ⟨"Discrete", none⟩
        , ⟨"ModelTimeHorizon", some "1"⟩ ]
    , .actInfOntologyAnnotation
        [ ⟨"A_m0", "LikelihoodMatrix"⟩, ⟨"B_f0", "TransitionMatrix"⟩
        , ⟨"B_f1", "TransitionMatrix"⟩, ⟨"C_m0", "Preferences"⟩
        , ⟨"D_f0", "PriorOverHiddenStates"⟩, ⟨"D_f1", "PriorOverHiddenStates"⟩
        , ⟨"E_f0", "Habit"⟩, ⟨"E_f1", "Habit"⟩, ⟨"s_f0", "HiddenState"⟩
        , ⟨"s_f1", "HiddenState"⟩, ⟨"o_m0", "Observation"⟩, ⟨"t", "Time"⟩ ]
    , .modelParameters
        [ ⟨"num_hidden_states_f0", "2"⟩, ⟨"num_hidden_states_f1", "2"⟩
        , ⟨"num_obs_m0", "2"⟩, ⟨"num_timesteps", "1"⟩ ]
    , .footer "FEP_Formal factorized exemplar: two Boolean state factors."
    , .signature "source_repository: fep_formal; target_syntax: GNN v1." ]

/-- The exemplar's tensor names. Factor `false` is `f0` and factor `true` is `f1`;
a likelihood lists `f0` before `f1`. -/
def twoFactorNaming : Naming Bool Unit where
  nameA _ := "A_m0"
  nameB f := if f then "B_f1" else "B_f0"
  nameC _ := "C_m0"
  nameD f := if f then "D_f1" else "D_f0"
  nameE f := if f then "E_f1" else "E_f0"
  factorOrder := [false, true]

/-- The exemplar's tables: a fair likelihood, identity transitions under the one
action, fair preferences, a fair prior on `f0`, the prior `(1/4, 3/4)` on `f1`,
and the habit on the one action. -/
noncomputable def twoFactorPayload :
    FactorizedPayload (fun _ : Bool => Bool) (fun _ : Unit => Bool) (fun _ : Bool => Unit) where
  aLikelihood _ _ _ := 1 / 2
  bTransition _ next previous _ := if next = previous then 1 else 0
  cPreferences _ _ := 1 / 2
  dInitialState f state := if f then (if state then 3 / 4 else 1 / 4) else 1 / 2
  eHabit _ _ := 1

/-- The exemplar document is well formed. -/
theorem twoFactorDoc_wellFormed : WellFormed twoFactorDoc := by decide

/-- The exemplar's tables are lawful. -/
theorem twoFactorPayload_lawful : twoFactorPayload.Lawful := by
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun f => ⟨?_, ?_⟩,
    fun _ => ⟨?_, ?_⟩⟩
  · intro outcome state
    simp only [twoFactorPayload]
    norm_num
  · intro state
    rw [Fintype.sum_bool]
    simp only [twoFactorPayload]
    norm_num
  · intro next previous policy
    simp only [twoFactorPayload]
    split <;> norm_num
  · intro policy previous
    rw [Fintype.sum_bool]
    cases previous <;> simp [twoFactorPayload]
  · intro outcome
    simp only [twoFactorPayload]
    norm_num
  · rw [Fintype.sum_bool]
    simp only [twoFactorPayload]
    norm_num
  · intro state
    cases f <;> cases state <;> norm_num [twoFactorPayload]
  · rw [Fintype.sum_bool]
    cases f <;> simp [twoFactorPayload] <;> norm_num
  · intro policy
    simp [twoFactorPayload]
  · simp [twoFactorPayload]

/-- The exemplar document and payload conform. -/
theorem twoFactorConforms :
    FactorizedConforms twoFactorDoc twoFactorNaming twoFactorPayload := by
  refine ⟨twoFactorDoc_wellFormed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    twoFactorPayload_lawful⟩
  · intro m
    simp [twoFactorNaming, declDims, findDecl, stateSpaceDecls, twoFactorDoc,
      Fintype.card_bool, dimsNat, dimNat]
  · intro f
    cases f <;>
      simp [twoFactorNaming, declDims, findDecl, stateSpaceDecls, twoFactorDoc,
        Fintype.card_bool, dimsNat, dimNat]
  · intro m
    simp [twoFactorNaming, declDims, findDecl, stateSpaceDecls, twoFactorDoc,
      Fintype.card_bool, dimsNat, dimNat]
  · intro f
    cases f <;>
      simp [twoFactorNaming, declDims, findDecl, stateSpaceDecls, twoFactorDoc,
        Fintype.card_bool, dimsNat, dimNat]
  · intro f
    cases f <;>
      simp [twoFactorNaming, declDims, findDecl, stateSpaceDecls, twoFactorDoc,
        dimsNat, dimNat]
  · intro m
    simp [twoFactorNaming, parameterizes, parameterizationEntries, twoFactorDoc]
  · intro f
    cases f <;> simp [twoFactorNaming, parameterizes, parameterizationEntries, twoFactorDoc]
  · intro m
    simp [twoFactorNaming, parameterizes, parameterizationEntries, twoFactorDoc]
  · intro f
    cases f <;> simp [twoFactorNaming, parameterizes, parameterizationEntries, twoFactorDoc]
  · intro f
    cases f <;> simp [twoFactorNaming, parameterizes, parameterizationEntries, twoFactorDoc]

/-- The joint payload of the exemplar meets every payload field of
`DiscreteConforms`. -/
theorem twoFactor_joint :
    LikelihoodPayload twoFactorPayload.joint.aLikelihood ∧
      KernelPayload twoFactorPayload.joint.bTransition ∧
      VectorLaw twoFactorPayload.joint.cPreferences ∧
      VectorLaw twoFactorPayload.joint.dInitialState ∧
      VectorLaw twoFactorPayload.joint.eHabit :=
  twoFactorConforms.joint

end FEP.GnnFactorized
