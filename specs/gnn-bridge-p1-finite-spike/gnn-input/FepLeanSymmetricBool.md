# GNN Bridge: FepLean Symmetric Boolean Generative Model
# GNN Version: 1.0
# Deterministic projection of the compiled Lean instance
#   FEP.ActiveInference.symmetricBoolModel trueBiasedPolicyPrior
#   (fep_lean, lean/FepSketches/active_inference.lean:746-752).
# Every numeric literal below is the exact Lean source value;
# provenance file:line comments name each definition site.

## GNNSection
FepLeanSymmetricBool

## GNNVersionAndFlags
GNN v1

## ModelName
FepLean Symmetric Boolean Generative Model

## ModelAnnotation
Bridge P1 spike: the fep_lean active_inference.lean
GenerativeModel instance `symmetricBoolModel trueBiasedPolicyPrior`
(two policies, two hidden states, two observations, one step)
projected deterministically to GNN v1 syntax.
Extraction record (file:line in the fep_lean checkout at the
commit recorded under Signature):
- D initialState = fairBoolLaw (1/2, 1/2)
  [def active_inference.lean:721-725; use :748]
- B transition = fairBoolKernel, policy-indexed, all entries 1/2
  [def active_inference.lean:727-731; use :749]
- A likelihood = fairBoolKernel, all entries 1/2
  [def active_inference.lean:727-731; use :750]
- C preferences = fairBoolLaw (1/2, 1/2)
  [def active_inference.lean:721-725; use :751]
- E policyPrior = trueBiasedPolicyPrior: E(false)=1/4, E(true)=3/4
  [def active_inference.lean:733-737; parameter :746,:752]
- Timescale: one transition application [active_inference.lean:33-35]
- The Lean GenerativeModel carries no Action type, so no `u`
  variable or action edges are emitted.

## StateSpaceBlock
# Likelihood matrix: A[observation_outcomes, hidden_states]
A[2,2,type=float]      # likelihood : FiniteKernel State Outcome
# Transition matrix: B[next_state, previous_state, policy]
B[2,2,2,type=float]    # transition : Policy -> FiniteKernel State State
# Preference vector: C[observation_outcomes] (probability law)
C[2,type=float]        # preferences : FiniteLaw Outcome
# Prior vector: D[states]
D[2,type=float]        # initialState : FiniteLaw State
# Policy prior vector: E[policies]
E[2,type=float]        # policyPrior : FiniteLaw Policy
# Hidden state
s[2,1,type=float]      # initialState distribution
s_prime[2,1,type=float]  # predictedState (one-step)
# Observation
o[2,1,type=float]      # predictedOutcome distribution
# Policy
π[2,type=float]        # policy prior / posterior over policies
F[π,type=float]        # variationalFreeEnergy readout
G[π,type=float]        # expectedFreeEnergy readout
# Time
t[1,type=int]          # discrete time step (one-step model)

## Connections
# Plain edges only: the pipeline markdown parser (step 3) does not
# strip v1.1 ':annotation' suffixes and then warns on the targets;
# recorded as a GNN-side parser finding in the slice report.
D>s
s-B
B>s_prime
s_prime-A
A-o
E>π
π-B
C>G
G>π

## InitialParameterization
# Rounding policy: exact Lean rationals -> exact terminating
# decimal strings; no value is rounded.
# A: active_inference.lean:727-731 (mass _ _ := 1 / 2), used :750.
# Rows are observations, columns are hidden states (Bool: false, true).
A={
  (0.5, 0.5),
  (0.5, 0.5)
}

# B: active_inference.lean:727-731, policy-indexed at :749.
# B[next_state, previous_state, policy]; per-policy slices are
# column-stochastic 2x2 matrices (rows next, columns previous).
B={
  ( (0.5, 0.5), (0.5, 0.5) ),
  ( (0.5, 0.5), (0.5, 0.5) )
}

# C: active_inference.lean:721-725, used :751. Probability law
# over outcomes (Bool: false, true); emitted untransformed.
C={(0.5, 0.5)}

# D: active_inference.lean:721-725, used :748.
D={(0.5, 0.5)}

# E: active_inference.lean:733-737 (mass policy := if policy then
# 3 / 4 else 1 / 4), applied at :746,:752.
E={(0.25, 0.75)}

## Equations
# Lean-defined quantities over the projected instance
# (file:line in lean/FepSketches/active_inference.lean):
# predictedState  :33-35   q_π(s') = Σ_s B[s',s,π] D[s]
# predictedOutcome:43-45   p_π(o)  = Σ_s' A[o,s'] q_π(s')
# risk            :131-133 KL(p_π || C)
# ambiguity       :136-138 Σ_s' q_π(s') H(A[·,s'])
# expectedFreeEnergy :151-153 G(π) = risk(π) + ambiguity(π)
# variationalFreeEnergy :212-217 F = KL(q||posterior) + surprisal
# policyPosterior :478-488 Q(π) ∝ E(π) exp(-γ G(π))

## Time
Time=t
Dynamic
Discrete
ModelTimeHorizon=1

## ActInfOntologyAnnotation
A=LikelihoodMatrix
B=TransitionMatrix
C=Preferences
D=PriorOverHiddenStates
E=Habit
F=VariationalFreeEnergy
G=ExpectedFreeEnergy
s=HiddenState
s_prime=NextHiddenState
o=Observation
π=PolicyVector
t=Time

## ModelParameters
num_hidden_states: 2  # State = Bool
num_obs: 2            # Outcome = Bool
num_actions: 2        # B policy dimension = Policy = Bool
num_timesteps: 1      # one-step model

## Footer
FepLean bridge P1 spike: symmetric Boolean generative model
projected from fep_lean active_inference.lean
symmetricBoolModel trueBiasedPolicyPrior. One-step horizon,
no planning depth, no precision modulation.

## Signature
source_repository: fep_lean
source_commit: af7b4fc00882059257a2998b5bdc4e966350f5e0
pipeline_repository: GeneralizedNotationNotation
pipeline_commit: 84d551bb293f9749dcf01dc8b31162bdd1abbb54
lean_module: lean/FepSketches/active_inference.lean
lean_structure: FEP.ActiveInference.GenerativeModel
lean_instance: FEP.ActiveInference.symmetricBoolModel trueBiasedPolicyPrior
projection_tool: fep_lean specs/gnn-bridge-p1-finite-spike/projection.py (bridge P1/P2 deterministic emitter)
target_syntax: GNN v1 (docs/gnn/gnn_syntax.md v1.1 surface)
rounding_policy: exact Lean rationals emitted as shortest exact terminating decimal strings; non-terminating expansions are a no-go, never rounded
source_owners_sha256: c3747bb1d35d10276396953ed94d1be0b5efc24c85f1f64774106a8c4531a298
pipeline_owners_sha256: 3664a5818122e3f403c6101a9aceec925f84baf394ba8b44af6b22e43d1a7207
