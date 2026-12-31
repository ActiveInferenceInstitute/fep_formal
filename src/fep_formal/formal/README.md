# FEP_Formal maintained Lean kernel

This directory owns canonical reusable Lean resources. The typed
[`manifest.py`](manifest.py) selects their exact paths, Lean module names,
roles and declaration namespaces. The generated
[`lean/FepSketches/`](../../../lean/FepSketches/) tree is a projection of those
owners, not a second authoring location.

## Time series and continuous control

The [composition guide](../../../docs/research/active-series.md) maps the
multivariate filter, vector and Gaussian forecasts, discounted control,
expected free energy and intervention intensity to their Lean owners.
[ActiveSeries](compositions/active_series.lean) combines a finite Bayesian
chart with a real vector action and a priced choice of intervention.
Import `FepSketches.composed` for the full interface.

## Control on the belief simplex

The [continuous belief guide](../../../docs/research/belief-control.md)
connects [Bayesian filtering](compositions/belief_pomdp.lean) and
[discounted optimization](compositions/belief_control.lean) to
[undiscounted average cost](compositions/average_limit.lean).
The [binary plant](compositions/nonlinear_sensor.lean) instantiates
the stability assumptions and [identifies the limiting bias](compositions/sensor_limit.lean).

The [market guide](../../../docs/research/market-control.md) explains the
[round-trip ledger](compositions/market_hedge.lean), [action elimination](compositions/market_control.lean),
[nonlinear sensor](compositions/market_sensor.lean) and
[price comparisons](compositions/market_comparative.lean). A separate
[byte codec](compositions/report_codec.lean) feeds the
[sequence gate](compositions/authenticated_reports.lean) and
[paired controller](compositions/signed_market.lean).

The [portfolio guide](../../../docs/research/portfolio-control.md) connects
[execution](compositions/portfolio_impact.lean) and
[constrained rebalancing](compositions/portfolio_choice.lean) to a
[controller with carried holdings](compositions/portfolio_control.lean).
[Potential transfer](compositions/potential_control.lean) accounts for
the impact term. [Constant means](compositions/portfolio_target.lean)
give an explicit target. [Conditional calibration](compositions/portfolio_calibration.lean)
and [forecast transfer](compositions/portfolio_transfer.lean) connect
fitted group means to expected cost bounds.

## Feedback and information

The [feedback guide](../../../specs/mathematical-foundations/feedback.md)
connects [posterior risk](decision_risk.lean), [evolving beliefs](policy_tree.lean),
[paired observers](perception_action_loop.lean) and [constrained expected
free energy](efe_policy_selection.lean). The [imported examples](../../../specs/mathematical-foundations/Feedback.lean)
exercise the shared public declarations. Keep the distinction between
support-restricted real identities and extended loss at impossible events.

## Grouping hidden states

[State resolution](state_resolution.lean) compares observed, predictive and
one-policy generalized costs before and after a stochastic grouping. The
[ontology guide](../../../specs/ontology-bridge/README.md) gives the support
conditions, a policy reversal and an optimum distinct from the prediction.
[Generalized inference](generalized_inference.lean) proves that the optimum
exists on the support of the prediction and gives a geometric error bound
for the damped update. A direct substitution can cycle.
The [topic bridge](compositions/finite_policy_action.lean) relates policy
epistemic value and observed free energy to the native discrete measures.

## Delayed evidence and control

The [agency guide](../../../specs/mathematical-foundations/agency.md) connects
[polynomial jets](jet_transport.lean) and [sensor replay](packet_fusion.lean)
to [interventions](intervention.lean), [adaptive decisions](adaptive_value.lean)
and [inventory accounting](inventory_control.lean). Import
`FepSketches.agency_witness` for the [closed examples](agency_witness.lean)
and the six-module chain.

## Proof ownership

Foundations own reusable finite and measure-theoretic carriers and laws.
Composition leaves own cross-topic theorems using stable catalog namespaces;
`composed.lean` is their import-only aggregate. Topic-local bodies remain in
[`catalogue/bodies/`](../catalogue/bodies/).

A Lean import records an implementation dependency. Authored scientific
relations and novelty bridges have their separate maintained YAML owners in
[`config/`](../../../config/README.md). A newly compiled module does not create
an edge or promote a semantic disposition.

The generated [coverage](../../../docs/formalism-coverage.md) and
[landscape](../../../docs/lean-landscape.md) describe the kernel's declared
surface. Exact statements and their support, positivity, independence,
regularity or invertibility premises remain in the qualified declarations.
The [support-aware variational guide](../../../docs/support-aware-variational-methods.md)
explains the reusable Gibbs/support extension and its claim boundaries.

## Endpoint tilts and supported path laws

`FEP.TemporalInference.terminalTiltKernel` reuses the finite smoothing law at
each transition row, with an explicit fallback on zero-normalizer rows.
`terminalTiltJoint_eq_smoothing` proves equality to joint endpoint smoothing
after tilting the initial law by its backward message. Null backward rows have
zero tilted source mass, so `terminalTiltJoint_fallback_invariant` applies to
arbitrary fallback laws.

The heterogeneous two-step construction retains the intermediate state in
`State × Middle × Terminal`. `terminalTiltTwoStepPath_eq_smoothing` factors
endpoint smoothing into the tilted initial law and two time-inhomogeneous
kernels. `terminalTiltTwoStepPath_fallback_invariant` proves equality of the
entire path law for arbitrary middle and terminal fallbacks, including reachable
null intermediate rows. Positive initial endpoint evidence is required;
`terminalTiltKernel_comp_of_pos` separately requires a positive backward source
row. The Boolean witnesses exhibit a positive surviving path and a reachable
null path with distinct fallback laws.

For time-dependent kernels on one finite state type,
`FEP.TemporalInference.WeightedPath` extends this argument to horizon
zero and every finite horizon. Its division-free `factor` identity yields
the partition function even when all paths have weight zero. A positive
partition is required by `smooth`. The fixed-initial controller instead
retains the initial law and uses only the tilted transitions. Its
`path_gap` applies to all relatively supported competitors with that
initial law. The Bellman lemma identifies the minimizing row.

`FEP.TemporalInference.Bridge` disintegrates over endpoint pairs and
mixes the conditional bridges using a new table. The endpoint table of
the passive law and both prescribed marginals must be strictly positive.
Intermediate transitions can vanish. The endpoint potentials are unique
up to reciprocal rescaling, and the minimizing path law is unique.
`FEP.VariationalDuality.Sinkhorn` treats positive rectangular tables.
`Bridge.lift_tv` transfers convergence to paths by an exact isometry.
The [proof guide](../../../specs/mathematical-foundations/README.md)
locates the corresponding modules, witnesses and boundary cases.

## Deterministic readouts and smoothing

`FEP.FiniteLaw.map_comp` composes successive deterministic readouts on an
arbitrary finite law. `FEP.TemporalInference.smoothingNormalizer_map`
transports the weighted finite sum when the fine weight is the pullback of a
coarse weight. It applies to signed weights at the level of that sum.
`FEP.TemporalInference.forwardBackwardSmoothing_map` gives the corresponding
identity of normalized laws with a nonnegative backward message and positive
evidence. This permits zero prior atoms, zero weights and unused labels.

The test for this transport is specific to the supplied backward message.
If that message changes within a readout fibre, the factorization premise
fails. The next section treats the separate requirements on transitions
and weighted block masses.

## Paired reads and cause-specific detection

For a fixed latent cause, two specific conditionally independent reads give
two marginal detected masses and a mass detected by both reads.
`FEP.TemporalInference.pairedRead_prevalence_identified` recovers the latent
cause mass as the product of the marginals divided by positive overlap.
`pairedRead_sensitivities_identified` recovers each sensitivity using the
other read's positive marginal. `pairedRead_prevalence_of_specific` states
the prevalence identity for a finite prior and sparse likelihood weights.

With dependence, `pairedRead_cells_feasible_iff` characterizes compatible
nonnegative cell masses. The condition gives a sharp lower bound equal to
the observed union, and `pairedRead_competing_prevalence_interval` adds the
upper bound from a second cause and a known combined mass. Each feasible
latent mass assigns its unobserved remainder to the double-miss cell.
These statements concern population probabilities under specific reads
of an unchanged state. They supply no sampling uncertainty or assumption
that a second read has independent errors.

## Event-weighted coarse-graining

`FEP.FiniteMarkovDynamics.weightedBlockMass` is the unnormalized weighted
predictive mass pushed into a target block.
`weightedBlockMass_forall_laws_iff_rowwise` characterizes exact reduction across
all preparations by rowwise equality, using point masses for necessity and
finite-sum linearity for sufficiency. Fibre-constant weights and lumpable
movement preserve total event evidence and positive-evidence conditional
readouts. `bool_conditional_equal_evidence_differs` exhibits hidden substates
with survival weights 4/5 and 2/5 and identical conditional coarse readouts;
conditional agreement alone does not certify event evidence.

## Categorical Fisher geometry

For any strictly positive law on `Fin d`,
`FEP.GeometricOptimization.categoricalFisherCarrier` constructs the centered
score model and proves its metric and lowering formulas. On zero-sum
tangents the pairing is `Σᵢ uᵢ vᵢ / pᵢ`. For example, at
`p = (1/2, 1/3, 1/6)`, lowering `v = (1, −1, 0)` gives `(2, −3, 0)` and
the Fisher energy is 5.

The existing `replicatorVector` raises covectors. Raising after lowering
recovers the tangent. In reverse order it subtracts the mean fitness under
the law. Fitness vectors give the same tangent exactly when their difference
is constant. The ambient score annihilates the mass vector itself, so
positive definiteness holds on the zero-sum subspace. A zero atom excludes
this interior construction.

## Rigidity under probabilistic refinement

`FEP.GeometricOptimization.Refinement.invariant_iff_scaled_fisher` classifies
continuous positive bilinear forms on zero-sum tangents in every finite
dimension of at least two outcomes. If splitting atoms into disjoint groups
of subatoms preserves the pairing, a single positive multiple of the Fisher
formula works in every dimension. The converse also holds. The proof derives
symmetry on tangents from relabeling at uniform laws, compares rational laws
with a fair bit through a common uniform refinement and approximates positive
real masses by normalized counts. Only the tangent restrictions of the
ambient bilinear representatives enter the theorem.

For example, split the second atom of `(1/3, 2/3)` equally. The vector
`(1, −1)` becomes `(1, −1/2, −1/2)`. Both have Fisher energy `9/2`,
while the squared Euclidean norm drops from 2 to `3/2`. The refinement
must admit a deterministic left inverse and have interior output. Complete
erasure fails the inverse condition.

## Convergence of alternating marginal rescaling

`FEP.VariationalDuality.Sinkhorn.law` starts from a positive finite joint
law. Odd steps set the first marginal and positive even steps set the
second. Each correction preserves positivity and normalization. For every
feasible competitor, its KL divergence to the reference equals its KL
divergence to the current iterate plus the sum of the successive KL costs.

Given a positive scaling with the prescribed marginals,
`Sinkhorn.scaling_minimizes` identifies it as the unique KL projection.
`Sinkhorn.tendsto_tv` proves that both parities converge to it. Relative to
the solution, each row correction computes a weighted arithmetic mean.
The column correction uses harmonic means in the resulting interval.
The rows give a fixed positive weight to a common column, so those intervals
shrink to zero width. This proof does not require a chosen normalization
of the limiting potentials.

A positive diagonal reference with unequal positive target marginals gives
a two-cycle. Every update has positive denominators, yet the two marginals
are incompatible on that support.

## Changing a resource

Edit the canonical resource and its manifest owner where needed. Preserve
module-system imports and public declaration visibility, regenerate through
`_maint_build_formal_modules.py`, then inspect the exact workspace diff.
Changing shared foundations also requires their actual importing consumers,
including resources outside the topic aggregate, to be checked.

Projection freshness, aggregate/orphan compilation, exact-roster native
verification and declaration/axiom auditing answer different questions. The
[required-check inventory](../../../AGENTS.md#required-checks) owns their
commands. The audit selects the primary/evidence closure and maintained formal
theorems; private helpers remain proof dependencies of the declarations that
use them. Source-text coverage totals alone are not native audit evidence.

Follow the [local contract](AGENTS.md) and the
[source-owner evidence policy](../../../AGENTS.md#source-of-truth). Preserve
historical receipts at their original source epoch when a resource changes.

## Factorized GNN payloads

`FEP.GnnFactorized` extends the discrete GNN denotation to documents with one
likelihood for each outcome modality and one transition tensor, prior and habit
for each state factor. `FactorizedPayload.joint` is the `DiscretePayload` on the
products of the state factors, the modalities and the policies, each entry the
product of the components' entries. `FactorizedPayload.Lawful.joint` proves
that lawful components give a joint payload meeting every payload field of
`DiscreteConforms`. The converse is false: two priors with totals `2` and
`1 / 2` have a joint payload that is a law. `FactorizedConforms` adds the
document conditions (well-formedness, declared dimensions, parameterization),
and `twoFactorConforms` proves them for a two-factor Boolean exemplar. The
module builds no `GenerativeModel` from a joint payload and states nothing
about ontology terms.
