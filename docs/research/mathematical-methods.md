# Mathematical methods and the OpenAI mathematics context

Version 1.6.0 makes the catalog's mathematical location inspectable.
The portable `fep_formal.methods` interface joins canonical topic contracts and
authored relations with an explicit interpretive taxonomy. The extended
[manuscript supplement](../manuscript/08b_mathematical_positioning_supplement.md)
develops the mathematics behind that join. The
[source review](../../specs/openai-math-methods/REVIEW.md) records what was inspected
in the pinned [OpenAI mathematics corpus](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a).

That upstream is a collection of research manuscripts and formalization work.
Its useful pattern here is the result family: carrier, hypotheses, principal
claim, companion results, and explicit formalization scope. Shared words such
as free energy, Gaussian, geometry or pressure do not establish a transfer.
The selected comparisons are research affinities with stated differences;
they import no research code or proof authority into this package.

## Locate a result through its contract

| Question | Inspect | Mathematical implication |
| --- | --- | --- |
| What object is the theorem about? | Carrier, codomain, normalization and support | A finite vector, native measure, parameter chart and path law require different transfer arguments. |
| What is actually proved? | Reviewed invariant and qualified declarations | The exact proposition determines scope; a title or import does not. |
| What conditions do the work? | Assumption review and non-vacuity | Positivity, absolute continuity, identifiability, regularity and coercivity cannot be silently removed. |
| How does this relate to another result? | Edge kind and qualified witnesses | Derivation, checked pairing, conceptual association and capability blocker express different relations. |
| What evidence is available? | Origin and evidence boundary | A model projection, numerical probe and native compilation receipt support different claims. |

The taxonomy overlaps: a Bayesian kernel can belong to probability, measure
theory and statistics; Fisher geometry connects probability, differential
geometry and optimization. The domain incidence is a family summary. Every
topic labels its domains as inherited family context and retains its exact
review contract. A union of family features does not certify every member as
a theorem in every listed domain.

## Look up an ontology term

Run `fep-formal methods ontology term-epistemic-value` or open the
[ontology section of the mathematical map](../mathematical-positioning/mathematical-map.html#ontology).
Read the published text alongside the local scope and expand each Lean
declaration to see its assumptions. The reverse lookup
`fep-formal methods ontology FEP.StateResolution.pooled_gap` finds the
term from the statement. The [worked examples](../../specs/ontology-bridge/README.md)
explain why the same report probabilities can give zero or one bit of
information, how a coarser state changes policy selection and when the
forecast fails to minimize conditional generalized free energy.

Try `fep-formal methods ontology Action`. Its GNN label resolves to
`term-action`, outside the selection of 27 terms. The result preserves
that ID and returns no Lean links. Of 64 declared GNN spellings, nine
reach linked terms, eight resolve elsewhere and 47 have no unique match.
`GeneralizedFreeEnergy` is explicitly absent at the pinned revision.

The reviewed selection now also links eight terms without a GNN spelling:
`term-action-planning`, `term-belief-updating`, `term-free-energy`,
`term-outcome`, `term-policy-posterior`, `term-policy-prior`,
`term-policy-selection` and `term-prediction`. That adds 21 distinct Lean
declarations and 29 assignments from existing formal sources; the finite
examples and GNN statuses do not change.

## Trace a change in policy

Open the [two-policy comparison](../mathematical-positioning/mathematical-map.html#policy-comparison)
and give **Mismatch** prior mass 3/4. This policy assigns all recognition
mass to the first state. **Posterior** uses the exact posterior. The
future problem is identical for both policies. Merging two states halves
the odds penalty from 4 to 2, so the optimal mass of Mismatch moves from
3/7 to 3/5. Try 2/3 and 4/5 to see one tie at each resolution.

To inspect the arithmetic, run `fep-formal methods ontology --example partition-mismatch`.
Compare `calculation.costs` with the `partition-posterior` result. Each
cost is the natural logarithm of a positive rational `ratio` divided by
`denominator`. The [eight experiments](../mathematical-positioning/mathematical-map.html#resolution)
share a signed scale in nats. A negative change means the grouped cost
is lower. Expand any case for its exact probabilities and products.

## Find a mathematical result

Start with the quantity you want to compare. For example, a sensor may
preserve KL between **two chosen laws**, preserve Fisher information **at
one parameter**, or simulate another experiment **for every input**.
Each statement needs different evidence. The issue numbers below identify
the [mathematical foundations work](../../specs/mathematical-foundations/README.md)
and its interactive examples. They are independent of catalog topic IDs.

### Read a statement from the checkout

From the repository root in the [prepared environment](../guides/getting-started.md),
pass any qualified name in the first four tables to the public command.

```sh
uv run --locked fep-formal --project-root . methods theorem \
  FEP.DecisionRisk.finiteKL_eq_iff_common_reverse
```

Check `source_origin` is `checkout`. Read `result.statement` together with
`result.namespace_variable_context`. In this example `hpq` requires positive
reference mass at every atom used by the first law. In the conclusion
the same reverse kernel R recovers **both** laws. R can still lose
information about a third law. The [three-atom example](formal-kernel-methods.md#when-a-finite-channel-preserves-information)
exhibits exactly that failure. Follow `result.source_owner` and
`result.source_line` to read the proof, or [inspect several statements in Python](../reference/python/methods.md#read-a-proof-and-its-boundary-case).
This command reads source text. The [validation ladder](formal-kernel-methods.md#validation-ladder)
explains how to check compilation and axioms separately.

### Relative entropy and prediction

| Issue and question | Qualified Lean name | What to check first |
| --- | --- | --- |
| 317 · Can the channel be reversed for this pair? | `FEP.DecisionRisk.finiteKL_eq_iff_common_reverse` | Relative support. The posterior comparison ignores unused outputs. |
| 318 · When is a policy's score zero? | `FEP.EFEPolicy.expectedFreeEnergy_eq_zero_iff_of_relativeSupport` | Preferences cover the predicted outcomes. Only occupied states need deterministic rows. |
| 319 · What did the full transcript teach us? | `FEP.EFEPolicy.history_efe_budget` | A fixed latent state, fresh conditional readings and Bayesian updates at each reachable history. |
| 320 · Which law minimizes KL with fixed moments? | `FEP.VariationalDuality.constrainedKL_projection` | Feasibility and a positive reference. The exponential formula holds on the union of feasible supports. |
| 321 · Can bounded tests recover infinite KL? | `FEP.VariationalDuality.klDiv_eq_iSup_boundedTest` | Each measurable test has its own bound. The supremum uses extended values. |

Compare [finite and extended policy scores](formal-kernel-methods.md#model-derived-active-inference)
with [real attainment versus clipping](formal-kernel-methods.md#measure-level-variational-characterization-of-kl).
A zero after clipping need not witness equality of the original real objective.

### Geometry of a finite family

| Issue and question | Qualified Lean name | What to check first |
| --- | --- | --- |
| 322 · When do two fitness vectors give the same tangent? | `FEP.GeometricOptimization.categorical_replicator_eq_iff` | Every mass is positive. Adding a constant leaves the tangent unchanged. |
| 323 · What fixes the metric across dimensions? | `FEP.GeometricOptimization.Refinement.invariant_iff_scaled_fisher` | Continuous positive tangent forms, interior laws, stochastic refinements with deterministic left inverses. |
| 324 · Does one Fisher equality imply global recovery? | `FEP.ExponentialFamily.ScalarExponentialFamily.fisher_sufficiency` | A positive-base scalar exponential family and a fixed channel. |

Try the [split from two atoms to three](../../src/fep_formal/formal/README.md#rigidity-under-probabilistic-refinement)
and the [quadratic counterexample](formal-kernel-methods.md#when-does-a-channel-preserve-fisher-information).
The first varies the outcome alphabet, the second the statistical family.

### Conditioning, control and prescribed endpoints

| Issue and question | Qualified Lean name | What to check first |
| --- | --- | --- |
| 325 · What does reweighting do to the path law? | `FEP.TemporalInference.WeightedPath.smooth_mass` | Nonnegative weights and a positive global normalizer. The initial law can change. |
| 326 · What if the initial law is fixed? | `FEP.TemporalInference.WeightedPath.unique_optimum` | Positive temperature and competitors supported by the passive path law. |
| 327 · Can both endpoint laws be fixed? | `FEP.TemporalInference.Bridge.bridge_minimum` | A positive reference endpoint table and a coupling with the required scaling. |
| 328 · Do alternating corrections converge? | `FEP.VariationalDuality.Sinkhorn.tendsto_tv` | Positive reference entries and marginals, and a positive scaling with those marginals. |

Use `FEP.TemporalInference.Bridge.scaling_exists` to obtain the scaling
from positive data. [Reconstruct the bridge by hand](support-aware-variational-methods.md#reconstruct-a-bridge-by-hand)
to see what changes when the endpoint masses change.

### Time evolution and reversal

| Issue and question | Qualified Lean name | What to check first |
| --- | --- | --- |
| 329 · Which transitions can occur? | `FEP.ContinuousTimeMarkov.FiniteRateGenerator.transition_pos_iff_reachable` | Positive time. A finite walk may include several jumps. |
| 330 · How fast does KL to equilibrium fall? | `FEP.ContinuousTimeMarkov.FiniteRateGenerator.entropyProfile_hasDerivAt` | Positive current law at a positive time and a positive stationary reference. |
| 331 · Which cost survives at stationarity? | `FEP.PathThermodynamics.entropyProduction_markov_adjoint_split` | Positive kernel and laws. Start the reverse experiment at the actual endpoint. |
| 332 · Can the small-time rate diverge? | `FEPComposed.sampledProduction_tendsto_atTop` | Strong connectivity, a positive starting law and a positive jump with no direct reverse rate. |

In a directed cycle, a reverse **transition** can occur by two jumps even
when the reverse **rate** is zero. This distinguishes
[reachability](formal-kernel-methods.md#from-generator-edges-to-transition-support)
from [finite entropy production per unit time](formal-kernel-methods.md#what-finer-sampling-reveals-about-irreversibility).

### Comparing experiments and choosing readings

These five results live in the [finite decision project](../../specs/finite-map-information/README.md#proofs-and-executable-checks).
Open the linked source for each declaration. The package's `methods theorem`
index covers the catalog and its maintained formal resources. The decision
project has its own native checker.

| Issue and question | Lean source and declaration | What to check first |
| --- | --- | --- |
| 333 · How do simulation errors compose? | [`deficiency_triangle`](../../specs/finite-map-information/MathlibDeficiencyMinimum.lean) | Keep source and target in order. Upper bounds compose by addition. |
| 334 · Can a reward certify the best possible error? | [`payoff_duality`](../../specs/finite-map-information/MathlibDeficiencyDuality.lean) | Check the sum of row ranges before normalizing a payoff gap. |
| 335 · Which risk gap witnesses that error? | [`native_randomization_value`](../../specs/finite-map-information/MathlibRandomization.lean) | Optimize over priors and losses in the unit interval. |
| 336 · What is a contingent purchase worth? | [`GroupTarget.adaptivity_gap`](../../specs/finite-map-information/MathlibReadingHorizon.lean) | Include the price on every branch where a reading is purchased. |
| 337 · Can one prior determine the order? | [`posterior_comparison`](../../specs/finite-map-information/MathlibPosteriorOrder.lean) | The prior covers every truth and the comparison uses every convex posterior test. |

Run the [exact sensor comparison](../reference/python/methods.md#compare-two-equally-informative-sensors)
without a compiler. For native evidence use the full checker below after
the [pinned workspace setup](lean4.md#lock-preserving-setup). The shorter
`--finite` mode skips these five results.

```sh
uv run --locked python specs/finite-map-information/check_mathlib_bridge.py
```

## Portable API and CLI

The default reads generated YAML resources and canonical Lean resources in the
installed distribution. It does not require a checkout:

```python
from fep_formal.methods import (
    build_mathematical_positioning,
    inspect_topic,
    positioning_neighbors,
    evaluate_boundary_probes,
    analyze_topic,
    inspect_theorem,
    cross_corpus_embedding,
)

model = build_mathematical_positioning()
topic = inspect_topic(model, "fep-001")
neighbors = positioning_neighbors(model, "core-information-geometry", limit=5)
probes = evaluate_boundary_probes()
analysis = analyze_topic(model, "fep-001")
statement = inspect_theorem(model, topic["primary_theorem_qualified"])
embedding = cross_corpus_embedding(model)
```

```bash
fep-formal methods inspect --topic fep-001
fep-formal methods inspect --family core-information-geometry
fep-formal methods neighbors core-information-geometry --limit 5
fep-formal methods probe
fep-formal methods analyze fep-001
fep-formal methods theorem fep_fep001.FEP001.fep001_variationalUpperBound_eq_iff
fep-formal methods embedding
fep-formal methods export --output-root ./mathematical-methods
fep-formal methods check --output-root ./mathematical-methods
```

Select current canonical checkout inputs explicitly:

```bash
uv run fep-formal --project-root . methods inspect --topic fep-001
uv run fep-formal --project-root . methods export --output-root docs/mathematical-positioning
uv run fep-formal --project-root . methods check --output-root docs/mathematical-positioning
uv run python specs/openai-math-methods/generate_package_methods.py --check
```

`check` is a non-mutating exact-byte comparison. An installed model describes
its installed resource set; a checkout model describes the selected live
owners. Source hashes identify that projection's inputs and do not establish
continuous custody, native compilation or a current scientific study.
The resource generator copies the maintained metadata, semantic review,
relations and taxonomy byte-identically. It does not author those contracts.

Family neighbors use binary domain features and an explicit Jaccard
score. The representation is an editorial search aid with equal feature
weights. It is neither a learned embedding nor a proof dependency, metric on
the underlying stochastic models, categorical equivalence or scientific
similarity claim.

## Reusable finite variational methods

The development checkout's four public helpers evaluate arbitrary finite laws and potentials without
loading the positioning model or invoking a compiler:

```python
import math
from fep_formal.methods import (
    finite_expectation,
    log_partition,
    exponential_tilt,
    gibbs_duality_diagnostics,
)

reference = (0.5, 0.5, 0.0)
potential = (0.0, math.log(3.0), 7.0)
optimizer = exponential_tilt(reference, potential)  # approximately (0.25, 0.75, 0)
value = log_partition(reference, potential)  # approximately log(2)
expected = finite_expectation(reference, potential)
report = gibbs_duality_diagnostics(reference, reference, potential)
```

```bash
fep-formal methods gibbs \
  --candidate '[0.5, 0.5, 0.0]' \
  --reference '[0.5, 0.5, 0.0]' \
  --potential '[0.0, 1.0986122886681098, 7.0]'
```

The CLI returns the usual JSON envelope with `source_origin: numerical-input`.
It accepts no proof or scientific disposition flag. Candidate input is required;
malformed JSON and domain/range errors produce a JSON error and exit 1. Missing
required arguments retain argparse's exit 2.

| Helper | Meaning | Numerical contract |
| --- | --- | --- |
| `finite_expectation(law, potential)` | Sum of supplied mass times potential | Exact accumulation of binary rational products, followed by one float rounding; preserves subnormal sums and severe cancellation. |
| `log_partition(reference, potential)` | Log of the reference-weighted exponential sum | Center on positive reference support before adding log masses, then use a second log-sum-exp center. |
| `exponential_tilt(reference, potential)` | Normalized reference-weighted Gibbs law | Preserve true zero reference atoms; a very small positive output can round to zero. |
| `gibbs_duality_diagnostics(candidate, reference, potential)` | Compare log partition minus the DV objective with KL to the mathematical tilt | Explicitly normalize accepted input laws; use centered 700-digit arithmetic and analytic log weights for the KL comparison. |

Inputs must be equal-length, nonempty sequences of finite real numbers.
Laws must be nonnegative and sum to one within `1e-12`. The check uses the
exact sum of the accepted binary masses. Booleans and numeric strings are
rejected. The scalar helpers use accepted masses literally. Diagnostics
normalize by those exact sums and expose `input_mass_sums`,
`input_mass_residuals` and `normalization_convention`. This prevents a
tolerated mass residual from becoming a large artificial gap under a large
constant potential shift. The residual is calculated before rounding the
sum for display. A displayed sum of one can therefore have a nonzero
residual.

The two scalar KL helpers also use the supplied masses. `extended_kl(p, q)`
sums `pᵢ log(pᵢ/qᵢ)` over positive candidate masses and returns infinity when
a positive candidate mass falls on a reference zero. `finite_kl_totalized`
sums `pᵢ log(pᵢ/qᵢ) - pᵢ + qᵢ` over positive reference masses, taking the
logarithmic term as zero at a candidate zero. Near equal masses, a power
series evaluates this quadratic difference directly. Both helpers scale the
terms by an exact power of two before summation so that tiny terms can
contribute to the result. The extended form also accounts for any difference
in the supplied total masses and uses higher precision if that correction
nearly cancels the divergence. For example, comparing `(0.5, 0.5)` with
`(0.5 - δ, 0.5 + δ)` at `δ = 2**-52` yields a divergence of about
`9.86e-32` under either convention. The first-order terms cancel exactly in
the mathematical expression `-0.5 log(1 - 4δ²)`.

`reference_zero_indices` records true support zeros.
`candidate_outside_reference_indices` identifies an extended-KL support failure;
the report uses `"infinity"` for KL and the duality gap, `"-infinity"` for the
DV objective, and `null` identity comparisons. `tilt_underflow_indices` instead
records positive reference atoms whose computed optimizer mass rounds to zero.
For example, reference and candidate `(0.5, 0.5)` with potential `(0, -1000)`
have a finite gap of approximately `500 - log(2)`, even though the returned
optimizer is `(1, 0)`. Computing KL against that rounded optimizer would lose
the distinction. The private 700-digit context also retains tiny mass tails
beside a mass of one, where 80-digit addition would erase representable log
partitions and KL values. It does not inherit the caller's Decimal settings.

The report includes the expected potential, centered quantities, DV objective,
both gap evaluations, identity residual and a float roundoff allowance. Finite
reported values outside binary64 range raise `BoundaryProbeError`; an
unrepresentable intermediate potential difference alone does not cause failure
when its weighted result is representable. A small residual checks arithmetic
consistency, not an interval-certified bound or Lean proof. Exact theorem
premises and signed-precision optimization are described in the
[formal extension guide](support-aware-variational-methods.md).

## Lean statements and natural-language analysis

`analyze` joins the exact Lean declaration with its maintained invariant,
assumption review, non-vacuity record and semantic disposition. `theorem`
selects a qualified declaration rather than matching its name loosely. The
analysis separates binders, explicit premises and conclusions, and distinguishes
primary witnesses from supporting declarations and authored relation witnesses.
Its prose comes from reviewed owners. This source-grounded analysis is not a
certified translation of Lean into natural language or a new semantic review.

Statement extraction preserves original source slices and uses a conservative
supported grammar. It keeps top-level simple `let`/`letI` bindings in the result,
distinguishes anonymous function clauses from equation-style proofs, and stops
before structure-style `where` proofs. The public query inventory keeps its
existing simple ASCII identifiers; unsupported name suffixes never alias a
shorter name. Unsupported unparenthesized tactic/match result expressions and
multiline non-public modifiers fail explicitly rather than yielding an
incomplete proposition. This is source-text analysis, not a general Lean parser
or elaboration. The retained Issue #211 correction fixture seals all 2,286
existing public statement hashes, including 27 reviewed extraction corrections;
it does not prevent independently reviewed new declarations.

The interpretation protocol in Supplement A first fixes the carrier and
codomain, then checks normalization, support, quantifier order and equality
conditions, and finally tests the proposed prose against the exact conclusion.
Totalized real expressions and extended nonnegative expressions need separate
readings; almost-everywhere kernel identities cannot become pointwise claims.
Dependency roles help the reader locate evidence but do not establish that an
import was used by a particular proof.

## Four different embeddings

| Map | What it preserves | What still needs proof |
| --- | --- | --- |
| Finite law to weighted Dirac measure | Finite integrals and events on the specified embedding | Native functional agreement needs support, measurability and codomain conditions. |
| Parameter to probability law | A chosen statistical family | Injectivity and full differential rank; redundant parameters can make Fisher singular. |
| Full state or path to an observation | A pushforward law | Identification of hidden states or constitutive quantities; process reduction also needs kernel compatibility. |
| Result contract to corpus features | Chosen textual and binary coordinates | Every mathematical or semantic association beyond those coordinates. |

The finite simplex is compact in its Euclidean topology. Smooth Fisher
geometry normally uses its positive interior and tangent vectors summing to
zero. Weak convergence of laws does not by itself give KL convergence, and
compact finite-channel optimization does not by itself give infinite-dimensional
existence or strong duality. The supplement derives these distinctions and
provides exact countermodels.

## Numerical panels and scope

The export retains the original seven logical explorer views and adds
cross-corpus coordinates, feature inspection and Lean contract analysis. It
has 19 files, including thirteen SVGs. The [portable exchange and trace](../../specs/ontology-bridge/portable.md)
carry the ontology vocabulary, example inputs and selected statements.
An independent trace digest identifies the pair. See the [recognition
intervals](../../specs/ontology-bridge/recognition.md) for a worked
comparison after optimizing the two models independently.
The combined relation overview supports interactive inspection; three separate
relation matrices give readable print layers. The manuscript cites twelve
figures and the renderer preserves the complete companion asset closure.

Support-loss examples compare convergence of finite laws with extended KL and
the repository's explicitly totalized finite functional. Fisher examples
contrast law-coordinate tangents with a redundant parameter null direction.
The OU panel has identical observed laws despite distinct full laws at every
finite time; both full laws approach the same stationary limit. A separate
scalar-descent probe retains different hidden coordinates and distinct limits.
A binary decision example shows how changing preference alignment
changes agreement with risk minimization. Every panel declares its formula,
carrier and boundary; accessible data tables preserve the underlying numbers.
The four fixed publication grids use exact rational indices and coefficients.
Pi-dependent angles and logarithmic epsilon values are evaluated in an
explicit 80-digit Decimal context with bounded trigonometric series. Half-even
display quantization uses 24 decimal places before JSON serialization. The shared model
records the series remainder criteria and reconstruction factors. Exhaustion
fails closed. This reproducible display producer leaves arbitrary-input probe
contracts and the arithmetic tolerance unchanged; freshness compares exact
bytes, and the method does not provide interval-certified numerical proof.

These probes make failed transfers intelligible. They do not estimate a
population parameter, validate a biological model, or replace a qualified
Lean theorem. A future proof or experiment must specify its own carrier,
assumptions, countermodels and acceptance protocol.

The cross-corpus panel places the 22 FEP family summaries and 12 selected
OpenAI result records in common, authored binary coordinates. Domain, carrier
and condition features are positive assignments; absence means unassigned.
The source records retain exact upstream paths, hashes and the immutable
commit. Family features describe the union of selected owned statement
contexts, so a plotted family is not a single theorem with their conjunction.

Classical multidimensional scaling projects Euclidean distances between those
vectors. The full feature table, distances, eigenvalues and projection stress
remain inspectable. A close point is a comparison prompt: no mathematical
embedding between the underlying state spaces, transfer theorem, learned
language representation or equivalence is established by its coordinates.
Repeated eigenvalues can make axes ambiguous even when distances are stable;
the method reports that limitation. The canonical computation uses a private
80-digit Decimal context, a fixed Jacobi pivot rule and an explicit residual
gate. Derived values use 24-place half-even rounding; binary vectors and integer
squared distances retain their exact values. This avoids platform-specific
LAPACK output in freshness checks. The plot uses equal pixel units on both axes.
Supplement A derives the method and works through the actual statements and
the additional assumptions each proposed transfer would need.

## Maintenance and release

The [integration contract](../../specs/openai-math-methods/INTEGRATION.md) records
owners and acceptance cases. Package methods and renderer changes participate
in the versioned source-owner roster; adding owners requires a coordinated
refresh. Acquire native evidence after the final source edits and render the
manuscript from that accepted source. The separate
[release gate](../publication/release.md) establishes version publication on an exact hosted
commit, while the [open backlog](../../TODO.md) retains scientific and operational
lanes that this mathematical integration does not close.

The [local validation record](../../specs/openai-math-methods/VALIDATION.md)
separates package, native, publication and scientific evidence. Installed-wheel
methods checks passed locally on Python 3.10 through 3.14. The existing
12-cell distribution job also runs that supplemental check on its selected
interpreter. Release acceptance requires its successful results on the exact
release commit; consult the linked GitHub release and workflow evidence for
that commit. The validator itself remains Python 3.14.
