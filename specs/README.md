# Spec directories

`specs/done/` holds closed spec work. Each subdirectory is a historical
record: its README, acceptance artifacts, and captured assets describe what
was verified at acceptance time and stay as they were accepted. Editing a
closed spec's evidence values is prohibited; historical receipts are
annotated, never rewritten.

## Reading specifications

Use the [active campaign](comprehensive-next-steps/README.md) for the current
implementation order and [open backlog](../TODO.md) for delivery status. A
slice README can retain its original design, recorded acceptance or failed
attempt even when its directory is outside `done/`. Read its dated status,
source bindings and report before treating a statement as current execution.
Current project naming is FEP_Formal; historical `fep_lean` names and foreign
integration paths remain valid identities for their recorded epochs.

Maintained operational guidance belongs to the [repository contract](../AGENTS.md)
and [documentation index](../docs/README.md). Receipt-bound captures, frozen
study material and generated integration outputs retain their owner contracts;
refreshing the landing page does not authorize altering them.

[`gnn-runner-execution`](gnn-runner-execution/README.md) retains two actual
generated-runner invocations on a named historical source pair, separately
reviewed synthetic refusal controls and a maintained offline validator. Its T=1
Gaussian update does not exercise OU prediction or dynamics, and its historical
source bindings do not establish current-source execution.

[Scalar filtering](ou-filter/README.md) exercises prediction after the first
observation. It pairs a Lean contraction and perturbation proof with four
six-observation examples, direct Gaussian conditioning and a reference
observer that omits motion. The study checks the local variance residuals
on those records independently of the historical Q7 evidence.

[When do two filters choose the same action?](filter-actions/README.md)
bounds belief differences along observed time series and certifies greedy
actions under feedback. A [three-state experiment](filter-actions/lab.html)
shows why rare readings can preserve disagreement even as average regret falls.
The study covers [irregular Gaussian observations](filter-actions/gaussian-actions.md),
[multistep expected free energy](filter-actions/information-planning.md)
and [optimal stopping](filter-actions/acquisition.md). Try the
[sequential sensing experiment](filter-actions/sensing.html) to see why a
second chance to read can change the first decision.

[Carried portfolios](../docs/research/portfolio-control.md) extend the
sensor model to a shared book with permanent impact. [Try two rates and
one lag](filter-actions/portfolio.html) and compare the
[historical scores](filter-actions/examples/PortfolioPanel.lean).

[Market control](../docs/research/market-control.md) adds a proportional
fee, a signed position, and a report receiver. [Compare sensing policies](filter-actions/market.html)
or [replay a signed tape](filter-actions/signed_reports.py) with ephemeral keys.

[Continuous belief control](../docs/research/belief-control.md) treats
a nonlinear actuator, average cost and simultaneous vector prediction.
[Follow a hidden bit](filter-actions/belief.html) through the filter and
compare alternative controls.

[Multivariate inference and control](../docs/research/active-series.md)
connects correlated observations to vector predictions and continuous
interventions. The [discounted experiment](filter-actions/discounted.html)
compares one decision with replanning over an infinite horizon.

[Robust policy margins](robust-policy-margins/README.md) gives the exact
minimum expected loss gap throughout a total variation ball. A Lean proof
and an [interactive example](robust-policy-margins/lab.html) show why two
beliefs with the same initial gap can reach a tie at different radii. The [one-step EFE extension](robust-policy-margins/README.md#when-information-gain-changes)
accounts for the change in predictive information with an explicit KL remainder.

[Probability columns](column-correction/README.md) proves the smallest
possible maximum entry change that restores unit mass while preserving
specified zeros. Two sums decide whether a proposed tolerance is feasible.

[Choice and conditioning](choice-conditioning/README.md) bounds the effect
of observing a choice on the expected score. A binary example proves that
a payoff can win strictly between two ties while losing at both endpoints.

[Factor order](gnn-factor-order/README.md) checks likelihood axes by label.
The two-factor example shows how a table can keep its dimensions while
losing a state coordinate or changing an entry.

## Finding current code from a historical specification

The closed catalog specifications use the former `src/fep_lean` paths. Their
original bytes are part of a [recorded benchmark](lean-family-shards/evidence/fep-family-shards-sharded-public-witness-benchmark.json).
Use this map to navigate the current tree.

| Historical reference | Current source |
| --- | --- |
| Topic registry and manifest | [Registry](../src/fep_formal/catalogue/registry.py) and [formal manifest](../src/fep_formal/formal/manifest.py) |
| Lean sources and numerical checks | [Lean source](../src/fep_formal/lean_source.py) and [numerical witnesses](../src/fep_formal/verification/numerical_witnesses.py) |
| Catalog presentation and release bundle | [Presentation](../src/fep_formal/output/formalism_presentation.py) and [release package](../src/fep_formal/output/release_bundle/README.md) |
| Horizon 2 design and scope | [Smooth and stochastic lifting](../docs/design/fep-research-program/horizon-2-smooth-stochastic.md) and [research contract](../docs/design/fep-research-program/research-contract.md) |
| Adjacent research stages | [Finite synthesis](done/horizon-1-finite-synthesis/README.md) and [reference study](h3-reference-study/README.md) |

## Acceptance-artifact conventions

[`comprehensive-next-steps`](comprehensive-next-steps/README.md) owns the active
minor, medium and major continuation graph. Its package matrix records exact
go/no-go clauses and preserves the distinct capture, source, proof and H3
acceptance planes. Planning and feasibility reviews are not execution receipts.

[`ontology-bridge`](ontology-bridge/README.md) links selected v5 ontology
terms to finite Lean statements. Its producer-owned fixture, independent
exact arithmetic replay and native imported controls cover different checks.

[`openai-math-methods`](openai-math-methods/README.md) is an active, slice-local
research analysis module. It owns a pinned upstream source review, authored
mathematical family context, deterministic canonical contract projections,
and numerical boundary diagnostics. Its artifacts are analysis evidence;
native or scientific acceptance remains separate.

[`support-aware-variational-methods`](support-aware-variational-methods/README.md)
extends existing Gibbs and finite-path proof owners alongside reusable numerical
methods. Its work-package matrix keeps native, numerical, publication and
scientific evidence separate.

[Mathematical foundations](mathematical-foundations/README.md) links each
proposed proof to its Lean owner, first lemma and mathematical controls.
The [open backlog](../TODO.md) records prerequisites and priorities.

[Theorem foundations](../docs/development/theorem-foundations.md) explains
how Lean reports the axioms behind each proof and what can be executed.
The [certified controller](theorem-foundations/ExactControl.lean) uses the
finite minimizer twice to select a first action and a response to each
possible report.

[Finite decision theory](finite-map-information/README.md) compares minimum
loss with full, grouped, randomized or erased observations. The Lean modules
characterize equality for deterministic groups and rational channels. An
[interactive example](finite-map-information/grouped-decision.html) computes
how much each partition reveals under two loss matrices. A second
[explorer](finite-map-information/relay-risk.html) traces exact classification
error through repeated independent binary relays. The same guide covers
[paid observations](finite-map-information/README.md#when-is-another-reading-worth-buying)
and [exact or interval certificate replay](finite-map-information/README.md#replay-a-serialized-certificate-in-lean).

Future spec acceptance artifacts MUST use bundle-backed durable copies and/or
the `local_gitignored_path` field naming. Pointing a curated spec asset at a
mutable gitignored `output/` path as if its current content were the accepted
evidence is prohibited. Three styles have been observed in existing specs;
follow them or the sibling conventions when writing new ones:

- [`formalism-catalogue-120`](done/formalism-catalogue-120/) — path-style
  raw-XML pointers. Its [acceptance receipt](done/formalism-catalogue-120/assets/acceptance.json)
  pins `pytest.xml`/`coverage.xml` digests alongside committed copies in
  `assets/`, and its native/audit receipt pointers to gitignored `output/`
  content are annotated historical and digest-pinned only.
- [`active-inference-formal-depth`](done/active-inference-formal-depth/) —
  [`acceptance-evidence.json`](done/active-inference-formal-depth/acceptance-evidence.json)
  uses `local_gitignored_path` fields: the gitignored `output/` content is
  gone, and the JSON is a closure snapshot recording schema versions,
  identities, and SHA-256 digests, not the receipts themselves.
- [`formalism-catalogue-155`](done/formalism-catalogue-155/) — no local
  acceptance file. Its README states evidence boundaries and points to the
  validated release bundle, where the durable published copies of the
  gitignored generation outputs live.

Raw runner XML (`pytest.xml`, `coverage.xml`) belongs in the validated release
bundle, not curated spec assets. The `formalism-catalogue-120` copies are
historical and stay as-is; new specs should not add more of them.

## When pointed content is gitignored or gone

A receipt path under `output/` is a historical pointer, not a live file
reference. When the pointed content is no longer present, keep the SHA-256
digests and record the artifact's digest-only identity (run id, digests,
schema versions) — as `active-inference-formal-depth` does — and annotate the
pointer as historical rather than deleting it or claiming the content is
current.
