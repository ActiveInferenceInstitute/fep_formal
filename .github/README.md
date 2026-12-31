<!-- Generated from ../README.md by ../docs/check_links.py; edit the root README.md and regenerate. -->

# FEP_Formal

**Formal methods for the Free Energy Principle and Active Inference.**

[![CI](https://github.com/ActiveInferenceInstitute/fep_formal/actions/workflows/ci.yml/badge.svg)](https://github.com/ActiveInferenceInstitute/fep_formal/actions/workflows/ci.yml)
[![License: CC BY 4.0](https://img.shields.io/badge/License-CC_BY_4.0-lightgrey.svg)](../LICENSE)

FEP_Formal is a standalone catalog of 168 Free Energy Principle, Active
Inference, Bayesian Mechanics, Information Geometry, and Thermodynamics topics.
Its roster spans 22 reviewed families in five
areas. Each topic connects an invariant, explicit assumptions, a canonical Lean
4 theorem body and typeset signatures. The catalog is a versioned research
interface, not an exhaustive census of the FEP literature.

The project is **FEP_Formal**, the repository and Python import namespace are
`fep_formal`, and the distribution and command are `fep-formal`.
The previous `fep_lean` imports, `fep-lean` command, and public `FEP_LEAN_`
environment variables are deprecated compatibility aliases. New work uses the
canonical names; see the [migration guide](../docs/development/identity-migration.md).

Lean checks exact statements under their stated assumptions. A successful
compile does not establish that a theorem captures an entire scientific
concept or that a model is empirically valid. Semantic review, numerical
witnesses and execution receipts make those boundaries inspectable.

## Which free energy is being evaluated?

| Question | Functional | What to check in the source |
| --- | --- | --- |
| How well does a belief explain an observation? | [Variational free energy](../docs/manuscript/04a_framework_fep.md) | Hold the observation fixed. Check the support assumptions and the difference between an inequality and its equality case. |
| How should we compare candidate policies? | [Expected free energy](../docs/manuscript/04b_framework_active_inference.md) | Identify the predictive law, preference convention, horizon and sign of the score. |
| Which future beliefs are varied? | [Generalized free energy](../docs/manuscript/02b_background.md) | Identify the candidate future law and the terms included in the objective before comparing it with a policy score. |

For a worked finite case, follow the [finite kernel](../docs/manuscript/04g_finite_active_inference_kernel.md)
from the probability laws to the evidence bound. The different objectives
can share notation and still have different arguments.

## Explore the project

| Start here | What it provides |
| --- | --- |
| [Documentation map](../docs/README.md) | Operator guides, reference, development, integrations, research, publication and reviews |
| [Formalism coverage](../docs/formalism-coverage.md) | Generated topic, declaration, maturity and relationship inventory |
| [Formalism atlas](../docs/formalism-atlas.html) | Offline interactive exploration of the same reviewed graph; download and open the HTML locally |
| [Research workbench](../specs/mathematical-foundations/research-workbench.html) | Download and open offline to reverse a policy choice, design a sensor, vary the time horizon and search the Lean proofs. Start with the [worked example](../specs/mathematical-foundations/workbench/README.md). |
| [Interactive finite experiments](../specs/mathematical-foundations/README.md#six-experiments) | Download one offline lab, vary the assumptions and print a six-page companion to the paper |
| [Carried portfolios and market impact](../docs/research/portfolio-control.md) | [Compare two rates and trade two synthetic assets](../specs/filter-actions/portfolio.html) or [check the exact held-out scores](../specs/filter-actions/examples/PortfolioPanel.lean) |
| [Market fees and active sensing](../docs/research/market-control.md) | [Explore the fee boundary](../specs/filter-actions/market.html) and [replay two signed reports](../specs/filter-actions/signed_reports.py) |
| [Continuous belief and average cost](../docs/research/belief-control.md) | [Steer a hidden bit](../specs/filter-actions/belief.html) and see when a vector forecast changes the best control |
| [Time series and control](../docs/research/active-series.md) | Update correlated readings, price continuous actions and [explore the infinite horizon offline](../specs/filter-actions/discounted.html) |
| [Ontology and GNN labels](../specs/ontology-gnn/README.md) | Follow `A=LikelihoodMatrix` to exact Lean statements and compare the two vocabulary revisions |
| [Growing the formal library](../docs/development/modular-growth.md) | Find the module behind a topic and see which consumers depend on a change |
| [Mathematical methods](../docs/research/mathematical-methods.md) | Python methods, source-grounded theorem analysis and the positioning explorer |
| [Resolution and control](../specs/ontology-gnn/control.md) | Bound the long-run cost of choosing actions with a grouped state forecast |
| [Active Inference Ontology](../specs/ontology-bridge/README.md) | Look up a published term, read the Lean assumptions and replay eight finite examples |
| [GNN interoperability](../docs/design/gnn-bridge/README.md#source-pin-and-conformance-job) | Current source pins, conformance checks and native proof scope |
| [Manuscript sources](../docs/manuscript/README.md) | Authored chapters and bibliographic inputs |
| [Publication](../docs/publication/README.md) | Rendering and release procedures, qualification and archived artifacts |
| [Accepted source checkpoints](../ISA.md#current-assessment) | Exact commits and the evidence supporting their scoped acceptance |
| [Open backlog](../TODO.md) | Linked Issues with dependencies and concrete closure probes |

## First run

Use a source checkout for operator commands. Python 3.14 is the accepted
validator environment; `.python-version` and `pyproject.toml` own the runtime
and dependency policy. The project pins [uv](https://docs.astral.sh/uv/)
`0.13.7`; use that version, including through `uvx uv==0.13.7` when necessary.

```bash
git clone https://github.com/ActiveInferenceInstitute/fep_formal.git
cd fep_formal
uv sync --locked --extra dev
uv run fep-formal catalogue
```

This offline command validates the catalog and creates deterministic figures,
manuscript inputs and a report. It records **zero verified topics** and does
not call Hermes or compile Lean. Open `index.md` in the printed `run_dir` to
see the stages and topic counts. To read the
assumptions and exact Lean statement behind the first topic, follow
[Read one formalism](../docs/guides/getting-started.md#read-one-formalism).
The [native Lean workflow](../docs/guides/getting-started.md#native-lean-tier)
compiles the selected theorem.

The development workspace pins Lean/Mathlib **v4.37.1**. The
[Lean guide](../docs/research/lean4.md) explains setup, compilation, diagnostics and deliberate
toolchain upgrades. Retained release and research receipts keep the toolchains
they actually verified.

### Follow a claim to its assumptions

After the first run, inspect the variational bound.

```bash
uv run --locked fep-formal --project-root . methods inspect --topic fep-001
```

In the returned JSON, read `result.semantic_review.invariant` alongside
`result.semantic_review.assumption_review`. The nonnegative remainder gives
the inequality. The equality characterization needs additional finiteness
conditions. Use `result.body_source` and `result.primary_theorem_qualified`
to find the precise statement, then use the [native Lean tier](../docs/guides/getting-started.md#native-lean-tier)
when you need compiler evidence.

## Quick start

Choose the interface that matches the work:

- **Explore without a model provider:** begin with the offline catalog above,
  the [atlas](../docs/formalism-atlas.html) and the
  [numerical dashboard guide](../docs/research/formal-kernel-methods.md).
- **Use the Python API:** start with the [API guide](../docs/reference/api.md). Installed
  wheels support packaged catalog resources and `fep-formal --help`; substantive
  operator commands require the checkout's configuration, Lean workspace and
  manuscript assets.
- **Compile the canonical Lean statements:** follow the native setup and
  `verify` workflow in [getting started](../docs/guides/getting-started.md). A
  publication-grade claim requires its validated, source-bound native receipt.
- **Run configured model-assisted verification:** follow the
  [pipeline guide](../docs/development/pipeline.md) and [configuration reference](../docs/reference/configuration.md).
  Full mode requires Hermes, a writable SQLite session-state directory, the
  pinned Lean environment and the required credentials. Failed capabilities or
  topics prevent a successful report.
- **Audit GNN numerical semantics:** follow the
  [source-bound semantic audit guide](../src/fep_formal/bridge/README.md#independent-semantic-audit).
  It checks a retained receipt against independent finite/Gaussian calculations;
  actual execution and native proof require separate evidence.
- **Trace an ontology term to a result.** Run `fep-formal methods ontology term-epistemic-value`
  or search the [offline map](../docs/mathematical-positioning/mathematical-map.html#ontology).
  Run `fep-formal methods ontology --example partition-mismatch` to see
  the exact probabilities, then [vary the prior](../docs/mathematical-positioning/mathematical-map.html#policy-comparison)
  to find when grouping changes the most probable policy.
  Use the [portable reader](../specs/ontology-bridge/portable.md) for an exact
  lookup with Python alone, or [locate both ties](../specs/ontology-bridge/recognition.md#which-parameters-change-the-choice)
  as recognition moves away from the posterior.
  See [when grouping hidden states changes a choice](../specs/ontology-bridge/README.md#protect-a-policy-choice),
  [how optimizing future beliefs can change the most probable policy](../specs/ontology-bridge/README.md#infer-the-policy-law)
  and [how to replay the calculations](../specs/ontology-bridge/README.md#reproduce-the-checks).
- **Inspect mathematical methods:** use the [methods guide](../docs/research/mathematical-methods.md),
  including stable finite expectations, log partitions, exponential tilts and
  Gibbs diagnostics. Numerical agreement is explanatory evidence.
- **Calculate the value of an observation.** Compare the best action with an
  exact row, a group label, or a noisy signal. Trace a ten-case table from
  fixed-action loss to rowwise optimal risk. Reconstruct the same joint law
  by drawing the truth first, including a class with no observations. Use
  `methods find-garbling` to find a simulation between two sensors or a
  decision problem that certifies why the simulation is impossible. Use
  `methods channel-deficiency` to measure the smallest achievable error.
  Replay exact or partial bounds in Lean. For observations with a price,
  compare the cost of stopping now with buying another reading only after a blank.
  [Finite decision guide](../specs/finite-map-information/README.md) · [Bounded search](../specs/finite-map-information/README.md#what-can-a-stopped-search-certify) · [Paid-reading explorer](../specs/finite-map-information/paid-readings.html)

From outside the checkout, place `--project-root /path/to/fep_formal` before the
subcommand. [The command quick reference](../docs/guides/quickref.md) and
`uv run fep-formal --help` describe the available workflows.

## Try a calculation from the paper

A sensor reports a fair bit or returns a blank, each with probability 1/2.
Three independent attempts leave the bit unknown only one time in eight.
Three copies of the same report leave it unknown half the time. Both
experiments produce three reports. What matters is how often a report
changes the posterior.

[![Information about a fair bit rises to 7/8 bit after three fresh attempts and stays at 1/2 bit with copies.](../specs/mathematical-foundations/information.svg)](../specs/mathematical-foundations/README.md#six-experiments)

Download the [offline lab](../specs/mathematical-foundations/finite-lab.html)
and open it in a browser. Change the blank probability, choose a sensor
after a free observation, split a probability mass, fit two endpoint laws
or reverse a stationary chain. In the sixth experiment, two observers
agree on the actions and disagree on the probabilities. Only 18.2% of the
default path divergence is visible in their reports. The
[feedback derivation](../specs/mathematical-foundations/feedback.md) accounts for
the remainder and explains when a hard preference admits any finite-cost
policy. Follow the
[hand calculations](../docs/research/formal-kernel-methods.md#reproduce-a-result)
to the [manuscript passages](../docs/manuscript/README.md#read-the-mathematical-argument)
and [Lean declarations](../docs/research/mathematical-methods.md#find-a-mathematical-result).

## Formal depth

The maintained catalog spans 168 topics. Its reusable formal kernel connects
finite probability, Bayesian inversion, variational free energy,
expected-free-energy decompositions, controlled inference, finite Markov paths,
information geometry and thermodynamic identities. Continuous constructions
include explicit Gaussian, filtering and semigroup interfaces with stated
support, regularity and carrier assumptions. The
[support-aware variational guide](../docs/research/support-aware-variational-methods.md)
explains the sparse-prior and finite-path extensions.

The [mathematical proof guide](../specs/mathematical-foundations/README.md)
connects Bayesian recovery, Fisher geometry, path control and comparisons
of experiments. Follow an exact example through each layer. Repeating a
perfect bit observation gives zero additional information. A stationary
biased cycle still produces positive path entropy. A finite Schrödinger
bridge changes endpoint probabilities while preserving conditional paths.
The [kernel methods](../docs/research/formal-kernel-methods.md) explain the
support conditions and counterexamples.

The [active inference guide](../docs/research/active-series.md) connects
multivariate filtering to vector decisions and discounted replanning.
The [Lean examples](../specs/filter-actions/examples/ActiveSeries.lean)
import the public aggregate. The [Gaussian example](../specs/filter-actions/gaussian-series.md)
works out how much a present observation improves a future forecast.

The [continuous belief model](../docs/research/belief-control.md) uses every
probability law on a finite hidden state space. A nonlinear actuator and a
noisy sensor give an exact example where one command is best at every
finite horizon, yet changing the first command can leave the long-run
average unchanged. With a vector forecast there is [one cutoff price](../specs/filter-actions/integration/PriceCutoff.lean)
between 0.834 and 0.848. Above that price a different actuator policy wins.

In the [synthetic market](../docs/research/market-control.md), a fee changes
how much future information is worth. As the fee approaches one half
from below, the optimality threshold for the original actuator tends
to 8/9. At one half it jumps to 16/9. The [Lean proof](../specs/filter-actions/integration/MarketFrontier.lean)
also shows the optimal average cost stays continuous in the fee.

With [carried inventory](../docs/research/portfolio-control.md), a two-asset
controller can buy once and keep both positions indefinitely. Its one-period
optimum is flat. A [smaller order](../specs/filter-actions/integration/PortfolioPlan.lean)
wins at two periods, while the long-run target first breaks even
at four. A separate
[forecast study](../specs/filter-actions/portfolio.html) compares two
predictors on 94 held-out observations from the European Central Bank.

The generated [coverage report](../docs/formalism-coverage.md) owns current counts
and the exact topic-to-declaration join. The [maturity audit](../docs/theorem-maturity-audit.md)
records direct, conditional and structural scope. In the
[atlas](../docs/formalism-atlas.html), theorem-backed implications and checked
pairings name Lean witnesses; conceptual relationships do not become proofs
through shared imports.

Historical [Horizon 1](../specs/done/horizon-1-finite-synthesis/README.md) and
[Horizon 2](../specs/done/horizon-2-smooth-stochastic/README.md) acceptances retain
their original source epochs and scientific limits. The
[H3 reference study](../specs/h3-reference-study/README.md) has a frozen protocol;
its primary study remains unopened pending its declared package, source and
review gates. Neither hosted CI nor an offline catalog run supplies
production-capture, provider, empirical or scientific acceptance.

GNN maintains a [downstream adoption
guide](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/blob/main/docs/gnn/integration/downstream_adoption.md)
for repositories that consume the notation.

## Contract

The [execution contract](../AGENTS.md#execution-contract) owns mode behavior,
capability requirements, failure handling, runtime policy and evidence claims.
The [functional specification](../SPEC.md#public-api) defines public results and
validation behavior. [Pipeline usage](../docs/development/pipeline.md) gives operator examples.

## Release

The current software release is [**2.6.0**](https://github.com/ActiveInferenceInstitute/fep_formal/releases/tag/v2.6.0).
It adds [finite stochastic report-channel composition, the tower property, deterministic no-rescue, and additive discrepancy bounds](../specs/mathematical-foundations/stochastic-report-composition.md)
and replay coverage. Release notes are available in [CHANGELOG.md](../CHANGELOG.md).
The previous [**2.5.0 software release**](https://github.com/ActiveInferenceInstitute/fep_formal/releases/tag/v2.5.0)
added finite stochastic report-channel sufficiency and stability.
The earlier [**2.4.0 software release**](https://github.com/ActiveInferenceInstitute/fep_formal/releases/tag/v2.4.0)
added the finite report-sufficiency characterization and its replay coverage.
The earlier [**2.3.0 software release**](https://github.com/ActiveInferenceInstitute/fep_formal/releases/tag/v2.3.0)
added the lossless finite report-selection bridge and the associated replay
and axiom-audit coverage. The earlier [**2.2.0 software release**](https://github.com/ActiveInferenceInstitute/fep_formal/releases/tag/v2.2.0)
remains available.
The earlier [**2.1.0 software release**](https://github.com/ActiveInferenceInstitute/fep_formal/releases/tag/v2.1.0) coordinates with
[GNN 5.0.1](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/releases/tag/v5.0.1)
and [GEO-INFER 0.4.0](https://github.com/ActiveInferenceInstitute/GEO_INFER/releases/tag/v0.4.0). It includes seven
bounded composition proofs, updated formal relations, and fail-fast Mathlib
prerequisites. The native supplement remains a separately unactivated proposal. Its
[semantic audit](../src/fep_formal/bridge/README.md#independent-semantic-audit)
compares source-bound finite and passive linear-Gaussian numerical witnesses
through independent reference algorithms. It retains identity, parameter,
quantity, refusal and provenance details. The separate
[finite/scalar algebraic laws](../specs/gnn-semantic-witness-v1/README.md) have
their own compiler controls; neither plane proves universal translation or
authenticates a supplied execution artifact. The release records retain the
accepted source pair and its separately qualified native, manuscript, hosted
and distribution evidence. Later source changes require fresh qualification.
The [current GNN source-pair guide](../docs/design/gnn-bridge/README.md#source-pin-and-conformance-job)
records the later source revisions and the scope of their qualification.

The published [2.2.0 manuscript archive](https://doi.org/10.5281/zenodo.25614386)
contains the final PDF, offline companion, wheel and source distributions,
exact tagged source, citation, license, checksums and publication observation.
All 11 public downloads match the [recorded inventory](../docs/fep_2_2_0_manuscript_archive.json).

The earlier [2.1.0 manuscript archive](https://doi.org/10.5281/zenodo.23607007)
contains the accepted PDF, offline companion, ordinary wheel/source
distributions, exact tagged source, citation, license, checksums and publication
observation. All nine anonymous public downloads were verified against their
accepted SHA-256 hashes, separately from the software source archive at
[10.5281/zenodo.23631895](https://doi.org/10.5281/zenodo.23631895).
The [public archive verification](../docs/fep_2_1_0_manuscript_archive.json)
records the complete filename, size and checksum inventory.
The published 1.6.0 manuscript retains its original DOI and files.

The published [v1.6.0 release](https://github.com/ActiveInferenceInstitute/fep_formal/releases/tag/v1.6.0)
contains mathematical methods and the manuscript's
[Supplement A](../docs/manuscript/08b_mathematical_positioning_supplement.md). Its
recorded Lean/Mathlib pair is `v4.34.1`; its evidence describes that immutable
release. The v4.35.0 migration and subsequent source improvements are recorded in the dated 2.0.0 preparation section of
[CHANGELOG.md](../CHANGELOG.md); the [accepted checkpoint](../ISA.md#current-assessment)
and [active campaign](../specs/comprehensive-next-steps/README.md) distinguish
accepted scopes, proposals and remaining gates.

[The release procedure](../docs/publication/release.md) owns version/date consistency,
exact-commit CI, bundle validation and publication. Manuscript and software
archives have distinct DOI histories:

- [Scholarly concept DOI](https://doi.org/10.5281/zenodo.19699233)
- [Software concept DOI](https://doi.org/10.5281/zenodo.23196891)

## Source of truth

The [owner and projection map](../AGENTS.md#source-of-truth) identifies where to
edit and which generator to use. Generated YAML, Lean aggregates, coverage,
visualizations and manuscript inputs are projections of those owners. Their
rendered bytes are not alternative authoring surfaces.

## Review contracts

- [AGENTS.md](../AGENTS.md) defines the repository contract and links directory-specific instructions.
- [ISA.md](../ISA.md) defines ideal-state criteria, anti-criteria and accepted evidence.
- [TODO.md](../TODO.md) is the open-only Issue backlog.
- [The active campaign](../specs/comprehensive-next-steps/README.md) owns the current dependency graph and pickup point.
- [HANDOFF.md](../HANDOFF.md) and closed specs retain dated observations; they do not override current owner contracts.
- [The GNN bridge design](../docs/design/gnn-bridge/README.md) distinguishes source custody, formal statements and actual renderer execution.

## Development checks

[CONTRIBUTING.md](../CONTRIBUTING.md) explains setup, check tiers and review
conventions. The complete required-check list is maintained once in
[AGENTS.md](../AGENTS.md#required-checks).

The [publication capture runbook](../docs/development/development.md#bounded-publication-capture)
and [local render runbook](../scripts/README.md#local-render-runbook) own their
prerequisites and acceptance boundaries. The
[documentation maintenance contract](../AGENTS.md#maintaining-documentation)
explains the canonical README and its generated GitHub presentation.

## Layout

Authoring lives in [config](../config/README.md), the
[Python package](../src/fep_formal/README.md), and the
[manuscript](../docs/manuscript/README.md). The [Lean workspace](../lean/README.md)
compiles the projected formal sources. [Scripts](../scripts/README.md) provide
bounded entry points, [tests](../tests/README.md) enforce contracts, and
[specs](../specs/README.md) retain implementation plans and source-bound evidence.

## Notation

Topic-prefixed Lean identifiers such as `fepNNN_*` must be read with their
reviewed invariant and assumptions in `config/theorem_maturity.yaml`. The
manuscript appendix projects exact theorem signatures; prose notation does not
replace the Lean API.

## License and citation

FEP_Formal is maintained by the Active Inference Institute and distributed
under [CC BY 4.0](../LICENSE). Use [CITATION.cff](../CITATION.cff) for the software and
preferred scholarly citation, and cite the exact release or source revision
used in a reproducible result.

## InstituteOS sidecar

This repository carries a committed [`.aii/`](../.aii/README.md) sidecar with curated
InstituteOS metadata (`aii-sidecar/v1`): category, maturity, ecosystem relations,
key artifacts, provenance, and portable tasks. The
[sidecar integration guide](../.aii/docs/INTEGRATION.md) explains how InstituteOS
reads the metadata. The sidecar does not affect the project's build or runtime.

## Active Inference Skills

See the [repository skill bundle](../skills/README.md) for portable procedures, their source revisions, and installation instructions.
