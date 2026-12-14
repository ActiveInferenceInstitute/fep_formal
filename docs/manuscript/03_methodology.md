# Methodology and System Architecture {#sec:methodology_and_system_architecture}

We compare statements by holding a model fixed and changing one mathematical
choice at a time. A *carrier* specifies the objects on which the theorem
acts, such as probability laws on a finite alphabet, kernels between
measurable spaces or measures on a finite sequence of states. We record
which hypotheses make each expression well defined, derive the claimed
relation and check an example where a stronger reading would fail.
Readers new to Lean can start at [@sec:lean_4_a_primer_for_active_inference_researchers].

## From a question to a proof {#sec:mathematical_review_method}

**Specify the experiment.** For the repeated reading in the introduction,
choose a finite latent state $X$ with prior $p$. At a history $h$, the
policy selects an action and hence a channel $L_h$. It draws a new report
conditional on the same $X$. Let $p_h$ denote the distribution given
that history. The joint probability of a state $x$ and report $y$,
conditional on $h$, has two factorizations,

$$
p_h(x)L_h(x,y) = q_h(y)p_{h,y}(x),
\qquad q_h(y)=\sum_x p_h(x)L_h(x,y).
$$ {#eq:history-bayes-factorization}

**Keep zero masses in the argument.** For $q_h(y)>0$ this equation
determines the child posterior. For $q_h(y)=0$ it holds for any child
law. The child's contribution to the expectation has factor $q_h(y)$,
so that choice drops out of the sum. This is why we first prove a
product identity and only divide on occupied branches. A forbidden
preference has the opposite pattern, with $q_h(y)>0$ and $p_C(y)=0$.
The positive weight then makes a logarithmic support condition essential.

**Test the proposed inference.** In [@sec:adaptive_transcript] we sum
one-step conditional gains over the tree and cancel intermediate
posterior entropies. The repeated-bit example checks that the second
gain vanishes. An adaptive example changes the sensor on just one branch
and checks that the gain there receives its actual probability weight.
The same approach gives useful tests outside the inference problem.

| Question | Quantity held fixed | Change that tests the conclusion |
|---|---|---|
| Can the input law be recovered? | Channel and reference law | Redistribute mass between merged inputs |
| Which paths minimize expected cost plus KL? | Passive dynamics and state costs | Constrain the initial law before optimizing |
| Does stationarity imply reversibility? | Stationary distribution | Change the directed rates around a cycle |
| Is a sensor useful for every decision? | Truth space and experiments | Vary the prior and bounded loss |
: Comparisons used to examine the hypotheses of the mathematical results.

**Check the statement in use.** A downstream Lean file imports the
declaration and applies it to a model with the intended hypotheses.
The named axiom checks inspect what the result depends on. The review
then asks whether the definitions used in that file capture the
question. This last step matters even for a short proof. For example,
an identity about the value of a supremum can hold when no admissible
test attains it [@sec:bounded_kl_tests].

## Reproducing the finite examples {#sec:finite_lab_methods}

The companion *Information, decisions and paths* pairs five adjustable
figures with their assumptions and a calculation that can be done by
hand. Return to the fair hidden bit. Each report reveals it exactly
or returns a blank. The three erasure indicators are independent of
one another and of the bit, each with probability $1/2$ of erasure.
Of the eight equally likely patterns, only three consecutive blanks
leave the bit uncertain. The expected conditional
entropy is $(\log 2)/8$. The figure reports the complementary gain in
bits, $7/8$. A copy of the first report leaves the blank probability
at $1/2$ regardless of the number of copies.

The other figures compare legal sensor menus [@sec:finite_adaptive_prices],
split a categorical mass [@sec:categorical_refinement], fit endpoint
marginals [@sec:finite_bridge_scaling] and reverse a stationary chain
[@sec:sampled_currents]. The numerical checks enumerate short paths
or test identities on a finite grid. For the bridge they also check
that fitting one margin preserves the cross ratio of a positive table.
This separates a feature of each finite iterate from a statement about
its limit. The latter uses the convergence proof.

## System architecture overview {#sec:system_architecture_overview}

We keep three kinds of evidence separate. The first describes the
objects of study. The other two report executions.

| Evidence | Input | Output and scope |
|---|---|---|
| Catalog | Topic definitions, Lean bodies and semantic reviews | Generated catalog, coverage and figures describing the source |
| Native verification | Canonical bodies and pinned workspace | A compilation receipt for the selected topics and a separate declaration and axiom audit |
| Full workflow | Configured Hermes and OpenGauss services, selected topics and compiler | Records of the observed responses, sessions and compilation of refined bodies |
: Evidence required for source, proof and workflow claims.

The catalog covers topic statements. The shared Lean modules also contain
general theorems used by several topics. The decision experiments in
`specs/finite-map-information/` have their own check of imported
declarations and retain a separate replay of integer calculations.
A topic compilation rate has the topic roster as its denominator.
It does not measure coverage of these additional mathematical results.

`FEPPipeline` loads the catalog, validates the environment, handles
Gauss sessions and builds manuscript artifacts. Catalog mode records
the session stage as `not_run`. Full mode requires a successful
Hermes response and clean Lean verification for every selected topic
before the reporter can publish a complete run.

## The Command-Line Toolchain {#sec:the_command_line_toolchain}

The installed `fep-formal` command provides the following operations. The final two commands concern the optional live workflow.

```bash
uv run fep-formal catalogue
uv run fep-formal atlas --check
uv run fep-formal verify --fail-on-warnings --receipt output/native-verification.json
uv run python scripts/audit_formalisms.py --receipt output/formalism-audit.json
uv run fep-formal preflight
uv run fep-formal run
```

The first two commands are deterministic and offline: catalog mode builds publication inputs, while the atlas command checks the coverage visualization. The native compiler command writes an atomic, source-bound topic receipt that records the actual compiler output and resolved Mathlib revision; the formalism audit separately resolves primary/evidence declarations, applies a versioned trusted-axiom policy, and inspects evidence axioms. `preflight` is a read-only capability check. `run` is the credentialed Hermes/OpenGauss path and fails closed when required capabilities are absent. Topic and area filters are useful during development, but a filtered native receipt is never publication-claim-ready for the full catalog.

The following checks compare generated data with their sources.

```bash
uv run python scripts/_maint_build_topics_catalogue.py --check
uv run python scripts/_maint_build_fep_all_lean.py --check
uv run python scripts/_maint_build_formal_modules.py --check
uv run python scripts/build_formalism_coverage.py --check
uv run fep-formal atlas --check
uv run python scripts/build_formal_kernel_dashboard.py --check
uv run python scripts/theorem_maturity_audit.py --check
uv run python docs/theorem_ref_audit.py
```

## The Hermes Agent and LLM Integration {#sec:the_hermes_agent_and_llm_integration}

`fep_formal.llm.hermes.HermesExplainer` is an optional reviewer of a curated theorem body, not the owner of the formal kernel. It sends a system/user prompt pair to an OpenAI-compatible endpoint, parses the explanation and refined Lean block, and records retries and model-chain advances. The prompt requires preservation of imports, namespaces, tactic hints, and the absence of `sorry` in an already complete sketch.

Provider/model rosters are runtime configuration rather than scientific results. They are authoritative only in a validated report bundle. With no OpenRouter or Anthropic credential, full-mode preflight fails; an offline fixture result may exercise code paths in tests, but it is ineligible for publication claims.

See [@sec:the_hermes_ai_agent_and_llm_assisted_formalization] for the session protocol and the three distinct fallback mechanisms.

## The Native Lean Compilation Engine {#sec:the_native_lean_compilation_engine}

`fep_formal.verification.lean_verifier.LeanVerifier` writes each selected body to a temporary file in the pinned Lake workspace and invokes `lake env lean`. Leading imports are preserved; a shared preamble is used only for a sketch that has no explicit imports. Results retain compiler output, separated warnings and errors, `sorry` detection, duration, toolchain version, and an advisory failure class.

Native claim readiness is stricter than an exit code. The receipt must cover the exact ordered roster of {{total_topics}} topics, every row must compile, warning and `sorry` counts must both be zero, and the catalog, canonical family-body sources, Lean toolchain, and Mathlib tag must match the live tree. Revalidation independently recomputes those conditions rather than trusting a stored `complete` flag.

The complementary formalism audit imports `FepSketches.composed`, checks every reviewed primary plus semantic/formal witness, and runs `#print axioms` over the evidence roster. Projection drift, unresolved names, warnings, timeouts, compiler failures, or `sorryAx` make that receipt incomplete. Standard logical axioms reported by Mathlib are retained rather than hidden.

## OpenGauss Workflow and State Integration {#sec:opengauss_database_integration}

OpenGauss here refers to the Math, Inc. Lean-workflow tool, not the similarly named database product. `GaussRunner` persists project sessions in SQLite, records the system/user/assistant turns, stores the refined sketch and structured compiler artifact, and closes each session with explicit Hermes and Lean outcomes. Raw compiler diagnostics remain in the artifact rather than being presented as model dialogue.

The state store improves auditability but does not confer correctness. Full-report validation checks the selected topic roster, verification source, summary/manifest agreement, current source and configuration digests, and hashes of required artifacts. A stale, partial, catalog-only, or fixture-backed report cannot supply manuscript metrics.

## The Unified Execution Pipeline {#sec:the_unified_execution_pipeline}

The three supported execution contracts are intentionally non-interchangeable:

1. `catalogue`: validates sources and writes deterministic figures/manuscript data; it performs no verification.
2. `verify`: runs the native compiler without an LLM or session store and may emit a native receipt.
3. `run`: requires live credentials and state/toolchain capabilities, runs Hermes and native verification per topic, and emits a full report only on strict completion.

This separation removes the former ambiguity in which a catalog-only `complete` flag could be read as empirical pipeline evidence. The manuscript renderer selects a current, independently validated native receipt for compile claims and a claim-ready full report for Hermes/OpenGauss claims; otherwise it emits explicit unavailable/false values.

## Standard Reproducibility Workflow {#sec:standard_reproducibility_workflow}

To check native formal results in a prepared Lean workspace, run the commands below. The setup step for a fresh workspace is in [@sec:reproducibility_statement].

```bash
uv sync --locked --extra dev
uv run python scripts/_maint_build_topics_catalogue.py --check
uv run python scripts/_maint_build_fep_all_lean.py --check
uv run python scripts/_maint_build_formal_modules.py --check
uv run python scripts/build_formalism_coverage.py --check
uv run fep-formal atlas --check
uv run python scripts/build_formal_kernel_dashboard.py --check
uv run python scripts/audit_formalisms.py --receipt output/formalism-audit.json
uv run fep-formal verify --fail-on-warnings --receipt output/native-verification.json
uv run fep-formal catalogue
uv run python scripts/render_manuscript.py --check
```

For a full live run, configure an accepted credential, run `uv run fep-formal preflight`, then `uv run fep-formal run`. The resulting report must pass the receipt validator before its Hermes or timing fields can enter manuscript variables. Neither path mutates authored manuscript Markdown: rendering writes to `output/manuscript/` only after validating every placeholder across the full source set.

## Area-Specific Methodological Constraints {#sec:area_specific_methodological_constraints}

The {{total_areas}} areas group related questions. Their proofs often
share mathematical objects. We distinguish the claims made by individual
catalog rows from results in the shared modules and decision experiments.

### FEP methodology ({{areas.FEP.count}} topics) {#sec:fep_methodology}

For variational inference we specify the reference law, the admissible
approximations and the range of the objective. The finite model derives
the posterior and evidence from one joint law. With affine moment
constraints, feasibility can force the optimum onto a face of the
simplex. We first identify which atoms can have positive mass under any
feasible law. The logarithmic optimality conditions need only hold on
that set. For arbitrary probability measures, [@sec:bounded_kl_tests]
uses bounded measurable tests and retains infinite divergence.

### Active inference methodology ({{areas.ActiveInference.count}} topics) {#sec:active_inference_methodology}

In a policy tree we distinguish actions fixed before observation from
actions that can depend on earlier reports. For one static hidden state
we construct the joint law of the observation sequence and update the
belief on each branch. The decision experiments in
[@sec:finite_adaptive_prices] instead track unnormalized weights.
Each price is charged once per unit of incoming mass. Multiplying the
weights by the selected channel gives the weights on the next branch,
including branches of mass zero. The two analyses answer different
questions about the same timing of information.

### Information geometry methodology ({{areas.InfoGeometry.count}} topics) {#sec:information_geometry_methodology}

On the interior of a finite simplex a tangent vector $u$ has zero
coordinate sum. At law $p$ its score is $u_i/p_i$. We compare tangent
vectors through their scores and check the effect of splitting a label
into sublabels that can be merged back exactly. For a general noisy
channel we instead compare each input score with the conditional mean
given the output. A scalar exponential family provides a case where
preserving Fisher information at one parameter implies recovery of
every family member [@sec:fisher_after_observation].

### Bayesian mechanics methodology ({{areas.BayesianMechanics.count}} topics) {#sec:bayesian_mechanics_methodology}

A partition, a conditional independence and an invariant probability law
require different data. On a finite model we construct the joint law,
prove its conditional factorization and test preservation by a specified
transition. The Gaussian examples [@sec:h2_precision_conditioning] use
a selected stationary joint and perturb its precision. Neither study
infers a causal partition from the labels of the coordinates.

### Thermodynamics methodology ({{areas.Thermodynamics.count}} topics) {#sec:thermodynamics_methodology}

For path comparisons we specify a forward law and the initial law of
the reverse experiment. We reverse the order of its coordinates before
taking KL. Using the stationary adjoint as the reverse kernel isolates
the fall in KL to stationarity. Reusing the forward kernel adds a term
that can persist at stationarity. In continuous time we sample a finite
generator over intervals of length $h$, divide the one-step path cost
by $h$ and take a right limit. The existence of a reverse jump rate
enters the limiting calculation [@sec:sampled_currents].

## Catalog Authorship Pipeline {#sec:catalogue_authorship_pipeline}

The source graph is explicit:

```text
config/catalogue_metadata.yaml             stable titles/areas/library hints
config/theorem_maturity.yaml               primary theorem + semantic review
config/formalism_novelty.yaml              expansion deltas + required bridges
config/formalism_relations.yaml            authored relations + capability history
src/fep_formal/catalogue/bodies/*.py          family-owned canonical Lean bodies
src/fep_formal/catalogue/registry.py          validated body manifest and merger
src/fep_formal/catalogue/latex.py             theorem-signature projection
src/fep_formal/formal/**/*.lean               manifested foundations + composition leaves
                    \ | /
                     v
src/fep_formal/catalogue/generation.py
        |                         |
        v                         v
config/topics.yaml       src/fep_formal/data/topics.yaml
        |
        +--> lean/FepSketches/fep_all.lean
        +--> lean/FepSketches/{foundations,compositions,aggregate}.lean
        +--> docs/formalism-coverage.{md,json}
        +--> docs/formalism-atlas.{svg,html}
        +--> docs/formal-kernel-dashboard.{svg,html}
```

The braces in this schematic mean the explicitly manifested formal-module set, not a literal filename or an inferred directory glob. `scripts/_maint_build_formal_modules.py` owns the exact source-to-workspace projection. The atlas displays authored scientific relations and module-import dependencies as separate edge classes; the dashboard evaluates deterministic numerical witnesses but supplies no proof evidence.

Both YAML copies are byte-identical generated projections: one supports checkout workflows and one ships in the wheel. Strict loaders reject missing/extra rows, order drift, unknown semantic values, theorem/signature count mismatches, and a primary theorem absent from the canonical body. The generator restores its own provenance header, so formatting churn cannot silently create a second authoring source.

## Verification Workflow and Cache Strategy {#sec:verification_workflow_cache_strategy}

The project pins `{{lean_toolchain}}` and Mathlib `{{mathlib_tag}}`. `lake exe cache get` may populate dependency `.olean` files; no validation command implicitly downloads or rebuilds them. Verification checks the existing workspace and returns a structured failure when the toolchain or cache is absent.

`verify_batch` is deliberately serialized (`max_workers=1`) to avoid races over temporary files and build artifacts. Warm-cache duration is environmental and is therefore reported only from a receipt, never as a fixed value in prose. The aggregate/composed targets provide complementary whole-library checks that catch namespace collisions, broken seams, and warning-producing declarations. The declaration/axiom probe then confirms that names cited as evidence resolve through those exact modules.

## Execution integrity and testing policy {#sec:zero_direct_testing_policy}

Tests pin observable contracts rather than publication constants. Catalog tests exercise strict schema and source parity; native tests invoke the real Lean subprocess where marked; SQLite tests use isolated real databases; HTTP behavior is tested through controlled local servers or is guarded by explicit live credentials. Distribution tests build a wheel, install it into an isolated environment, import `fep_formal`, execute CLI help, load packaged data, and confirm that canonical `fep_formal` imports and deprecated `fep_lean` aliases share module and class identity.

External services remain external evidence. Offline fixture responses are useful for parser and failure-path tests, but cannot make a full report claim-ready.

## Namespace Convention and Topic Isolation {#sec:namespace_convention}

Python code lives under one `fep_formal` namespace. Lean declarations use an inner stable topic namespace (`FEP002`, `FEP014`, and so on); the generated aggregate adds an outer `fep_fepNNN` namespace so helper declarations from different self-contained sketches cannot collide. The coverage audit counts declarations and imports from canonical bodies, while theorem-reference auditing ensures that manuscript identifiers resolve to actual declarations.

## PYTHONPATH Isolation {#sec:pythonpath_isolation}

The installable package uses the canonical `fep_formal` namespace. Deprecated `fep_lean` imports and the `fep-lean` executable remain compatibility aliases through the 2.x release line; new consumers use the canonical interfaces. Checkout commands run through `uv`, and installed commands import `fep_formal.*`. The wheel includes its generated catalog as package data, so loading the default catalog does not depend on locating the repository root.

## Parallelism Model {#sec:parallelism_model}

Formal compilation is serialized. In full mode, optional single-worker prefetch may overlap the next Hermes request with current Lean verification, but it does not reorder persisted topic results or permit multiple concurrent compiler processes. Receipt topic order remains the requested catalog order, which makes completeness and digest validation deterministic.

## Detailed Methodology Sub-Sections {#sec:detailed_methodology_sub_sections}

The following sub-sections give the necessary depth without changing these contracts: the Lean primer ([@sec:lean_4_a_primer_for_active_inference_researchers]), pinned Mathlib surface ([@sec:mathlib4_and_measure_theoretic_probability]), proof/semantic maturity ([@sec:the_sorry_mechanism_and_formalization_maturity]), optional Hermes stage ([@sec:the_hermes_ai_agent_and_llm_assisted_formalization]), native receipt ([@sec:native_lean_4_compilation_and_zero_direct_verification]), and full pipeline ([@sec:pipeline_architecture_and_execution_profile]).
