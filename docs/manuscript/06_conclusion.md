# Conclusion and future work {#sec:conclusion_and_future_work}

Two perfect readings of one fair bit remove one bit of uncertainty.
Counting each reading against the original prior gives twice that
number. The difference is a choice of conditioning, and it persists
even when the rest of the model stays fixed. This example motivates
the main conclusion of the paper. To reuse an inference result, a
reader needs to know which probability law, which information and
which admissible actions the proof used.

## Answers to the research questions {#sec:theoretical_synthesis}

### What survives observation? {#sec:formal_adequacy}

A finite channel preserves the KL between two laws under relative
support exactly when a common reverse channel recovers them both.
For an entire family the answer depends on its structure. A fixed
channel that preserves Fisher information at one parameter of a
positive-base finite scalar exponential family permits recovery of
every member. A general smooth curve can lose information invisible
to its first derivative. In decisions, even equality of mutual
information for two experiments at a given prior can leave them
incomparable.

### What changes with the decision rule? {#sec:typology_of_results}

For a fixed finite hidden state, policy trees with posterior updates
have an exact information budget. The accumulated gain is the mutual
information of the whole transcript. In the separate purchase problem,
the order in which observations and choices occur affects which trees
are legal. The two-sensor example saves $1/8$ in expected cost by
allowing selection after the free reading. The result compares the best
policies in each class, including the option to stop.

### What does a decrease in relative entropy measure? {#sec:definitional_commitment}

For a positive finite transition matrix and positive initial and
invariant laws, the fall in KL to stationarity equals a path comparison
against the stationary adjoint, started at the actual endpoint law.
Using the forward transition matrix again for the reverse experiment
adds an expected row divergence. That term detects irreversibility
even when the marginal distribution stays fixed. At finer sampling
intervals a one-way jump can force the rate to diverge. Interpreting
either KL cost as heat requires additional physical assumptions.

### Scope of the catalog {#sec:catalogue_as_infrastructure}

FEP_Formal links each topic to a statement, an assumption review and a
test of its scope. The current review classifies
{{semantic_dispositions.formalized}} of {{total_topics}} topics as
directly formalized under their stated assumptions. These counts describe
a curated set of mathematical claims. They give no estimate of how
often a biological system satisfies those assumptions.

## Summary of contributions {#sec:summary_of_contributions}

The proofs connect several questions that are usually asked separately.
For example, an information projection under moment constraints yields
a coupling with prescribed marginals. That coupling determines a
minimum-KL path law by retaining the conditional paths given their
endpoints. For positive endpoint tables and positive target marginals,
alternating row and column rescalings converge in total variation.
Lifting the iterates preserves their total variation distances, so the
convergence extends to the full path laws [@sec:finite_bridge_scaling].

The mathematical supplement [@sec:math_positioning_supplement] places
such examples alongside their assumptions and failure cases.
The coverage graph distinguishes {{formalism.metrics.formal_relation_witnesses}}
derivations or identifications from
{{formalism.metrics.formal_pairing_witnesses}} pairings, for a total of
{{formalism.metrics.theorem_witnessed_relations}} relations with named
Lean witnesses. A pairing records that two statements hold together.
Any proposed implication still needs a proof.

## Implications for active inference research {#sec:implications_for_active_inference_community}

When two objectives appear to disagree, first compare their information
sets and support assumptions. When two sensors appear equivalent, try a
loss that distinguishes the states one sensor merges. When a model is
stationary, specify the reverse experiment before reporting a path cost.
These checks can expose a difference in the scientific question even
when both calculations are correct.

## Engineering outcomes and lessons {#sec:engineering_outcomes_and_lessons}

### Compilation evidence

The rendered native rate is **`{{compile_rate.total}}`** from evidence
kind `{{verify.evidence_kind}}`. Claim readiness is `{{verify.claim_ready}}`,
with {{verify.warning_count}} warnings and {{verify.sorry_occurrences}}
admitted proofs. Only a validated receipt for the current source supports
a compilation claim.

### Using Mathlib

The native divergence `InformationTheory.klDiv` can represent infinity.
Converting an infinite extended nonnegative real to a real with
`.toReal` returns zero. A finiteness proof before conversion is therefore
part of the mathematical argument. The same discipline applies when
a numerical implementation replaces a singular input by a default value.

### Assisted drafting

A proposed change to a theorem may change its meaning even if the
revised proof compiles. Reviewers need both statements and the evidence
for the source that the compiler checked. A live workflow and a native
compilation have separate acceptance criteria [@sec:execution_integrity].

## Future work {#sec:future_work}

Three extensions would test how far the present arguments travel.

1. **Observation.** For a continuous observation model, identify when
   one measurable reverse kernel works across a parameter family.
   Different parameter values can have different exceptional sets.
2. **Decisions.** With an evolving hidden state, compare information
   about the terminal state with information about its entire path.
   Specify which of these quantities enters an adaptive controller
   and under what conditions it agrees with a stagewise objective.
3. **Dynamics.** Relate the sampled relative entropy of an irreducible
   finite generator to relative entropy on a space of jump trajectories.
   The comparison would have to handle trajectories that are possible
   in only one direction and justify the passage from finite grids
   to a path measure.

## Reproducibility statement {#sec:reproducibility_statement}

The following commands check the canonical sources, compile the topics
and check the separate finite decision results. Run them from the
repository root. The catalog step generates the manuscript variables
and unified appendix needed by the subsequent rendering check.

```bash
uv sync --locked --extra dev
uv run fep-formal setup
uv run python scripts/_maint_build_topics_catalogue.py --check
uv run python scripts/_maint_build_fep_all_lean.py --check
uv run python scripts/_maint_build_formal_modules.py --check
uv run python scripts/theorem_maturity_audit.py --check
uv run python scripts/build_formalism_coverage.py --check
uv run fep-formal atlas --check
uv run python scripts/build_formal_kernel_dashboard.py --check
uv run python scripts/audit_formalisms.py --receipt output/formalism-audit.json
uv run fep-formal verify --fail-on-warnings --receipt output/native-verification.json
uv run python specs/finite-map-information/check_mathlib_bridge.py
uv run fep-formal catalogue
uv run python scripts/render_manuscript.py --check
uv run python docs/theorem_ref_audit.py
```

A live Hermes/OpenGauss run additionally needs configured external
services and its own validated report. Neither service is needed for
the native proof checks.

## Data availability {#sec:data_availability}

The repository contains the canonical Lean sources, review records,
generation scripts, finite decision examples and validation tools.
Open `finite-lab.html` under `specs/mathematical-foundations/` in a
browser to reproduce the five figures in [@sec:finite_lab_methods].
The companion includes its numerical methods and display code and
runs offline. Each panel links to its Lean sources. Generated reports
identify the source used for an execution.
Credentials and local compiler caches remain outside the source tree.

## Closing remark {#sec:closing_remark}

An exact second reading can confirm a value an agent already knows.
The proof that it contributes zero further information depends on
carrying the first reading into the second calculation. That is the
kind of assumption a reader can now trace from a model definition to
a result and its counterexample.
