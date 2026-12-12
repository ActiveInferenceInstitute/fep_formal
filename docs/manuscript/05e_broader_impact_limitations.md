## Broader Impact: Reproducible Science and Digital Mathematics {#sec:broader_impact_reproducible_science_and_the_digital_mathematics_program}

A reviewer can dispute the interpretation of a theorem while accepting
its proof. A useful record of that disagreement names the quantity at
issue and gives a case in which competing definitions differ. In the
forbidden-outcome example, a test of the real score and a test of finite
risk give different answers on the same data. Keeping both tests lets
an implementer find the modeling choice responsible for the discrepancy.

## Limitations and Threats to Validity {#sec:limitations_and_threats_to_validity}

| Threat | Consequence | Current control |
| --- | --- | --- |
| Semantic distance | A true scoped theorem may still be weaker than an informal universal reading | Per-topic disposition, assumptions, and non-vacuity review |
| Fragmentation | {{formalism.metrics.theorem_witnessed_relations}} witnessed relations still do not form one end-to-end FEP theory | Derivational edges, non-implicational formal pairings, conceptual edges, and blockers remain distinct |
| Model choice | The formal object may not capture the intended scientific system | Narrow claims and explicit capability boundaries |
| Toolchain drift | A later Lean/Mathlib release may alter APIs or warnings | Pins, generation checks, and native receipts bound to source/toolchain |
| External nondeterminism | Provider output and availability vary | Full mode is optional and has a separate claim predicate |
| Catalog selection | {{total_topics}} curated rows are not a census of FEP mathematics | Stable scope and explicit extension criteria |
| Publication drift | Stale variables or identifiers can preserve obsolete claims | Fail-closed renderer and reference audits |
: Threats to validity, the consequence of each, and the control currently in place against it.

### Which models do the results cover? {#sec:scope_limitations}

The roster covers {{total_areas}} areas, and the semantic review
classifies {{semantic_dispositions.formalized}} rows as directly
formalized within their stated scopes. The strongest restriction on
the conclusions is often the choice of model.

- **Inference.** The transcript identity follows one static hidden
  state. Observations about a changing state trajectory would require
  specifying the random object whose information is counted. An
  observation policy on a finite tree also differs from a probability
  distribution over such trees.
- **Experiment comparison.** The deficiency results optimize over
  finite alphabets and losses in $[0,1]$. The sharp risk identity
  allows the prior and loss to vary. A single task, especially under
  a prior that excludes some truths, can hide a difference between
  experiments.
- **Geometry.** The finite metric characterization compares positive
  laws in all alphabet sizes under refinements with a deterministic
  left inverse. Its interior continuity assumption leaves singular
  boundary points untreated. A coordinate calculation on a Gaussian
  family likewise leaves general smooth connections and curvature open.
- **Dynamics.** An invariant distribution describes the marginal
  law at each time. The path comparison depends on the direction in
  which observations are read and the reverse transition law. A
  physical interpretation requires a separate model linking these
  quantities to thermal exchange.
- **Learning.** The finite reference agent and the two-hypothesis
  Gaussian model have their own sampling assumptions. Their posterior
  contraction results do not transfer automatically to an estimator
  fitted to a different population [@sec:h2_posterior_convergence].

### Model-assisted review {#sec:model_quality_compile_gap}

A model may propose a well-typed simplification that strengthens a
premise. For example, replacing relative support by strict positivity
everywhere would exclude a deterministic sensor with unused reports.
Reviewers must compare the hypotheses as well as the conclusions.
The optional Hermes workflow provides no controlled estimate of the
rate of such changes.

### Authorship and interpretation {#sec:authorship_ethics}

Authors remain responsible for choosing the statement and for the
scientific interpretation of the result. When a language model contributes
a draft, retaining the source, the proposed revision and the execution
record lets readers distinguish the proposal from the reviewed proof.

### A criterion for extending the catalog {#sec:future_sketch_to_proof}

A useful extension should make a previously unavailable comparison
possible. For example, lifting a finite recovery result to a continuous
observation model would require a common conditional kernel, a statement
about null sets and a way to compare the divergences when either might
be infinite. Recording a counterexample to an omitted condition would
help readers decide when they can use the extension.
