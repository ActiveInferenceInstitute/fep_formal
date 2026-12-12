## Comparative Analysis with Existing LLM-ITP Systems {#sec:comparative_analysis_with_existing_llm_itp_systems}

FEP_Formal starts from a mathematical claim whose scope may be disputed.
Researchers choose the formal statement and curate its proof. An optional
model can review a proposed body. Comparing generated proofs with curated
ones would require fixing the task at the same stage of this process.

| System family | Primary task | Starting point | Typical success evidence | Relation to FEP_Formal |
|---|---|---|---|---|
| LeanDojo / LEGO-Prover [@yang2024leandojo; @xin2024lego] | tactic/proof search | formal theorem | closed proof and benchmark result | possible downstream proof-search layer |
| DeepSeek-Prover [@deepseek2024prover; @deepseek2025proverv2] | formal proof generation | formal or translated problems | benchmark proof acceptance | complementary to statement curation |
| Draft, Sketch, Prove [@jiang2023draft] | autoformalization plus proof | informal proof/problem | formal statement and discharged obligations | related translation workflow at theorem scale |
| PhysLean [@toobysmith2024] | human-led physics library | domain mathematics | reviewed definitions/theorems in Lean | closest library-building analogue |
| FEP_Formal | catalog curation, semantic audit, and evidence separation | contested domain claims | source parity + native receipt + semantic disposition | formalization-surface map for FEP |
: LLM-ITP system families compared with FEP_Formal by primary task, starting point and the evidence each typically reports.

The distinctive contribution is the coupling of breadth with claim calibration: every row has an exact source, declaration inventory, primary theorem, assumption review, non-vacuity note, and disposition. This is not evidence that the approach outperforms proof-search systems on their benchmarks.

### Manual vs Hermes-Assisted Formalization {#sec:manual_vs_hermes_assisted}

No controlled human-time experiment is included, so the manuscript does not report speedups, first-pass error rates, or “weeks versus hours” estimates. The defensible comparison is functional:

| Activity | Researcher-owned path | Optional Hermes contribution | Acceptance owner |
|---|---|---|---|
| Select domain claim and scope | author/reviewer | may summarize | semantic review |
| Write canonical theorem and imports | author/reviewer | may suggest a revision in a full run | canonical source review |
| Establish type/proof correctness | invoke Lean | none | Lean kernel + native receipt |
| Explain proof strategy | write prose | may draft commentary | author/reviewer |
| Assert model/time/cost results | inspect full run | generates observed fields | validated full receipt |
: Division of work between the researcher-owned path and the optional Hermes contribution, with the acceptance owner for each activity.

This allocation is intentionally conservative. Uniform model commentary can reduce blank-page effort, but it also creates new review work: semantic drift, invented library names, missing code fences, and provider-dependent output must be checked. A future comparison should randomize topics, preregister editing-time and semantic-fidelity metrics, and distinguish initial draft, compile repair, and expert review.

### Comparison to Similar Projects {#sec:comparison_similar_projects}

Like a domain library such as PhysLean, FEP_Formal makes definitions
available for reuse. Its {{total_topics}} topic records add a review of
how closely the selected theorem matches its scientific motivation.
Proof assistants and tools such as Lean Copilot [@song2025copilot]
can help discharge a chosen obligation. A domain reviewer must still
judge whether the chosen statement expresses the intended claim.

### State-Space Models, Domain-Specific Languages, and Generalized Notation {#sec:gnn_dsl_complementarity}

Tools such as pymdp [@heins2022pymdp] and Generalized Notation
Notation (GNN) [@smekal2023gnn] describe or run particular models.
The GNN interface provides an example of the steps needed to connect
such a model to a formal result.

1. `FEP.GnnDocument` defines the document structure and a decidable
   validity predicate. `FEP.GnnDenotation` interprets a discrete
   document with a conforming numerical payload as a finite generative
   model. Its Boolean example gives the same model as a hand-written
   Lean definition. `FEP.GnnContinuous` treats a selected linear Gaussian
   family.
2. `FEP.GnnRenderStatements` compares matrix layouts for discrete
   targets. If a target faithfully emits the payload in the specified
   layout, its tables agree with the probabilities of the denoted
   model. This leaves the faithfulness of an actual renderer as a
   separate obligation.
3. A rollout with the prescribed initial law and transition update
   agrees with the corresponding kernel power. Applying this result
   to an executable requires evidence that each implementation step
   satisfies that update.

The `fep-formal bridge` commands record source identities. Numerical
comparisons [@sec:gnn_semantic_audits] test selected examples. The
conditional Lean statements concern the encoded tables and dynamics.
They do not certify arbitrary generated programs.

### Our Approach vs GPT-4-Class Direct Lean Generation {#sec:gpt4_direct_comparison}

The project has not run a controlled direct-generation baseline, so it does not claim a higher compile rate than a named frontier model. Its architecture embodies a testable hypothesis: separating deterministic theorem ownership from stochastic review should reduce run-to-run drift and make provenance easier to audit.

A valid future baseline would hold the topic statement, toolchain, Mathlib pin, prompt budget, number of repair attempts, and human-review budget fixed. It would report at least:

- syntactic extraction rate;
- warning-free and `sorry`-free compile rate;
- theorem-statement preservation;
- semantic disposition under blinded expert review;
- time and token cost; and
- reproducibility across multiple model seeds or provider runs.

Without those controls, comparing a curated catalog's native compile rate to one-shot generated code would conflate authorship with verification.

### Quality Metrics {#sec:comparative_quality_metrics}

The publication metrics are deliberately split:

| Metric family | Current source |
|---|---|
| roster, areas, maturity tags | generated `topics.yaml` |
| semantic breadth/depth | `docs/formalism-coverage.md` |
| declaration/import counts | parsed canonical Lean source |
| native compile/warning/`sorry` outcomes | validated `output/native-verification.json` |
| Hermes success, model, retries, tokens, latency | validated full report only |
: Publication metric families and the source each is currently drawn from.

The native compile rate rendered for this source state is `{{compile_rate.total}}`; its evidence kind is `{{verify.evidence_kind}}`, warning count `{{verify.warning_count}}`, and claim-ready predicate `{{verify.claim_ready}}`. Full Hermes/OpenGauss claim readiness is separately `{{full.claim_ready}}`. These values are not interchangeable, and a false predicate is a result rather than a placeholder for a preferred headline.

### Time Comparison {#sec:time_comparison}

Native duration is measured by the receipt (`{{verify.duration_seconds}}` seconds for its exact roster and environment). No cross-person manual baseline is available. Full-model duration is reported only when a current full receipt is claim-ready. This avoids turning hardware-, cache-, network-, and provider-specific observations into general productivity claims.

### Implications for Active Inference Practitioners {#sec:implications_for_active_inference_practitioners}

One practical check is to run the repeated-bit experiment and inspect
the belief entering the second reading. If an implementation returns
two bits of gain, first check whether it reports the sum of marginal
gains or the gain conditioned on the observed history. The expected
values for both calculations are available in [@sec:adaptive_transcript].
A discrepancy can identify a change in the objective as readily as
an implementation error.
