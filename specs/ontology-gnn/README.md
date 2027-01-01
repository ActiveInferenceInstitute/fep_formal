# Lean theorems, ontology IDs and GNN annotations

Use this crosswalk to find a theorem by concept or to check what a model
annotation means at the recorded revisions. Try the finite model's
`A=LikelihoodMatrix` annotation from the FEP_Formal checkout.

```bash
uv run fep-formal bridge ontology --label LikelihoodMatrix
```

The ontology resolves this label to `term-likelihood`. Both pinned GNN revisions
declare it but leave its target unresolved. The returned bindings include
`FEP.GnnRenderStatements.statement5DiscreteMatrices_holds`. Its
[Lean statement](../../src/fep_formal/formal/gnn_render_statements.lean)
identifies the table entry indexed by outcome and state with the likelihood
mass indexed by state and outcome, **assuming** discrete conformance and
faithful target tables. Neither a label match nor that conditional theorem
checks a particular renderer's output.

The [finite exchange replay](exchange.md) compares this snapshot with a
later GNN revision that resolves both previously missing labels. It also
checks eight numerical examples and can join the reviewed term IDs to a
native declaration audit. The offline CLI below keeps its original revisions.

## Join the two reviews

```bash
uv run fep-formal bridge ontology --trace --term-id term-policy
uv run fep-formal bridge ontology --trace --label LikelihoodMatrix
uv run fep-formal bridge ontology --trace --symbol FEP.StateResolution.policy_regret_le
```

The [mathematical methods review](../ontology-bridge/README.md) and the
crosswalk describe overlapping but distinct claims. Each term has a
`methods` field for its reviewed mathematical interpretation and a
`crosswalk` array for the model-specific interpretations. The two reviews
supply 120 and 96 term–symbol pairs respectively. Two exact pairs occur
in both. The union has 214 pairs across 51 IDs and 179 distinct Lean
symbols. Every returned declaration names its source owner, location,
statement, enclosing variables and library module. Pass the module to
[the planner](../../docs/development/modular-growth.md).

A term lookup returns the witnesses for that term. A symbol lookup
limits each review to that symbol. A label lookup uses the published
ontology ID and preserves the separate GNN status. A label can have
no declared entry, a declared entry without a target, or a target.
The procedure compares source and export digests and the complete
assignment of declared labels. It never joins on a topic, title or
approximate spelling. The default without `--trace` remains the lighter
model-only query. Reuse a [validated snapshot](../../docs/reference/python/bridge.md)
for repeated Python queries.

The [exchange summary](exchange.md) deliberately measures only the
second review against the 27 terms in the exchange. The nine terms with
no crosswalk row all have a methods review, including `term-risk`.
The [control example](control.md) uses both libraries to bound regret from
grouped scores. It covers [continuous actions with no minimizing choice](control.md#an-unattained-minimum-on-a-continuous-action-space). A query itself does not compile a declaration.

## Look up a result

Run the command without a selector for the whole table. Use at most one
exact, case-sensitive selector per query.

```bash
uv run fep-formal bridge ontology
uv run fep-formal bridge ontology --term-id term-belief-updating
uv run fep-formal bridge ontology --symbol FEPComposed.MultivariateFilter.recovery_zero_iff
uv run fep-formal bridge ontology --label Habit
uv run fep-formal bridge ontology --label ContinuousHiddenState
```

The response separates reviewed `bindings`, observed model `annotations`
and per-label resolution in `labels`. An ontology lookup can find a theorem
even if the term has no declared GNN label. A label lookup can find an
annotation even if it has no published target. A name absent from the
crosswalk and both model annotation lists can be unknown here while still
existing elsewhere in a source repository.

For example, [packet replay](../../src/fep_formal/formal/packet_fusion.lean)
and [chronological filtering](../../src/fep_formal/formal/compositions/multivariate_filter.lean)
both use `term-belief-updating`. Packet replay updates a fixed hypothesis
law with newly arrived weights. Chronological filtering advances a hidden
state through a transition before each observation. A shared ID permits
finding both results without assuming the operations commute.

## Read a binding

[bindings.yaml](bindings.yaml) uses strict JSON syntax within YAML.
A row is keyed by the pair `(symbol, term_id)`. The module is the actual
Lean declaration owner. For catalog entries it is the generated family
module, with the reviewed assumptions and dispositions in
[theorem maturity](../../config/theorem_maturity.yaml). Other owners come
from the [formal manifest](../../src/fep_formal/formal/manifest.py).
Each `scope` states the part of the theorem relevant to the concept.

The reviewed selection covers 93 theorem names and 42 ontology IDs in
96 rows. One theorem about faithful tables covers four distinct fields.
The 31 catalog theorems give examples from every catalog family. The other
62 theorem names come from foundations and compositions. The crosswalk
leaves uncited declarations and concepts unclassified.

| Relation | What the reviewer is claiming | Example |
| --- | --- | --- |
| `represents` | The theorem identifies a representation or checks a model field. | The C vector carries a normalized outcome preference law. |
| `specializes` | The theorem establishes a law for a particular mathematical interpretation of the concept. | Under full support, one-step expected free energy equals risk plus ambiguity. |
| `applies` | The concept plays a role in a result with a separate conclusion. | A common action minimizes expected loss for all positive-probability completions exactly when recovering the missing reading has zero decision value. |

These are editorial relations directed from a theorem to a published term.
They assert neither full semantic equivalence nor a proof dependency.
The reviewed source has no definitions for `term-current`,
`term-partially-observed-markov-decision-process`,
`term-solenoidal` and `term-time`. Their `represents` rows describe only
the Lean construction.

For policy comparisons, check the particular cost, support, horizon and
policy class. A finite one-step EFE minimizer and a stationary policy for
a charged average cost have different objectives. Likewise, the real-valued
[finite KL convention](../../src/fep_formal/formal/finite_information.lean)
returns one on disjoint Boolean point masses, whereas measure KL can be
infinite. An ontology ID does not reconcile these conventions.

## Which identifiers travel between repositories?

The `sources` object records repository names, commits and SHA-256 digests
for the files used in each comparison.

| Source | Reviewed files and role |
| --- | --- |
| [Ontology snapshot](https://github.com/ActiveInferenceInstitute/Active_Inference_Ontology/tree/8ae7cd4bbf15c62954419ec55d04055c1d828956) | `ontology.source.json` supplies stable IDs, spellings, definitions and aliases. `ontology.json` exports the same term records. `GNN/declared-labels.json` records the reviewed vocabulary and `GNN/act_inf_ontology_terms.json` resolves labels. |
| [GNN snapshot](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/tree/7b484f20184d3bdba6939731cdf7239d17cd8002/src/gnn/ontology) | `act_inf_ontology_terms.json` declares labels. `ontology-pin.json` identifies the ontology revision used for the bundled `active_inference_ontology_terms.json`. |
| [Historical GNN reader used to construct the crosswalk](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/tree/16188499178b1c6249eb16315900a8961108b850/src/gnn/ontology) | The same three files are byte-identical to those in the reviewed GNN snapshot. The [current W2 reader](../gnn-bridge-w2-source-custody/source-pin.json) is checked separately in the [exchange replay](exchange.md#verify-the-sources-and-lean-evidence). |

The ontology export has 429 published term IDs. The two GNN snapshots
bundle an [earlier ontology bridge](https://github.com/ActiveInferenceInstitute/Active_Inference_Ontology/blob/ad808b12d51ec990227d52c528f62db36dfd54bc/GNN/act_inf_ontology_terms.json).
Of 64 declared labels, the reviewed ontology resolves 17 and the bundled
bridge resolves 15. These counts describe the snapshots, independent of
whether the two example documents use a label.

- `term_id` is the stable ontology identifier. `term` preserves the exported spelling.
- `gnn_labels` lists every declared label the reviewed ontology resolves to that ID.
- `gnn_resolved` retains the labels both GNN copies also resolve to the same ID.
- `LikelihoodMatrix` and `PriorOverHiddenStates` resolve only in the reviewed
  ontology. Both sides already resolve `LikelihoodMapping` and `Prior` to
  those respective IDs. The recorded annotations preserve their exact spelling.
- Use `declared` to distinguish an unresolved label from one absent from
  the vocabulary. The declared `obo:ACTO_*` and `obo:TEMP_*` values are
  local placeholders. The crosswalk uses only published `term-*` IDs.

The `gnn_ontology_commit` field names the ontology revision bundled by GNN.
The derived `vocabulary` and `models` fields preserve the resolution distinction.
The two model inputs contribute their literal `ActInfOntologyAnnotation`
entries. Counts below are by variable.

| Emitted model | Variables | Resolved by ontology | Resolved by both GNN copies | Outside declared vocabulary |
| --- | ---: | ---: | ---: | ---: |
| [Finite Boolean](../gnn-bridge-p1-finite-spike/gnn-input/FepLeanSymmetricBool.md) | 12 | 9 | 7 | 0 |
| [Scalar continuous OU](../gnn-bridge-p4b-continuous-emission/gnn-input/FepLeanContinuousOU.md) | 9 | 1 | 1 | 6 |

In the finite model `Habit`, `NextHiddenState` and `PolicyVector` are
unresolved on both sides. In the continuous model only `Time` resolves.
`StateTransitionMatrix` and `ObservationMatrix` are declared but unresolved.
The other six labels are undeclared. The symbol `F` names variational free
energy in the finite model and the state transition matrix in the continuous
one. Always retain the model and variable together.

The [continuous denotation example](../../src/fep_formal/formal/gnn_denotation_continuous.lean)
uses a separate two-axis document and reads precision from prior covariance.
Its theorem does not interpret the OU input's decimal dynamics. See the
[bridge contract](../../docs/design/gnn-bridge/bridge-contract.md) for
the distinction between denotation, rendered artifacts and execution.

## Verify and update

The default check needs only this checkout. It checks declaration ownership,
row order, label sets, the local emitted annotations and agreement with
the sealed package data. It does not compile Lean or fetch external files.

```bash
uv run python specs/ontology-gnn/check.py
```

For the external check, supply all three local roots together. The command
compares file bytes and parses the exports as data without running sibling
code. The `--w2-root` argument refers to the historical `16188499` checkout.
The example paths name local directories.

```bash
uv run python specs/ontology-gnn/check.py \
  --ontology-root ../Active_Inference_Ontology-current \
  --gnn-root ../Generalized_Notation_Notation-current \
  --w2-root ../Generalized_Notation_Notation-16188499
```

To revise a binding, compare the Lean statement with the published term,
review its scope and update the ordered rows. For a source revision change,
review the commits and every listed digest first. If the GNN copies diverge,
the current checker requires a separate review of the two resolutions.
Add `--write` to the three-root command to derive `vocabulary`, `models`
and the packaged `src/fep_formal/data/ontology-gnn.yaml`. Review the diff and
update the reviewed digest in [bridge operations](../../src/fep_formal/bridge/operations.py)
before rerunning both checks without `--write`. The source records are
specific to this correspondence table and leave existing execution pins
and receipts unchanged.
