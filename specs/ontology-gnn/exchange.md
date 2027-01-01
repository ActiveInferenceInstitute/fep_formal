# Replay a finite ontology exchange

Start with one asymmetric sensor. The second report has probability
$13/24$. Given that report, the three state probabilities are $3/13$,
$6/13$ and $4/13$. Inspect the prior, channel, posterior and exact score
certificates together.

```bash
uv run python specs/ontology-gnn/exchange.py \
  --example overlap-asymmetric --term-id term-epistemic-value
```

This checkout command checks all eight cases before selecting a view.
Omit the selectors for the coverage summary. The example and term
selectors are independent. Choosing both together does not assert that
the theorem describes that example. Use the [packaged query](README.md)
for the wider crosswalk from an installed wheel.

## Follow the arithmetic

- Each state has a row of report probabilities and a row of cell
  probabilities. Cells may overlap. Multiply the predictive law by each
  kernel, then reverse it using Bayes' rule. A zero-mass report has no
  posterior. An empty cell has no identifiable reverse row. Both appear
  as `null`. Neither the prediction nor the candidate may use an empty cell.
- The [checker](finite_scores.py) compares the induced report marginals
  before and after the lift. It works with rational probabilities and a
  joint slice whose mass can be less than one. Normalizing that slice
  would discard evidence from the observed cost.
- Each case has fine and coarse VFE, EFE and GFE scores, three
  coarse-minus-fine differences, four information or divergence components
  and a mean posterior-to-prior KL. That gives 14 checks per case.
  The certificate represents $\log(r)/d$ nats. For a reconstructed
  sum of weighted logarithms, clear all rational weights and the supplied
  denominator with one common multiple, then compare rational products.
  No floating-point tolerance enters this check.
- Compare `overlap-blind` with `overlap-revealing`. Both produce a fair
  report. The first leaves the prior intact and has zero information gain.
  In the second the report determines the state and the gain is $\log 2$.
  A marginal distribution alone cannot make that distinction.

[The replay](exchange.py) accepts the unmodified, digest-pinned example
set only. Its small arithmetic bounds apply to these fixtures. It does
not interpret arbitrary input models or establish a general Lean theorem
about the calculations.

## Trace terms and labels

This summary measures the model crosswalk alone. To see both reviews use
`uv run fep-formal bridge ontology --trace --term-id term-risk`.
All 27 exchange IDs have a [methods review](../ontology-bridge/README.md).

The exchange selects 27 published term IDs. Of these, 18 have at least
one exact [reviewed correspondence](bindings.yaml). The 46 corresponding
rows use 44 distinct Lean symbols. The remaining nine appear in
`term_coverage.unmapped`. For example, a lookup of
`term-kullback-leibler-divergence` has an empty list of bindings.
`term-relative-entropy` is a different identifier. Review the definition
and the Lean assumptions before proposing an additional row.

The packaged crosswalk preserves its two historical sources. In this comparison
[Generalized_Notation_Notation at 92f9ce9](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/blob/92f9ce9159c9702a7d7019c8a560ac70a32dbad3/src/gnn/ontology/ontology-pin.json)
adopts the ontology bridge from `8ae7cd4`. The ontology revision used
to produce the exchange still exports those same vocabulary bytes.
The two [reviewed GNN baselines](README.md) resolve 15 of 64 labels.
The comparison revision and the current W2 reader resolve 17. The finite variables `A` and `D`
gain mappings from `LikelihoodMatrix` to `term-likelihood` and from
`PriorOverHiddenStates` to `term-prior`. The comparison leaves the
execution contract and authors' annotations untouched.

## Verify the sources and Lean evidence

For an offline replay, use the first command. To compare the 13 producer
owners and three GNN files as data, supply both local roots. The paths
below refer to the exchange producer and comparison revision. They are
independent of the historical roots supplied to `check.py`.

```bash
uv run python specs/ontology-gnn/exchange.py \
  --ontology-root ../Active_Inference_Ontology \
  --gnn-root ../Generalized_Notation_Notation
```

The [current GNN reader](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/tree/129df468984f3177376a666112bd39432541de5b/src/gnn/ontology)
and the comparison revision share the three reviewed ontology files.
Pass `--execution-root` to verify those files and the W2 source bindings
in the current reader checkout. It can be used alone or with both roots
above. The comparison and execution paths may point to different checkouts.

```bash
uv run python specs/ontology-gnn/exchange.py \
  --execution-root ../Generalized_Notation_Notation-129df468
```

The output separates `gnn_crosswalk_w2_revision` (historical) from
`gnn_execution_revision` (current). `execution_gnn_owners_checked` counts
the six source owners and three ontology files when the reader is supplied.
Offline it remains zero. File checks do not run a renderer.

To include native evidence, first build the pinned Lean workspace and
choose a fresh receipt path. An existing validated receipt for identical
formal sources also works.

```bash
uv run python scripts/audit_formalisms.py --receipt output/ontology-audit.json
uv run python specs/ontology-gnn/exchange.py \
  --formalism-audit output/ontology-audit.json --term-id term-policy
uv run pytest -q -n 0 --no-cov specs/ontology-gnn
```

The audit option validates the receipt against the live formal owners.
It requires the exact module and a resolved declaration for every
mapped symbol. Each selected binding includes its axioms only when
that check succeeds. For policy, follow
`FEPComposed.PortfolioTarget.average_target` from the reply to the
[portfolio source](../../src/fep_formal/formal/compositions/portfolio_target.lean).
Its scope is narrower than the ontology concept.

## Provenance and refresh

[The unchanged exchange fixture](../ontology-bridge/fixtures/formal-exchange.json) comes
from the Active Inference Institute's
[Active Inference Ontology producer at aaaa4fa](https://github.com/ActiveInferenceInstitute/Active_Inference_Ontology/blob/aaaa4fa0384241a26573dc1e75f829ba84244884/scripts/formal_exchange.py)
under [CC BY 4.0](https://github.com/ActiveInferenceInstitute/Active_Inference_Ontology/blob/aaaa4fa0384241a26573dc1e75f829ba84244884/LICENSE).
Use the [producer's export and comparison procedure](https://github.com/ActiveInferenceInstitute/Active_Inference_Ontology/blob/aaaa4fa0384241a26573dc1e75f829ba84244884/docs/integration/formal-exchange.md)
from a clean ontology checkout, including the separate `--check`
invocation against the generated candidate. Review owner bytes, conventions,
dimensions, support assumptions and ID changes before replacing the
fixture or updating the digests in `exchange.py`. Rerun the tests,
external comparison and native trace. A source match checks the listed
files only. The caller records checkout identity separately.
