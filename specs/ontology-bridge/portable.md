# Use the ontology exchange and trace offline

Copy the pair from [`docs/mathematical-positioning/`](../../docs/mathematical-positioning/README.md)
into one directory with a trusted copy of [`read_trace.py`](read_trace.py).
The reader needs only Python 3.11 or newer and its standard library.
The [offline map](../../docs/mathematical-positioning/mathematical-map.html#ontology)
offers both downloads under **Download the portable data**.

- [`formal-exchange.json`](../../docs/mathematical-positioning/formal-exchange.json)
  is the [original exchange](fixtures/formal-exchange.json)
  (`active-inference-ontology/formal-exchange/v1`). It carries selected v5
  terms, GNN declarations, producer and input digests, and eight finite examples.
- [`ontology-trace.json`](../../docs/mathematical-positioning/ontology-trace.json)
  (`fep-formal/ontology-trace/v1`) adds FEP_Formal's
  [link policy](links.yaml), Lean statements, enclosing variables, owner
  digests and the interpretation of the examples.

Keep both as regular files of at most 256 KiB each. Preserve every byte,
including line endings. Obtain the trace SHA-256 independently from
a trusted manifest or reviewed FEP_Formal revision. Store the 64 lowercase
hex digits in `TRACE_SHA256`. Hashing a received copy alone cannot establish
trust. Each query verifies the trace first, then checks the exchange against
`policy.exchange_sha256` from that trace.

This revision expects
`3d821257394fe2c722171976a044226d578a01349a1c79fb028b86912f327d43`.
Use this value only if you trust this copy of the guide independently of
the download. On any update verify the digest against the reviewed revision.

## Query one exact identifier

Run these examples in that directory. Pass `--expect-sha256` once and use
one exact selector per call. The reader prints JSON on success and exits
with status 2 and no result for a digest mismatch or unknown identifier.

```sh
lookup_ontology() {
  python3 -ISB read_trace.py . --expect-sha256 "$TRACE_SHA256" "$@"
}
lookup_ontology --term term-bayesian-surprise
lookup_ontology --declaration FEP.DecisionRisk.bayesReverse_joint
lookup_ontology --label ExpectedFreeEnergy
```

For Bayesian surprise, both published definitions in `vocabulary` remain
`null`. The term query also returns the interpretation in `links` and every
linked declaration. The reverse query returns just the named statement and
links to Bayesian inference, likelihood and posterior.

For `--label`, use exact case and inspect `gnn_match`. Only `linked` returns
vocabulary and declarations. A reviewed absence is an explicit policy entry.

| Label | `status` | `term_id` | Meaning |
| --- | --- | --- | --- |
| `ExpectedFreeEnergy` | `linked` | `term-expected-free-energy` | Selected term |
| `ExpectedFreeEnergyPerPolicy` | `unresolved` | `null` | Declared with a null value |
| `GeneralizedFreeEnergy` | `absent` | `null` | Missing from `gnn.declared` |
| `Action` | `outside-selection` | `term-action` | Resolved ID outside the policy's links |

`ExpectedFreeEnergy` returns eight coarse-minus-fine gaps in `illustrations.EFE`.
Each is `log(ratio) / denominator` nats for one policy and one future step.
Query `--declaration FEP.GeneralizedInference.common_future_minimum` for
`joint_policy`, a two-policy comparison with a habit prior from FEP_Formal.

## Bind GNN model annotations

A GNN document's `ActInfOntologyAnnotation` section can be joined through
the same verified pair. From the FEP_Formal checkout, run:

```sh
python3 -m specs.ontology-bridge.annotations path/to/model.md . \
  --expect-sha256 "$TRACE_SHA256" [--gnn-root /path/to/GNN]
```

The report lists every variable with its exact label status, linked term
and FEP declarations. With `--gnn-root`, it also verifies the GNN checkout's
pinned ontology bridge and reports label drift. See the
[annotation-evidence section](README.md#bind-a-gnn-documents-ontology-annotations)
for the status and read-only boundaries.

## Check the structure in another language

Use the [trace schema](ontology-trace-v1.schema.json) with a JSON Schema
Draft 2020-12 validator. All references are local. Each declaration has
a qualified name and a one-based source coordinate whose meaning depends
on the owner. Topic IDs, roles, policy references and rational strings
have bounded formats. The schema leaves the selection size and digest
values to the reviewed revision.

Run the [schema checks](check_trace_schema.py) from the FEP_Formal checkout
with the optional validator in its own environment.

```sh
uv run specs/ontology-bridge/check_trace_schema.py
```

Check the original exchange against `schemas/formal-exchange-v1.json`
in the ontology checkout. Decode both as UTF-8 and reject duplicate keys,
floating-point tokens (including `1.0` and `1e0`) and non-finite numbers
before validation. Use a validator with date checking and ECMAScript
lookahead support. The trace limits line numbers to the range 1 through
2⁵³ − 1 so they remain exact in JavaScript.

FEP_Formal limits each state, report and cell alphabet to 1–16 entries.
Input masses use at most 16 characters, certificate ratios at most 7,400.
These bounds belong to this reader and replay profile. The general
exchange schema leaves the selection and those limits to the consumer.
This profile expects 64 declared GNN labels, 17 resolved. Each spelling
must match `[A-Z][A-Za-z0-9]+` in full.

The reader checks dimensions, mass spelling and the null-posterior rule.
[Replay](replay.py) checks reduction, normalization, support and arithmetic.
Use the reader with the trusted digest as well as the schemas to check file
sizes, byte identity, statement hashes and cross-file references.

## Reproduce the binding

Use the full parsed `trace` before expanding GNN labels or filtering rows.
The [model](../../src/fep_formal/methods/model.py) preserves list order and
hashes the compact UTF-8 JSON without a trailing newline.

```python
import hashlib
import json

policy = trace["policy"]
reviewed = {k: v for k, v in policy.items() if k != "bindings_sha256"}
bound = {
    name: [row["source_owner"], row["statement"], row["namespace_variable_context"]]
    for name, row in trace["declarations"].items()
}
payload = {"policy": reviewed, "declarations": bound}
raw = json.dumps(payload, ensure_ascii=True, sort_keys=True, separators=(",", ":"))
if hashlib.sha256(raw.encode("utf-8")).hexdigest() != policy["bindings_sha256"]:
    raise ValueError("ontology binding mismatch")
```

Read `statement` with `namespace_variable_context`. The full trace digest
also covers owner hashes and coordinates. `source_line` locates the `theorem`
or `lemma` keyword. Count from 1 according to `line_coordinate_kind`.
For `formal_resource_file`, count in the `.lean` file. For
`canonical_topic_body_literal`, count within the selected Lean string in
the Python owner's `BODIES` mapping. The reader never opens owner paths.

## Regenerate and review

For an [exchange update](README.md#reproduce-the-checks), emit a candidate in
the ontology checkout with a fresh bytecode cache path.

```sh
work="$(mktemp -d)" || exit 1
candidate="$work/formal-exchange.json"
.venv/bin/python -B -X pycache_prefix="$work/cache" -m scripts.formal_exchange > "$candidate" &&
  .venv/bin/python -B -X pycache_prefix="$work/cache" -m scripts.formal_exchange --check "$candidate"
```

Check the candidate against `schemas/formal-exchange-v1.json` in that checkout.
Review terms, GNN matches, scopes, owners, statements and variables before
updating the fixture and pins. Regenerate from the prepared FEP_Formal root.

```sh
out=docs/mathematical-positioning
uv run --locked python specs/openai-math-methods/generate_package_methods.py
uv run --locked python specs/ontology-bridge/replay.py
uv run --locked fep-formal --project-root . methods export --output-root "$out"
uv run --locked fep-formal --project-root . methods check --output-root "$out"
```

Review the [exporter](../../src/fep_formal/methods/projection.py) output and run
[the reader tests](../../tests/test_read_ontology_trace.py). Record the trace digest
independently. Preserve the [CC BY 4.0 attribution](README.md#attribution) and scope.

The reader checks digests, shapes and links. It does not replay arithmetic,
derive lexical matches or run Lean. Topics provide reading context. No link
establishes equivalence or a scientific dependency. For compiler evidence,
use the [native audit](README.md#trace-a-term-through-a-native-declaration-audit).
