# Growing the formal library

Use this guide when choosing where a result belongs, estimating the cost of
a change or connecting a model annotation to a proof. The
[architecture](architecture.md) describes the package boundaries.
[Source ownership](source-ownership.md) identifies each editable input.

## Follow one change

Suppose the target inventory rule changes. Start with its
[canonical Lean source](../../src/fep_formal/formal/compositions/portfolio_target.lean).
Ask for a plan before regenerating the workspace.

```bash
uv run python scripts/_maint_build_formal_modules.py \
  --plan src/fep_formal/formal/compositions/portfolio_target.lean --compact
```

Read `dependencies` for what this module uses and `affected` for what
imports it, directly or indirectly. Both include the target, with
prerequisites first. At the reviewed revision this query gives **36**
modules in the first list and just **two** in the second. The second
module is the `FepSketches.composed` entry point. A downstream caller
that imports a narrower leaf avoids this dependency unless it actually
uses the changed source.

A plan accepts several exact names. The following selectors address a
family directly by topic ID and a composition by module name.

```bash
uv run python scripts/_maint_build_formal_modules.py \
  --plan fep-001 FepSketches.compositions.portfolio_target --compact
```

Topic IDs, registered family Python paths, canonical formal paths, projected
Lean paths and qualified `FepSketches` names resolve through the owner's
inventory. Paths are relative to the repository root. An unknown target,
unknown local import, import cycle or dependency on a whole-library
aggregate stops the plan. Omit `--compact` to include both adjacency maps.
The planner reads canonical sources and renders the generated shards in
memory. It neither repairs stale copies nor starts Lean. It covers local
library modules. External Mathlib changes, downstream consumer files under
`specs/`, tactics and toolchain changes need their own checks.

After editing, regenerate the relevant projections and build the selected
consumers. Here the aggregate imports the changed leaf.

```bash
uv run python scripts/_maint_build_formal_modules.py
uv run python scripts/_maint_build_formal_modules.py --check
(cd lean && lake --wfail build FepSketches.composed)
```

For family body changes also run the
[topic and family generators](../../scripts/README.md).
The writers keep the timestamps of byte-identical targets. The checks
still compare every expected output. Use the [check tiers](../../CONTRIBUTING.md#check-tiers)
for integration. A focused build cannot establish full catalog acceptance.

## Pick an owner

| Change | Edit first | Keep separate |
| --- | --- | --- |
| A catalog theorem proxy | A registered [family body](../../src/fep_formal/catalogue/bodies/AGENTS.md) and the [semantic review](../../config/theorem_maturity.yaml) | Topic IDs, assumptions, nearest results and scientific links each have a review obligation. |
| A reusable carrier or lemma | A foundation and the [formal manifest](../../src/fep_formal/formal/manifest.py) | Prefer a narrow public interface. A widely imported foundation propagates changes to many users. |
| A theorem combining existing results | A [composition leaf](../../src/fep_formal/formal/compositions/README.md) with its own namespace | Import only the relevant families and foundations. Keep the aggregate generated. |
| A scientific claim linking two topics | The [authored relation ledger](../../config/formalism_relations.yaml) | A theorem-backed edge must name a qualified witness with the required endpoints. |
| A term or model correspondence | A [reviewed crosswalk row](../../specs/ontology-gnn/README.md) with a qualified symbol, canonical term ID and scope | Neither a shared label nor a build dependency supplies a scientific relation. |

For the series, belief, market and portfolio extensions, the
[independent review inventory](../../tests/_support/series_review.py)
records the exact module, namespace, theorem names and statement digest
once. The tests derive resource, namespace and count expectations from
that review and compare them with the production manifest and parsed
declarations. Never regenerate the review from the candidate to dismiss
a failure. Review the binders and assumptions first.

## Find the model behind a theorem

```bash
uv run fep-formal bridge ontology --label LikelihoodMatrix
uv run fep-formal bridge ontology --term-id term-likelihood
uv run fep-formal bridge ontology --symbol FEP.GnnRenderStatements.statement5DiscreteMatrices_holds
```

The first query finds the finite model's variable `A`. The term query also
finds the alternate declared label `LikelihoodMapping`. The theorem query
recovers four correspondences with different scopes. Each binding includes
a `module` that can be passed to `--plan`. Use the
[crosswalk guide](../../specs/ontology-gnn/README.md) for source comparison,
the [W2 contract](../design/gnn-bridge/README.md#source-pin-and-conformance-job)
for emitter custody and the [formal audit](../../scripts/audit_formalisms.py)
for Lean evidence. Those checks answer different questions.

Use `bridge ontology --trace --term-id term-policy` to view both the
methods review and the crosswalk. The [state resolution example](../../specs/ontology-gnn/control.md)
uses two narrow imports to connect a foundation to an application.
The planner covers library modules, so check this downstream file separately.

## What will limit growth

The following figures describe the reviewed source snapshot. Recompute
the inventory using the planner and [generated coverage](../formalism-coverage.md)
after a structural change.

| Observation | Consequence and design choice |
| --- | --- |
| The planner sees 117 formal modules, 22 generated families and one catalog aggregate. There are 427 local import edges. | Keep the combined build graph separate from coverage's 312 formal-to-formal edges. The latter exclude family shards. |
| The longest local chain has 16 modules. A change to `finite_probability` reaches 127 modules including itself. | Add domain-specific hypotheses and corollaries downstream. Review high-impact edits against both closures before moving declarations. |
| A full mathematical positioning snapshot has 3,604 theorem rows. | Reuse one immutable `MathematicalPositioning` for batches. The first exact lookup builds a lazy per-instance index. Later reads decode only requested rows and return independent values. Discard the model when done. |
| The positioning export already contains two large JSON views alongside the offline page and panels. | Keep exact batch queries in Python. For larger publications split family views behind a versioned index with per-part hashes and test whole-export parity before retiring the existing format. |
| Report, proof and wheel checks bind different owner sets. | Introduce new runtime modules through a [coordinated owner refresh](source-ownership.md#source-owner-roster-expansion). Keep experiments local to their specification until their interface and validation are stable. |

The schema accepts canonical IDs through `fep-99999`. The first 999 use
three ASCII digits, then the suffix grows without extra padding. Numeric
order puts `fep-1000` after `fep-999`. Namespaces and theorem prefixes use
that same suffix. Existing IDs and roster hashes keep their original
spelling. The [boundary tests](../../tests/test_topic_identifiers.py)
exercise mixed widths and synthetic metadata for 16,800 rows. The
[dependency tests](../../tests/test_formal_dependencies.py) exercise
10,000-node graphs. Those tests establish behavior of the readers and
graph algorithms. They do not measure the cost of compiling 16,800 Lean
topics, rendering a manuscript of that size or loading it in a browser.

Before a much larger release, measure fresh and incremental builds,
memory during full exports and actual receipt validation on a representative
expanded family. Require a complete union of disjoint family inventories
before combining any sharded evidence. Keep the compatibility aggregates,
current receipt schemas and complete release gates until a replacement
has demonstrated equivalence on the same source tree.

## Keep repeated work local to one analysis

For a batch of ontology queries, construct one model and pass it to
`inspect_ontology`. Term IDs, topics and qualified theorem names index
the same ordered links. A GNN label keeps its own resolution status.
Each answer is a detached view. Mutating it leaves later queries intact.

```python
from fep_formal.methods import build_mathematical_positioning, inspect_ontology

model = build_mathematical_positioning()
policy = inspect_ontology(model, "term-policy")
for symbol in policy["links"]["term-policy"]["declarations"]:
    print(symbol, list(inspect_ontology(model, symbol)["links"]))
```

The index holds immutable rows belonging to that validated snapshot.
Build another snapshot to observe updated inputs. Opening a wheel still
checks its installed files against its own record.

Two other costs grow with the corpus. The Lean reader scans comment
openers directly when it can exclude quoted names and literals. It uses
the complete lexer on ambiguous input. Both paths preserve line breaks,
character offsets and nested comment boundaries. In the feature map,
each Jacobi rotation affects only two rows and columns. The solver
keeps the largest upper-triangle entry per row, rescanning a row when
its previous maximum could have decreased. Ties still prefer the first
row and then the first column. This preserves the sequence of rotations
and the decimal projection used in the exported documents.

## Measure theorem discovery separately from lookup

Building the mathematical positioning model walks the Lean declarations in
source order. Each source has one local command cursor, one syntax mask for
all its headers, and indexed import and scope directives. Advancing the
cursor visits intervening variable commands once. An individual declaration
still owns the context rows it reports. Retaining a long list of directives
at every declaration can therefore grow with the output size. No cursor
survives a source change.

For a cold measurement run this command in a new process for each sample.
The timer begins after imports. Use the same input checkout and locked
dependencies for every interpreter and compare the analysis hashes first.

```bash
uv run --locked python -IB - <<'PY'
from hashlib import sha256
import json
from pathlib import Path
from time import perf_counter
from fep_formal.methods import build_mathematical_positioning, positioning_neighbors

start = perf_counter()
model = build_mathematical_positioning(Path.cwd())
built = perf_counter()
view = model.as_dict()
analysis = view["theorem_analysis"]
digest = sha256(json.dumps(analysis, ensure_ascii=False, sort_keys=True).encode())
families = tuple(view["feature_embedding"]["vectors"])
first = perf_counter()
positioning_neighbors(model, families[0])
warm = perf_counter()
answers = {family: positioning_neighbors(model, family) for family in families}
done = perf_counter()
assert answers == view["retrieval_candidates"]
print(len(analysis["declarations"]), digest.hexdigest())
print("build", built - start, "first query", warm - first, "batch", done - warm)
PY
```

Use distinct virtual environments when comparing Python versions. Record
the commit and dependency versions alongside the medians. The analysis
digest covers the declaration records. The complete export also includes
the hashes of its validation code, which must change after a parser edit.
Run the full projection checks before accepting a change.
