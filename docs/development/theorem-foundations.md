# Theorem foundations and executable decisions

When a theorem uses classical choice, first ask whether its statement
already depends on it. A proof rewrite can remove a dependency introduced
by the proof. Changing an imported representation can be much more costly.
Check the statement, the proof and the executable code separately.

## Run the inventory

Use the [pinned Lean workspace](../../lean/README.md) with its dependencies
prepared. From the repository root run

```sh
uv run python specs/theorem-foundations/test_profiles.py
uv run python specs/theorem-foundations/audit.py
```

For a shorter library-only pass, add `--scope library` and use a separate
output path. This omits the independent research probes. The ordinary native
Lean CI job runs the complete pass and keeps `theorem-foundations/` in
`native-formal-evidence`. The existing formalism audit and native topic
receipts remain independent checks.

The [driver](../../specs/theorem-foundations/audit.py) writes
`output/theorem-foundations/inventory.json` and `theorems.csv`. The JSON
retains file digests, pins, module and exclusion maps and one row per Lean
theorem. In the CSV, sort by `source` and `line` to review a file. For a
targeted search try

```sh
uv run python - <<'PY'
import json
from pathlib import Path

report = json.loads(Path("output/theorem-foundations/inventory.json").read_bytes())
for row in report["theorems"]:
    if row["line"] and not row["internal"] and row["choice"] == "proof-only":
        print(row["source"], row["line"], row["name"])
PY
```

## Which declarations count

The [Lean collector](../../specs/theorem-foundations/Inventory.lean) reads
the compiled declarations of each module. It asks Lean for the same transitive
axioms as `#print axioms`. It also unions the dependencies of the constants
in the elaborated statement. The collector retains private theorems,
instances stored as theorems and generated helper theorems. A missing source
location stays blank. A location can belong to generated code, so the
headline count is a kernel declaration count. Key rows by module and full
name, including any private name prefix.

The library pass checks the canonical projections and builds the root and
all FepSketches modules. Each formal source and its projected copy count
once. The [research compiler](../../specs/theorem-foundations/research.py)
builds live Lean files under `specs/` and `tests/` in dependency order in a
temporary directory. This includes positive test fixtures with named proofs.
At most two independent modules compile together. A feasibility study that duplicates names in a later canonical
module gets its own import environment. The inventory lists the paths and
reasons for archived evidence, retained generator outputs, intentional
rejections, templates and the inventory driver. Lake configuration, external libraries and snippets embedded in prose are outside
this source population. Do not use this count as a count of scientific claims.

## Read the logical profile

| Field | Meaning |
| --- | --- |
| `axioms` | Complete transitive set for this compiled declaration. |
| `statement_axioms` | Dependencies already present through constants in the type, including implicit arguments. |
| `foundation` | `axiom-free`, `extensional` for a nonempty subset of `propext` and `Quot.sound`, or `classical` for any use of `Classical.choice`. |
| `choice` | `absent`, `statement` or `proof-only`. The last is a candidate for a simpler proof. |
| `conclusion` | Syntactic head of the result after leading binders. Aliases need not reduce to their logical form. |

The same [three-axiom policy](../../src/fep_formal/verification/formalism_audit.py)
applies to every theorem. Unapproved axioms, including `sorryAx`, fail
the run. A newly declared project axiom also fails even if unused. Logical
hypotheses remain part of each theorem. Dependencies describe these proofs
and this toolchain. They establish no lower bound on the axioms necessary
for a different proof. In particular, an arithmetic tactic can introduce
choice through well-founded recursion.

## Read the computational evidence

Lean erases proofs in `Prop`. Even a choice-free proof of `∃ a, P a` need
not provide an executable function that returns such an `a`. Read
`realization` first. The inventory records a separately checked program as
`certified-policy`. It flags syntactic existential conclusions, unique
existence and nonemptiness as `existence-in-prop` and a top-level disjunction
as `disjunction-in-prop`. The other proofs receive `proof-only`. These
last three categories carry no program certificate in this audit. A theorem
in any category may have an implementation elsewhere. The `choice` column
independently records where a classical dependency first appears.

Then inspect what the theorem actually mentions. The `definitions`
column records project definitions mentioned directly in the statement.
The [collector](../../specs/theorem-foundations/Inventory.lean) checks the
noncomputable attribute and Lean compiler intermediate representation (IR).
It leaves external declarations, erased results and missing IR distinct.

| `execution` | What was checked |
| --- | --- |
| `verified-plan` | A designated theorem about the executable policy below, with compiled plan code and a choice-free proof. |
| `compiled-reference` | At least one directly mentioned project definition has non-erased IR. |
| `noncomputable-reference` | A directly mentioned definition is marked noncomputable and no compiled project reference was found. |
| `mixed` | The statement mentions both compiled and noncomputable definitions. |
| `unresolved` | Definitions occur, but the available metadata supplies neither positive signal. |
| `no-project-definition` | No project definition occurs directly in the statement. |

A reference can occur in a hypothesis. Inspect the individual symbols before
using a theorem to justify a program. IR alone does not certify an end-to-end
solver, termination cost, numerical stability, or the availability of a witness.
A missing implementation does not prove noncomputability.

## A controller with an executable witness

[ExactControl.lean](../../specs/theorem-foundations/ExactControl.lean) combines
the [finite count minimizer](../../specs/finite-map-information/FiniteMAP.lean)
with the [depth-indexed policy tree](../../src/fep_formal/formal/policy_tree.lean).
Each first action has a fee and a row of terminal decision costs for each
report. All costs use a common integer scale. The planner minimizes each row,
adds the fee and chooses the first action with the lowest total. Ties follow
the supplied list order. The first listed action ensures a nonempty menu.

`Problem.certified` returns a tree together with admissibility and optimality
against **every** competing admissible depth-two tree. The implementation
reads the report before choosing the second action. In the sensor example
the blind option costs two units. A sensor priced at one wins, a price of two
ties and selects the blind option, and a higher price loses. Lean checks
these cases and both report branches during compilation. The audit also
runs the certified unit-price controller and checks the transitive axioms
of both definitions. It requires `plan` to have no axioms and allows only
`propext` for `certified`. Arbitrary real
objectives, infinite action domains and continuous-belief optimization
require their own realization arguments.

## Stability under estimation error

[PlanStability.lean](../../specs/theorem-foundations/PlanStability.lean)
compares two cost tables on the same menu and ordered list of reports.
Write `p` for the model used to plan and `q` for the model used to bill the
decisions. All costs and error allowances must have a common scale.

A certificate `Upper p q f d` bounds each fee in `p` by the corresponding
fee in `q` plus `f`. Each allowed cost in report `y` is bounded by the
corresponding cost plus `d y`. Only listed actions and reports require
bounds. The total allowance is the fee error plus the sum of the row
errors. Repeated reports contribute repeatedly.

With both a forward and a reverse certificate, let `B` be the sum of their
allowances. The two directions may differ.

- `deployment_regret` proves that the bill in `q` for the plan chosen in
  `p` is at most the bill for any admissible competitor in `q` plus `B`.
- `marginCheck` evaluates the nominal first-action scores. If each distinct
  alternative costs strictly more than the chosen score plus `B`,
  `initial_stable` proves that both models select the same initial action.
  The contingent response may still change.
- `StabilityExample.tight` starts with tied fees of one. Changing the
  fees to two and zero reverses the decision. The regret is exactly two,
  equal to the combined error allowance. In the reverse direction a gap
  of two is insufficient to guarantee stability at an allowance of two.

The runtime check accepts an allowance of one on the separated example
and rejects two. Lean also checks that `budget` and `marginCheck` have no
axiom dependencies. A model user must justify the error bounds separately.

## Follow a model variable to a proof

The [linker](../../specs/theorem-foundations/links.py) reads the existing
[ontology bindings](../../specs/ontology-gnn/README.md) through the packaged
bridge. It joins each relation to a public, source-located theorem using both
the Lean module and the full declaration name. The audit rejects stale source
bindings, duplicate assignments, wrong-module matches and inconsistent
GNN resolutions. It records both source revisions and the binding digest.

Open `output/theorem-foundations/ontology-links.json` to inspect
`relations` and `variables`. Each relation includes the reviewed scope and
formal dependency profile. Variable identities include the model. For
example, `F` means variational free energy in the finite example and a
state transition matrix in the continuous example. The former has reviewed
links and the latter remains unresolved in this vocabulary.

| Variable status | Interpretation |
| --- | --- |
| `linked` | Both vocabularies agree and a reviewed relation identifies a theorem. |
| `undeclared` | The label is absent from the declared vocabulary. |
| `unresolved` | The vocabulary lists the label without a reviewed ontology ID. |
| `reader-mismatch` | The ontology ID exists but the GNN reader does not agree. |
| `resolved-without-theorem` | Both sides agree on an ID without a reviewed theorem for this label. |

The variable table preserves unresolved annotations. A link documents the
stated relationship only. It does not prove model correctness or turn a
theorem that mentions a compiled definition into an executable solver.

## Review dependency changes

The [limits](../../specs/theorem-foundations/choice-limits.json) protect
source-located, non-internal declarations that avoid choice and record
the remaining reviewed proof-only uses. CI rejects the loss of a protected
declaration, a new use of choice in its proof or statement, or an unreviewed
proof-only dependency. The global axiom ceiling also covers internal helpers
and declarations without source positions.

For example, the [finite decision proofs](../../specs/finite-map-information/README.md)
use addition and cancellation to avoid a path to choice through arithmetic
automation. In the [carrier obstruction](../../src/fep_formal/formal/compositions/finite_reference_agent.lean),
three distinct blanket states suffice. A Boolean inverse must send two of
them to the same value, contradicting injectivity.

First try eliminating `Nonempty` into a proposition, passing an explicit
witness, replacing automation with a direct arithmetic lemma, or providing a
decidable finite search. If the set of protected names genuinely changes,
produce a separate proposal with `--propose-limits --output output/proposal`.
Inspect the differences by theorem and replay the full check after reviewing
the policy file. A proposal cannot satisfy the CI check.
