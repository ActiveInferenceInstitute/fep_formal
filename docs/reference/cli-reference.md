# CLI reference

Use `fep-formal` for all current commands. The package installs `fep-lean`
as a deprecated alias during the
[2.x compatibility period](../development/identity-migration.md).

`methods` and `bridge ontology` support portable installed resources without a checkout. The other
substantive commands are source-checkout-bound and reject a
`site-packages` ancestor or incomplete directory with a structured error. Use
`fep-formal --project-root /path/to/fep_formal COMMAND` when the current process is
outside the checkout.

```text
fep-formal setup       Acquire and build the pinned Lean workspace.
fep-formal preflight   Run read-only full-mode capability checks.
fep-formal verify      Compile canonical catalogue bodies with Lean only.
fep-formal catalogue   Generate deterministic offline artifacts.
fep-formal atlas       Generate or drift-check the offline formalism atlas.
fep-formal dashboard   Generate or drift-check finite numerical witnesses.
fep-formal run         Execute Hermes, Lean, and SQLite verification.
fep-formal topic ID    Execute one topic in full mode.
fep-formal report      Generate the offline catalogue report.
fep-formal bridge      Query ontology bindings or inspect, pin, emit, certify and verify GNN models.
fep-formal status      Read-only evidence-currency report over existing checks.
fep-formal methods     Analyze portable mathematical contracts and visualizations.
fep-formal custody     Census, staged apply and guarded custody refresh.
fep-formal publication-capture  Plan or run bounded publication evidence capture.
```

## Failure envelope

Every verb's operational failure returns exit 1 and one JSON object on stdout:

```json
{"status": "error", "failure_reason": "explanation", "details": {}}
```

`details` retains command-specific context, including an incomplete workflow's
`result` or a native compiler's original `exit_code`. Consumers of the former
flat error payloads must read those fields under `details`. Successful structured
JSON is unchanged. Parser errors remain exit 2; help remains exit 0.
`setup` progress and child diagnostics now go to stderr; its final success line
is unchanged. Direct Python setup and drift-check callers retain their default
text behavior.

Use `bridge ontology` with zero or one of `--symbol NAME`, `--term-id ID`
and `--label LABEL` to [look up annotations and theorems](../../specs/ontology-gnn/README.md).
Add `--trace` to join the two reviews and include qualified Lean statements.
For example, `fep-formal bridge ontology --trace --term-id term-risk`
includes the methods review of outcome risk even though that term has
no separate model crosswalk row.
The optional `--ontology-root PATH` and `--gnn-root PATH` compare vocabulary
owner bytes. Neither argument changes the packaged snapshot.

All other bridge operations require an explicit `--gnn-root PATH`.
The current model interchange contract is v0.7;
`verify-document` was added in contract v0.5. `status` and
`verify-certificate` are read-only; `verify-document` writes a receipt only
with `--receipt PATH`. `pin` and `emit` write receipts; `certify` writes one
only with `--receipt PATH` and is read-only without it. `certify` requires `--results PATH` -- the executed
results JSON under the FEP_Formal checkout -- and `verify-certificate`
requires `--receipt PATH`. `--model {finite,continuous}` (default
`finite`) selects the model family for `emit` and `verify-document`.
`verify-document --document PATH` rejects missing parse-level Markdown
headers and state-space declaration errors before a Lean probe can accept
the extracted projection. These errors leave an existing receipt unchanged.
The `.lean` carrier route skips Markdown checks. See the
[bridge API](python/bridge.md) for the scope of projection and conformance.
`--fail-on-warnings` treats verify-document warnings as failures. For
`emit` only, `--check` checks emitted bytes without writes and
`--refresh-digests` rewrites only permitted Signature custody fields.

`bridge audit-semantic --gnn-root PATH --results WITNESS.json` independently
replays a self-contained `gnn-semantic-witness-v2` receipt over the supported
authored E4 subset. `--receipt NEW.json` optionally writes the audit; without
it the operation is read-only. Per-quantity outcomes, source identity and
formal/execution boundaries are retained in `fep-semantic-witness-audit-v1`.
This additive operation is separate from the contract-v0.7 emission and
document-verification surface. It does not execute supplied programs or re-pin
historical custody. See the
[semantic audit contract](../../src/fep_formal/bridge/README.md#independent-semantic-audit).

`status` composes the existing fail-closed checks into one read-only
evidence-currency report: catalog projection drift, render-receipt
defects, bridge source-pin binding, and native-receipt validation. It
accepts an optional `--gnn-root PATH` for the full two-sided pin comparison
and prints the report as JSON. Every section carries its capability
boundary; exit 0 means the report composed, not that the evidence is
current.

For a generated report bundle, the read-only receipt checker is:

```bash
uv run python scripts/verify_report_receipt.py output/reports/run_...
uv run python scripts/verify_report_receipt.py output/reports/run_... --require-complete
uv run python scripts/verify_report_receipt.py output/reports/run_... \
  --project-root /path/to/fep_formal --require-complete
```

It recomputes the listed artifact hashes, reconciles the summary, run, and
verification manifests, and always compares stored source/config digests with
a live checkout. The default live root is this repository; `--project-root`
selects another checkout. `--require-complete` additionally requires a
non-empty, zero-warning full-mode receipt; the adapter never runs Hermes or
Lean.

Global options are `--project-root PATH` and `--verbose`. `catalogue`, `verify`,
`run`, and `topic` accept topic/area filters where applicable. `run` and `topic` also
accept `verify`, `draft`, `prove`, or `review` workflows. `review` first asks
for a Lean refinement, compiles that exact result, then sends the compiled
source through a prose-only review prompt. Either turn failing makes the
requested workflow incomplete.

`atlas` writes `docs/formalism-atlas.svg` and
`docs/formalism-atlas.html`. `atlas --check` performs no writes and returns
non-zero if either projection is missing or stale. Both views contain the same
canonical node and edge set; the HTML view adds search, filters, an evidence
inspector, keyboard interaction, and complete fallback tables without external
assets.

`dashboard` writes `docs/formal-kernel-dashboard.svg` and
`docs/formal-kernel-dashboard.html`. `dashboard --check` performs no writes and
fails when either projection is missing or stale. The views contain
deterministic finite witnesses tied to named formal-kernel laws and
coverage-derived metrics. Each witness exposes typed equality, inequality, or
predicate checks with its own tolerance, and panel acceptance is their
conjunction plus a boundary observation. These are explanatory visualizations,
not Lean proof receipts or empirical validation.

`verify` never calls Hermes or the full pipeline. It requires the
already-built pinned Mathlib cache and returns one native `lake env lean` result
per selected topic. `--receipt PATH` atomically writes a typed native-Lean
verification receipt for the run; `--fail-on-warnings` treats any Lean warning
as a verification failure.

Exit status is zero only for a complete result. A full-mode capability failure,
topic warning, review failure, artifact failure, or unresolved report state
returns non-zero. `status` and `custody census` instead exit 0 when their report
composes, even when it reports stale or gated evidence. Inspect the structured
findings rather than treating those exit codes as acceptance.

## Operator support and exit contracts

The [operator options and defaults table](configuration.md#operator-options-defaults-and-precedence)
records the seven-operation configuration inventory, template fallback and
bridge option applicability. The table below describes runtime support,
effects and exit meanings.

Every row requires a complete source checkout selected by `--project-root` or
normal checkout discovery. A missing or incomplete checkout fails before the
operation runs. Installed help remains available outside a checkout.

| Operation | Required inputs | Mutation and processes | Supported runtime | Exit meaning and next action |
| --- | --- | --- | --- | --- |
| `status` | Checkout and existing evidence; optional `--gnn-root PATH` | Reads existing inputs; no dependency acquisition, test collection, compiler or provider process, or evidence repair | Static inspection on supported Python platforms | 0 means the report composed, including missing/stale/unverified sections. Inspect each finding and explicitly run its owning operation after reviewing the inputs. Omitting GNN leaves that side unverified; pin presence alone never compares an omitted checkout. |
| `preflight` | Checkout plus full-mode tool/settings configuration | Read-only capability inspection, including bounded executable availability/version probes; no build, database creation, report or provider request | Platforms supported by the configured tools | 0 means capability checks report `ok`; 1 means a capability failed. Inspect its reason; use explicit `setup` only when acquisition is intended. Preflight success is no topic verification. |
| `verify` | Checkout and built pinned Lean/Mathlib workspace; optional topic/area filters | Starts native Lean compilation with temporary probe files; `--receipt PATH` writes the requested receipt. No Hermes or full pipeline | Platforms supported by the pinned Lean workspace | 0 means every selected body passed the requested policy. Use `--fail-on-warnings` for publication and independently validate the receipt; a filtered run does not establish the full sealed roster. |
| `bridge ontology` | Installed snapshot, optional explicit vocabulary roots and one exact selector | Read-only JSON lookup. No subprocess or network access. | Installed wheel or checkout | Unknown selectors or owner drift fail. A declared unresolved label is a valid result. |
| `bridge status`, `bridge emit --check`, `bridge verify-certificate` | Explicit `--gnn-root PATH`, current source bindings and the verb's identified document/result/receipt inputs | Read-only source/projection or certificate comparison; no model, compiler or emitting subprocess | Static inspection with the named checkout's Python dependencies | 0 means the named check passed; stale/malformed custody or failed comparison returns nonzero. Review changed owners before any explicit re-pin. Numerical certificate agreement does not prove generated-runner execution. |
| `bridge verify-document` | Explicit GNN checkout, `--document PATH` and built Lean workspace | Imports the named extraction route and starts a temporary native Lean probe; writes a receipt only when requested | Named GNN/Python and pinned Lean runtime | 0 means the selected route passed and the extracted Lean projection is well formed. Model-specific conformance and runner execution require separate evidence. |
| `bridge audit-semantic` | Explicit `--gnn-root PATH` and `--results WITNESS.json` with a self-contained `gnn-semantic-witness-v2` receipt | Reads both live source-owner sets and replays the supported numerical quantities. Writes audit JSON when `--receipt PATH` is supplied. | Python with both named source checkouts | 0 means the audit passed. Inspect the per-quantity outcomes and evidence scope in the audit receipt. |
| `publication-capture --plan` | Checkout and explicit `--template PATH` | Prints the fixed policy without journal creation or subprocess execution | Static planning on supported Python platforms | 0 means the plan composed. Review its inputs and budgets before choosing execution; a plan is no completed capture. |
| `publication-capture` execution or `--resume` | Reviewed plan inputs plus `--journal PATH`; exact declared template/toolchain/source inputs | Writes the owned journal and stage artifacts, and runs bounded local subprocesses. Resume revalidates custody before reuse | POSIX file custody and process supervision; Windows execution refuses before journal/process creation | 0 means the local capture completed. On failure inspect retained diagnostics and invalidation reasons. Completion supplies no hosted CI, publication, provider or scientific approval. |

Argparse usage errors return 2; operation refusals/failures return nonzero
rather than an accepted result. Read-only describes persistent artifact
mutation separately from subprocess activity: preflight probes and document
verification have the process behavior stated above. The
[capture runbook](../development/evidence-workflows.md#bounded-publication-capture) owns execution
budgets and support boundaries; [evidence receipts](python/evidence.md#evidence-receipts)
owns claim readiness.

## Custody and publication orchestration

`custody census` inspects existing evidence; `custody apply` requires an
explicit staging `--output-dir`; `custody refresh` composes guarded refresh
steps. Its mutually exclusive `--plan`, `--fixpoint` and `--resume` modes have
different write and terminal-state boundaries. In particular, custody planning
writes a journal even though it launches no test/audit subprocesses. The
[custody runbook](../development/evidence-workflows.md#custody-refresh-orchestration) owns the
authorized-owner, source-freeze and render-acceptance requirements.

`publication-capture --template PATH` orchestrates the fixed seven-stage
capture. `--plan` prints policy without creating a journal or running tools;
execution writes bounded evidence, and `--resume` revalidates an existing
journal. The [capture runbook](../development/evidence-workflows.md#bounded-publication-capture)
owns dependency order, invalidation and receipt interpretation. These generic
capabilities do not override a governed production protocol's controller
limits or prohibition on resume.

## Portable mathematical methods

```bash
fep-formal methods inspect --topic fep-001
fep-formal methods inspect --family core-information-geometry
fep-formal methods neighbors core-information-geometry --limit 5
fep-formal methods probe
fep-formal methods analyze fep-001
fep-formal methods ontology term-expected-free-energy
fep-formal methods ontology --example overlap-asymmetric
fep-formal methods theorem fep_fep001.FEP001.fep001_variationalUpperBound_eq_iff
fep-formal methods embedding
fep-formal methods export --output-root ./mathematical-methods
fep-formal methods check --output-root ./mathematical-methods
```

These commands work from the installed wheel without checkout markers. An
explicit global `--project-root PATH` selects canonical checkout owners and
rejects an invalid checkout. The API defaults to installed resources; the CLI
also recognizes a valid current checkout. Inspect the reported origin before
interpreting input hashes. `check` compares existing export bytes without
repair; generation and probes establish neither native proof nor scientific
acceptance. [The guide](../research/mathematical-methods.md) explains the interfaces and
mathematical transfer rules.

### Trace an ontology link

`fep-formal methods ontology [SELECTOR | --example NAME]` accepts an exact published term ID,
catalog topic ID, qualified declaration or reviewed GNN spelling. Omit the
selector to list the index. Inspect `result.vocabulary` for unmodified
upstream fields and `result.links` for FEP_Formal roles and scope. The
declaration count refers to distinct names in the selection.

`ExpectedFreeEnergyPerPolicy` returns `unresolved` while
`GeneralizedFreeEnergy` returns `absent`. Both have an empty selection.
For `Action`, `result.gnn_match` records `term-action` and the status
`outside-selection`. That label has a lexical match without a linked proof.
Unknown selectors exit with status 1. The published ID
`term-generalized-free-energy` still gives a result. See the
[portable exchange and live checks](../../specs/ontology-bridge/README.md#reproduce-the-checks).

Use `--example NAME` on its own to inspect one of the eight calculations
listed under `result.experiments.cases` in the full index. The result
includes the inputs, reconstructed laws, posterior gain and log products.
For `partition-mismatch` and `partition-posterior`, `result.joint_policy`
also gives the odds multipliers and optimal policy masses in the
[two-policy example](../../specs/ontology-bridge/README.md#vary-the-policy-prior).

### Locate a theorem in a checkout

Use `methods inspect --topic` for a catalog entry. Use `methods theorem`
for a particular declaration, including shared results without a topic
ID. Put the global checkout option before `methods`. This example looks
up the equality case of KL data processing.

```sh
uv run --locked fep-formal --project-root . methods theorem \
  FEP.DecisionRisk.finiteKL_eq_iff_common_reverse
```

| JSON field | How to use it |
| --- | --- |
| `source_origin` | Expect `checkout` here. Without the explicit root, check which copy the command read. |
| `result.source_owner`, `result.source_line` | Open the declaration in `src/fep_formal/formal/decision_risk.lean`. |
| `result.namespace_variable_context`, `result.statement` | Read the ambient finite types and the relative support condition `hpq` along with the conclusion. |
| `result.statement_sha256` | Compare the extracted statement across revisions. A matching digest allows different proof bodies. |

Supply the full qualified name, including case. For the separate Lean
modules under `specs/finite-map-information`, use the
[decision project checker](../research/mathematical-methods.md#comparing-experiments-and-choosing-readings).

### Evaluate numerical inputs

Use `methods gibbs` to evaluate the duality gap for supplied finite laws.

```bash
fep-formal methods gibbs \
  --candidate '[0.5, 0.5]' \
  --reference '[0.5, 0.5]' \
  --potential '[0.0, -1000.0]'
```

All three JSON arrays are required. This operation reports the
`numerical-input` origin and uses the supplied vectors independently of
`--project-root`; it requires no valid checkout and writes no artifacts. Its support,
normalization and underflow fields follow the
[numerical API contract](../research/mathematical-methods.md#reusable-finite-variational-methods).

For maximum a posteriori (MAP) classification, choose the most probable class.
To measure the value of an observation under zero-one loss, supply a rectangular
matrix of joint counts. Rows index observations and columns index classes.
Counts must be nonnegative integers with positive total mass.

```bash
fep-formal methods map-value --counts '[[7, 1], [2, 5]]'
```

Here a single fixed prediction gets 9 of 15 cases right. Choosing the most
frequent class in each row gets 12 right, so observing the row increases
accuracy by 3/15. The JSON result reports this gain as the reduced fraction
`{"numerator": 1, "denominator": 5}`. The `common_optimal_classes` array
lists the zero-based indices of classes that maximize every row. In this
example the two rows favor different classes, so the array is empty. The
command runs on the supplied counts and works from an installed wheel.

Use `decision-value` when different mistakes have different costs or when
the decision maker can abstain. Supply the same observation-by-class counts
and a second matrix with a row for each class and a column for each action.
Each entry is the nonnegative integer loss incurred by that action when that
class is true.

```bash
fep-formal methods decision-value \
  --counts '[[7, 1], [2, 5]]' \
  --losses '[[0, 2, 1], [6, 0, 1]]'
```

The actions in this example predict class 0, predict class 1, or abstain.
Before seeing the observation, abstaining costs 15 across the table, the
smallest loss among the three fixed actions. After seeing the row, the best
actions cost 6 and 4 respectively. The result reports `fixed_loss_sum: 15`,
`observed_loss_sum: 10`, and a gain of 1/3 loss units per case.
`common_optimal_actions` lists the zero-based actions with minimum loss in
every observation row. With the zero-one loss matrix
`[[0, 1], [1, 0]]`, the reduction in loss equals the accuracy gain from
`map-value`.

Pass `--groups` to evaluate how much of the gain is available when only the
group label is visible. Supply one nonnegative JSON integer per observation
row. Repeated labels share an action, and labels may be nonconsecutive.

```bash
fep-formal methods decision-value \
  --counts '[[5, 0], [0, 3], [1, 5]]' \
  --losses '[[0, 4, 1], [6, 0, 1]]' \
  --groups '[2, 2, 7]'
```

The result reports `group_labels` as `[2, 7]` in first-appearance order.
Over the same 14 cases, the fixed, grouped, and row-specific policies incur
total losses of 14, 12, and 4. The three gain fields divide the corresponding
loss differences by 14 and return reduced integer fractions.

| JSON result field | Calculation | Returned fraction |
| --- | --- | --- |
| `group_gain` | (14 − 12) / 14 | `{"numerator": 1, "denominator": 7}` |
| `refinement_gain` | (12 − 4) / 14 | `{"numerator": 4, "denominator": 7}` |
| `gain` | (14 − 4) / 14 | `{"numerator": 5, "denominator": 7}` |

An invalid groups array, including a boolean label or a length mismatch,
produces a JSON error and exits with status 1.

Pass `--channel` to evaluate a noisy observation. Each row of this JSON
matrix gives integer weights for the possible outputs of the corresponding
input row. Weights must be nonnegative, and every row must have the same
positive sum, even for inputs with zero counts. `--groups` and `--channel`
are mutually exclusive. With just `--counts` and `--losses`, the command
compares fixed actions with actions chosen after seeing the full row.

```bash
fep-formal methods decision-value \
  --counts '[[4, 1], [1, 4]]' \
  --losses '[[0, 1], [1, 0]]' \
  --channel '[[3, 1], [1, 3]]'
```

The channel flips the input label with probability 1/4. The result gives
`total_count` 10, `channel_denominator` 4 and `output_counts`
`[[13, 7], [7, 13]]` in output-by-class order. The minimum loss on those
weighted counts is 14. Dividing by 40 gives `channel_risk` as
`{"numerator": 7, "denominator": 20}`. Seeing the signal saves 3/20 loss
units per case relative to the fixed action. Revealing the full input row
saves a further 3/20.

`optimal_actions_by_output` reports the best actions for each output, here
`[[0], [1]]`. `common_optimal_actions_by_output` reports actions optimal for
every input contributing to the output, here `[[], []]`. For an unreachable
output both arrays list every action index. To model another noisy stage,
pass the returned `output_counts` as `--counts`, keep the loss matrix and
supply the next output channel. See the [two-stage calculation](python/methods.md#observing-a-noisy-signal).

### Verify a proposed postprocessing of one channel into another

Use `methods check-garbling` when the proposed postprocessor is known.
All three arguments are rectangular JSON matrices of nonnegative integer
tickets. Each matrix has a common positive row sum of its own. The source
and target share input rows, and each postprocessor row corresponds to one
source output.

```bash
fep-formal methods check-garbling \
  --source '[[3,1,0],[0,2,2]]' \
  --target '[[14,10],[4,20]]' \
  --postprocessor '[[2,1],[1,2],[0,3]]'
```

This candidate produces counts `[[7,5],[2,10]]` with denominator 12.
They give exactly the target probabilities with denominator 24. The result
has `matches: true` and `first_mismatch: null`. Replacing the first
postprocessor row by `[1,2]` gives `matches: false`. At input 0 and output 0,
the target probability is 7/12 and the simulated probability is 1/3.
The result reports both as reduced fractions with their zero-based indices.
Another postprocessor can still succeed, as the original matrix demonstrates.

Both comparison outcomes return status 0. Malformed JSON, incompatible
dimensions, and invalid ticket weights produce an error and status 1.
[Worked comparison](../../specs/finite-map-information/README.md)

### Find a channel postprocessor or a separation certificate

Use `methods find-garbling` when only the source and target channels are
known. The command works offline on the two supplied ticket matrices.

```bash
fep-formal methods find-garbling \
  --source '[[3,1],[1,3]]' --target '[[5,3],[3,5]]'
```

The result has `feasible: true` and a `postprocessor` matrix, here
`[[3,1],[1,3]]`. Pass that matrix to `methods check-garbling` to verify
the simulation. Swapping these source and target arguments returns
`feasible: false` and a `separation` object. Its `payoffs` matrix
describes a decision problem where the target achieves `target_score`
and even the best source decision attains only `source_bound`. Scores
are reduced numerator/denominator pairs under a uniform input prior.

Both decisions return status 0. The optional `--max-pivots N` bounds
simplex pivots. An exhausted budget returns status 1 and an undetermined
feasibility message. Malformed matrices also return an error. The Python
reference gives the certificate checks and cost of the search.
[Python examples and certificate formulas](python/methods.md#finding-a-postprocessor-or-a-separating-decision-problem)

### Measure the best approximate channel simulation

Use `methods channel-deficiency` to minimize worst-input total variation
distance over all postprocessors. The matrices use the same row order and
integer ticket convention as `find-garbling`.

```bash
fep-formal methods channel-deficiency \
  --source '[[5,3],[3,5]]' --target '[[3,1],[1,3]]'
```

The optimum distance here is 1/8. Read `result.distance` for
`{"numerator": 1, "denominator": 8}`. The same `result` object carries a
minimizing `postprocessor`, matching lower-bound `payoffs`, and `pivots`.
Swapping `--source` and `--target` gives a distance of zero.

| Options | Successful output on standard output |
| --- | --- |
| Default | An envelope with `status: "ok"` and an exact optimum in `result.distance`. |
| `--certificate` | A standalone exact document with top-level `schema` and `distance`. |
| `--bounds` | An envelope with `result.lower_bound`, `result.upper_bound`, the witnesses, row errors and search status. |
| `--bounds --certificate` | A standalone interval document with top-level `schema`, `lower_bound` and `upper_bound`, including when the endpoints coincide. |

`--max-pivots 0` allows the initial basis and no pivots. With the two
channels above, exact mode exits with status 1 and prints a JSON error
containing `status: "error"` and a `failure_reason`. This also applies
with `--certificate`, so check the exit status before treating redirected
output as a certificate. Adding `--bounds` returns status 0 with the
witnessed interval from 0 to 3/4. Invalid ticket matrices and negative
budgets return status 1 in either mode. A missing required option or a
nonnumeric `--max-pivots` is a usage error and exits with status 2.
[Replay both bounds in Python](python/methods.md#how-closely-can-one-channel-simulate-another)

### Connect simulation error to decision risk

Two sensors read different coordinates of two fair independent bits.
Keep the input order `00, 01, 10, 11`. First ask how closely the first
sensor can simulate the second. Then use each sensor to predict the
**second** bit under zero-one loss.

```sh
first='[[1,0],[1,0],[0,1],[0,1]]'
second='[[1,0],[0,1],[1,0],[0,1]]'
uv run --locked fep-formal methods channel-deficiency \
  --source "$first" --target "$second"
for sensor in "$first" "$second"
do
  uv run --locked fep-formal methods decision-value \
    --counts "$second" --losses '[[0,1],[1,0]]' --channel "$sensor"
done
```

Here `--counts "$second"` gives one case per state in the column of the
true second bit. The same numbers serve as the second sensor's channel
because it reports that bit deterministically. In general the joint counts
and the channel describe different quantities.

| Command | Expected field under `result` | Interpretation |
| --- | --- | --- |
| `channel-deficiency` | `distance = {"numerator": 1, "denominator": 2}` | The least worst-input error is 1/2. |
| First `decision-value` | `output_counts = [[1,1],[1,1]]` | Both guesses tie at each output. The risk is 1/2. |
| Second `decision-value` | `output_counts = [[2,0],[0,2]]` | The correct action is certain. The risk is zero. |

Subtract the two `channel_risk` fractions in that order. The difference
attains the simulation distance. The `gain` field compares observing
the full input with a fixed action and equals 1/2 for **both** sensors.
The [Python version](python/methods.md#compare-two-equally-informative-sensors)
reverses the task and checks both directions exactly.

### Save a certificate and replay it in Lean

Add `--certificate` to print the standalone v1 document. From the FEP_Formal
checkout, the second command reads it, checks its two bounds and compiles
the optimality theorem against the pinned, already-built Lean workspace.

```bash
uv run --locked fep-formal methods channel-deficiency --certificate \
  --source '[[1,1],[1,1]]' --target '[[3,1,0],[0,1,3]]' > /tmp/decision-certificate.json
uv run --locked python specs/finite-map-information/replay_deficiency.py \
  /tmp/decision-certificate.json --emit-lean /tmp/SerializedDeficiency.lean
```

Here the checker reports a minimum worst-input total variation distance
of 3/8. The compiled declarations prove that the supplied simulator attains
this distance and that it is the minimum over every real stochastic
postprocessor with these dimensions. The optional `--emit-lean` writes
the checked declaration for inspection. The arithmetic decoder in the
installed Python package can also replay the file independently.
[Portable format and worked arithmetic](python/methods.md#serializing-a-channel-deficiency-certificate)

### Save bounds under a pivot budget

Add `--bounds` to request certified endpoints when a pivot limit is reached.
With `--certificate` the standalone interval document goes to standard
output. The same pinned Lean entry point accepts both interval and exact v1
documents.

```bash
uv run --locked fep-formal methods channel-deficiency --bounds --certificate \
  --max-pivots 12 --source '[[1,1],[0,2],[2,0]]' --target '[[1,0,0],[0,1,0],[0,0,1]]' \
  > /tmp/decision-interval.json
uv run --locked python specs/finite-map-information/replay_deficiency.py \
  /tmp/decision-interval.json --emit-lean /tmp/SerializedDeficiencyInterval.lean
```

The two witnesses in this archive certify an attainable error of 2/3 and
a lower bound of 1/3 on every real stochastic simulator. The command
returns status 0 for a valid strict interval. Without `--certificate` the
JSON also reports individual row errors, pivots, `stopped_at_limit` and
`is_optimal`. The exact search mode continues to report an undetermined
optimum if its pivot budget expires. The generated theorem
`FEP.SerializedDeficiencyInterval.optimal_in_interval` exhibits the existence
of a real stochastic postprocessor attaining a minimum within the interval.
At 15 pivots the two endpoints agree, so the replay also proves their common
value of 1/2 is the minimum. At that budget the simplex still has a pivot
available. Bounds mode reports both `stopped_at_limit: true` and
`is_optimal: true`, while exact mode exits with status 1. [Interval format and budget example](python/methods.md#checking-an-interval-certificate)
