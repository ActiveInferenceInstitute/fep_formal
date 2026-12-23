# Quick reference

Run the commands from the repository root. For a new checkout, start with the
[installation guide](getting-started.md#catalog-only-tier).

## Explore the offline catalog

| Task | Command | Result |
| --- | --- | --- |
| Read a topic's assumptions and source location | `uv run --locked fep-formal --project-root . methods inspect --topic fep-001` | JSON containing the primary theorem, its maintained body path, and its reviewed scope |
| Read the theorem statement and related prose | `uv run --locked fep-formal --project-root . methods analyze fep-001` | Source analysis for one topic |
| Generate the figures, manuscript inputs and report | `uv run --locked fep-formal catalogue` | A `run_dir` containing `index.md` and `summary.json` |
| Check the atlas and dashboard against their sources | `uv run --locked fep-formal atlas --check` and `uv run --locked fep-formal dashboard --check` | Each exits nonzero on drift |
| Inspect existing receipts and projections | `uv run --locked fep-formal status` | A read-only currency report. Inspect each section's result. |

Use the [report receipt checker](../publication/reporter.md#independent-validation)
to reconcile a specific report with the checkout. Generated artifacts live
under `output/`. The manuscript variables and unified appendix also appear
under `docs/manuscript/`.

## Compare two observation channels

To bound the error of simulating an exact three-way observation from two
source outputs, give both channels in the same input-row order.

```bash
uv run --locked fep-formal methods channel-deficiency --bounds --max-pivots 12 \
  --source '[[1,1],[0,2],[2,0]]' --target '[[1,0,0],[0,1,0],[0,0,1]]'
```

Read `result.lower_bound` and `result.upper_bound` for 1/3 and 2/3.
Add `--certificate` to write the channels and both witnesses to standard
output as one JSON document. For an exact search to completion, omit `--bounds` and the
pivot limit. [CLI modes and Lean replay](../reference/cli-reference.md#measure-the-best-approximate-channel-simulation) · [Python API](../reference/python/methods.md#checking-an-interval-certificate)

## Compile a theorem locally

After installing elan, use these commands for a native check of the example
above. The first acquires and builds the pinned Lean workspace. The second
compiles the selected topic and treats compiler warnings as failures.

```bash
uv run --locked fep-formal setup
uv run --locked fep-formal verify --topic fep-001 --fail-on-warnings
```

For a complete native receipt and declaration/axiom audit, follow the
[native Lean tier](getting-started.md#native-lean-tier).

## Run with Hermes and SQLite session state

Once the [external prerequisites](getting-started.md#external-full-mode-tier)
are configured, inspect the full-mode capability checks, then run one topic.

```bash
uv run --locked fep-formal preflight
uv run --locked fep-formal run --topic fep-001
```

The shortcut `fep-formal topic fep-001` also runs the provider-backed workflow.
For a read-only look at the statement, use `methods inspect` above.

## Inspect a GNN source pair

Pass the path of the GNN checkout you want to compare.

```bash
uv run --locked fep-formal bridge status --gnn-root /absolute/path/to/GNN
```

Other bridge operations are listed by `uv run --locked fep-formal bridge --help`.
The [re-pin runbook](../design/gnn-bridge/README.md#re-pin-runbook-canonical-order)
gives the order for updating the pair's custody files. The
[testing guide](../development/testing.md) explains the contribution and
documentation gates.
