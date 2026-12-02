# Development guide

## Setup

```bash
uv sync --locked --extra dev
uv run python -c "from fep_formal.catalogue import FEPTopicCatalogue; print(len(FEPTopicCatalogue.default().topics))"
```

The distribution uses a single `fep_formal` namespace under `src/fep_formal/`.
Use the `fep_formal` namespace for imports. The isolated-wheel test enforces
this boundary.

## Change loop

```bash
uv run python scripts/_maint_build_topics_catalogue.py
uv run python scripts/_maint_build_fep_all_lean.py
uv run python scripts/_maint_build_formal_modules.py
uv run python scripts/theorem_maturity_audit.py
uv run python scripts/build_formalism_coverage.py
uv run fep-formal atlas
uv run fep-formal dashboard
```

The required verification list (`--check` gates, audits, tests, lint, native
Lean) is owned by the "Required checks" block in
[`AGENTS.md`](../../AGENTS.md#required-checks); it is not repeated here, and
`tests/test_check_inventory.py` keeps it in step with `.github/workflows/ci.yml`.
Run `bash scripts/gate.sh fast` for the default fast selection, or
`bash scripts/gate.sh all` for the local arms; [gate arms](gates.md) owns the
arm table and measured wall times.

Native Lean acceptance (`lake build FepSketches`, `fep-formal verify`, the
formalism audit) is the expensive semantic compiler boundary; its commands are in the same
[required-checks block](../../AGENTS.md#required-checks).

The native receipt establishes exact-source compilation for the stable topic
roster; the formalism audit separately covers the maintained formal modules
and reviewed declarations. A credentialed full run remains a distinct gate:

```bash
uv run fep-formal preflight
uv run fep-formal run --topic fep-001
uv run fep-formal run
```

Never inject credentials into source, tests, or generated evidence.

## Detailed workflows

- <a id="profile-an-isolated-runtime"></a>[Profile an isolated runtime](runtime.md#profile-an-isolated-runtime)
- <a id="canonical-authoring-graph"></a>[Canonical authoring graph](source-ownership.md#canonical-authoring-graph)
- <a id="package-boundaries"></a>[Package boundaries](source-ownership.md#package-boundaries)
- <a id="roster-expansion"></a>[Roster expansion](source-ownership.md#roster-expansion)
- <a id="source-owner-roster-expansion"></a>[Source-owner roster expansion](source-ownership.md#source-owner-roster-expansion)
- <a id="interpreter-contract"></a>[Interpreter contract](runtime.md#interpreter-contract)
- <a id="documentation-prs-and-retained-renders"></a>[Documentation PRs and retained renders](evidence-workflows.md#documentation-prs-and-retained-renders)
- <a id="custody-refresh-orchestration"></a>[Custody refresh orchestration](evidence-workflows.md#custody-refresh-orchestration)
- <a id="bounded-publication-capture"></a>[Bounded publication capture](evidence-workflows.md#bounded-publication-capture)
