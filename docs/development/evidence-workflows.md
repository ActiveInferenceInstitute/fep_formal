# Development evidence workflows

Validate a documentation change, refresh custody, or capture publication evidence.

[Development guide](development.md)

## Documentation PRs and retained renders

Documentation-only pull requests run the documentation lane before merge.
The allowlist covers root Markdown and prose under `docs/`; changes to the
canonical manuscript, receipts, fonts, generated scientific projections,
workflows, or any other owner take the full gates. A source deletion or rename
out of an owner path also takes the full gates. Main pushes retain the complete
integration workflow.

The documentation lane materializes the generated manuscript inputs, then
checks catalogue/formal projections, font requirements, the committed render
receipt, links, Markdown hygiene, theorem references, citations, and
cross-references. Font requirements are source projections; installed-font
coverage is checked by the real render lane. Prose checks run no native build
and neither manufacture nor overwrite an acceptance receipt.

A successful render retains an `accepted-render-<commit>-<attempt>` artifact
for 90 days. It contains the combined PDF, TeX, Markdown and compiler logs,
accepted render receipt, font projection, native/declaration receipts,
renderer/tool versions, template commit and tracked template input hashes,
selected-font file hashes, a source manifest, and an artifact hash manifest.
Staging freezes the accepted output bytes, brackets validation and tool/font
discovery with source, output, template and font comparisons, and verifies the
retained copies against that frozen snapshot. Authored manuscript membership
is rechecked after reading the last source. Missing outputs, source drift, a
different checkout SHA, a stale/rejecting receipt, or a changed retained copy
rejects staging and removes its partial directory. Failed renders produce no
accepted artifact.

The version-2 render receipt binds manuscript sources, cover configuration,
bibliography and acceptance findings;
it does not itself contain a PDF hash. The retained artifact manifest binds
the PDF bytes kept by this stable staging interval. Neither record establishes
an atomic filesystem snapshot or substitutes for a physical render.

Download retained evidence into a separate temporary directory. Verify its
commit against the intended workflow SHA, every file hash against
`artifact-manifest.json`, and every source hash against the live checkout and
its generated inputs. Re-run the native/audit/render receipt validators on
those exact files before treating them as current. A green workflow or matching
filename does not authorize replacing committed receipts or publishing; release
bundle validation and the explicit publication boundary still apply.

## Custody refresh orchestration

`uv run fep-formal custody <census|apply|refresh>` is the H2.7 custody machinery adapter.
`census` is a read-only drift report; `apply` performs one staged 14-phase run into
`--output-dir` (required, staged-only) with no repo-side writes; `refresh` composes
the guarded refresh loop.

`refresh` modes are mutually exclusive:

| Mode | Contract |
| --- | --- |
| default | census → strict verify gate (`GATE_EXPECTATIONS`) → one staged 14-phase `apply` into `--output-dir` (default fresh temp dir) → read-only verify set → pre-capture owner gate → optional `--native` capture. Zero repo-side writes; the staged tree and replacement directives are coordinator inputs. |
| `--plan` | Read-only planning pass. No test/audit subprocesses (no pytest, no formalism audit, no writers; read-only git probes only). Writes a plan journal and stops; state `planned`. |
| `--fixpoint` | Bounded staged fixpoint over the same 14-phase order (H3 lockstep last). Requires `--output-dir`. Terminal state `awaiting-commit`. |
| `--resume <journal-dir>` | Resumes only against a committed tip. Validates the commit is the agreed candidate, then completes evidence at that tip. Terminal state `captured` (or `awaiting-render-acceptance`). |

`--plan` refuses on: missing/empty `--reason`, dirty tree, unknown owners (`report_owner_errors`
non-empty), live-red census records, staleness outside `--authorized`, pin/toolchain mismatch,
and an authorized change path outside the reviewed source owners (no roster auto-growth).

`--fixpoint` rounds read the previous round's staged candidate (staged specs
tree plus projected directive bytes, carried into the next round). Default
bound 4 rounds (`--max-rounds`); a repeated non-terminal state hash stops as a
cycle; non-convergence at the bound stops. Convergence requires zero mutations
and zero directives in a round plus a byte-identical re-application into a
throwaway directory. The journal records per-round inputs, outputs, and state
hash, and classifies receipt re-issues as dependency re-binds, not new
execution evidence, preserving sealed historical observations. A denied census
is a stop requiring adjudication, never a rewrite.

`--resume` validates: clean tree, HEAD past the journal's pre-commit HEAD, committed bytes of
every changed path matching the journal's expected post-commit digests, clean owner snapshot,
census/gate green at the new tip, and one verification apply round with zero mutations and
zero directives (otherwise the commit is not the agreed candidate — stop). Journal paths
touching docs/manuscript/render inputs (`docs/manuscript/`, `src/fep_formal/output/rendering.py`,
`scripts/render_publication.py`, `scripts/render_manuscript.py`, `docs/`) stop at the
render-acceptance barrier with state `awaiting-render-acceptance` before any capture.
Otherwise the full verify set runs at the committed tip — the mode where the writer step
`scripts/audit_formalisms.py --receipt output/formalism-audit.json` legitimately runs —
then, with `--native`, exactly one sanctioned `fep-formal verify --fail-on-warnings` capture
to `output/native-verification.json`, independently validated by
`validate_native_lean_receipt` to `native_claim_ready`, with post-capture dirty/HEAD/owner
rechecks.

Journals live under `output/custody-journal/<operation-id>/journal.json` (`--journal-dir`
overrides); `--reason` is mandatory for every refresh mode. Bridge pin cycles, commits,
pushes, roster growth, and GNN-side writes are coordinator-owned, never performed here.
Native and bridge evidence is never claimed from focused tests alone; the coordinator
runs the full battery at the integrated tip.

Phase 0 correctness: a nonzero native capture exit, a missing, stale, or non-claim-ready
receipt, or post-capture drift refuses with exit 1 (the historical exit-0 `ok` behavior is
fixed). Exit codes: 0 = report composed / fixpoint converged / resume completed; 1 = any
gate or fail-closed check refused. CLI refusals use the common JSON envelope
`{"status": "error", "failure_reason": "...", "details": {}}`; command-specific
context is inside `details`. Successful structured payloads retain their bytes.

## Bounded publication capture

`fep-formal publication-capture` is an explicit local capture action. Planning
reads the checkout and an explicitly selected rendering template without
starting tools or writing a journal. Run `fep-formal catalogue` first so the
paired generated manuscript members exist; capture refreshes their values
after native acceptance:

```bash
uv run fep-formal publication-capture --template /path/to/template --plan
```

Capture runs native verification, formalism audit, render, Python, numerical,
browser and release-bundle owners. Accepted native verification refreshes the
paired manuscript variables and appendix plus the collection cache. Rendering
binds those projections; Python waits for the accepted render and binds the
final variable bytes. Browser waits for render/numerical acceptance,
and the final stage requires all six. It builds two independent archives,
strictly validates each against live inputs and requires byte equality.

The rendered tree owns exact raw copies of `docs/manuscript/config.yaml`,
`docs/manuscript/preamble.md` and `docs/manuscript/references.bib`. These are metadata,
not counted or substituted chapter bodies. Hydration stages their bytes with
the chapters and assets; strict publication requires all three canonical
inputs and output copies, compares their exact bytes, and rejects unexpected
members. Capture declares each output and bundles require its recorded payload.

```bash
uv run fep-formal publication-capture --template /path/to/template \
  --journal /tmp/fep-publication-capture --source-date-epoch 0 --timeout 21600
uv run fep-formal publication-capture --template /path/to/template \
  --journal /tmp/fep-publication-capture --source-date-epoch 0 --timeout 21600 --resume
```

For the current governed production attempt, the
[execution sequence](../../specs/comprehensive-science-improvement/NEXT.md) requires
the original caps and no-resume policy. These general CLI examples describe
available functionality; they do not change that reviewed attempt contract.

The journal must be a new directory outside the checkout. Existing producers
retain their declared project output paths; the manager preserves prior and
new artifact bytes in numbered immutable attempts, including partial outputs
and rejecting streams. Each attempt records exact inputs before and after,
process outcomes, output hashes and the policy hash. Resume checks all retained
history before starting a tool. Changed inputs or live outputs rerun the stage
and its descendants; independent unchanged stages still run their strict owner
checks before reuse. A rejected reuse check and its replacement capture share
one stage budget, within the overall deadline.

The policy seals the regular-file membership of consumed test, manuscript and
template trees. Template resources include style, class, bibliography, browser
and image assets. Only `.git`, `.venv`, `__pycache__`, `.pytest_cache`,
`.mypy_cache`, `.ruff_cache` and Python bytecode are excluded. Added or removed
members refuse an existing frozen plan; generate a new plan and journal after
reviewing the changed roster. Undeclared symlinked inputs, destinations and
journal history refuse capture. Template links are explicitly recorded with
their exact raw targets: internal targets must be direct canonical resources
outside excluded cache subtrees, with their consumed files sealed as inputs.
Relative targets allow only a bounded leading run of `..` within the owner,
then ordinary components. Empty, dot and later parent components refuse.
The single external registration `projects/active/fep_lean` must point exactly
to the selected project root. Descriptor-relative metadata checks compare the
actual link referent with its canonical target by device, inode and type, and
bind that identity into snapshots. Link identity and owned ancestor directories
are checked around execution; directory membership remains sealed. Content
edits with the same roster can resume selectively.

Capture execution requires POSIX descriptor-relative file custody and the
cooperative process supervisor. File-content reads, new journal files and
directory creation use no-follow descriptor traversal; declared link referents
are checked through metadata only. Timeout logs retain exact raw bytes; completed
process logs encode the runner's normalized text output as UTF-8.
Windows package imports, resources, help and static readiness remain supported.
Windows capture execution refuses before creating a journal or starting a
process. Equivalent Windows file custody and descendant supervision need a
separate implementation and runtime acceptance.

Exit 0 reports completed local capture. It performs no publication, hosted CI
or provider action. The [operator support table](../reference/cli-reference.md#operator-support-and-exit-contracts)
compares inspection, compiler and capture contracts. `status` remains a separate
process-free inspection. The
custom Python capture API records its declared checks and does not establish
the strict production evidence contract merely from zero process exits.
