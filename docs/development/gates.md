# Local gate arms

`bash scripts/gate.sh <arm>` is the repository's one local gate entry point.
Each arm executes the exact command hosted CI executes for that purpose; the
normative list remains the "Required checks" block in
[`AGENTS.md`](../../AGENTS.md#required-checks), and
`tests/test_check_inventory.py` resolves the arms and fails if a command,
a CI arm or an arm-command drifts. A failing command does not stop the arm:
every command is attempted and the arm exits non-zero if any failed.

| Arm | What it runs | CI job that calls it |
| --- | --- | --- |
| `fast` (default) | CI's composition-inventory test plus the gate-inventory contract | none (local only) |
| `full` | generates the catalogue inputs, then runs `remainder`, `chrome` and `floor` in CI's order | none (the `python` job additionally owns membership validation) |
| `remainder` | CI's parallel non-serial pytest component with coverage and the warning log | `python` (`python_remainder`) |
| `chrome` | CI's isolated live Chrome probes with appended coverage and the warning log | `python` (`live_chrome`) |
| `floor` | CI's measured package-floor gate over the combined coverage | `python` |
| `lint` | `ruff check .` and the consolidated `ruff format --check` roots | `static` (via the `static` arm) |
| `types` | strict `mypy` over `src`, `scripts`, `docs` and the two CI helpers, plus the `fep_lean` adapter | `static` (via the `static` arm) |
| `catalogue` | catalogue materialization, generated projections, methods check, font/render receipts, theorem-reference and citation audits | `python` |
| `docs` | `catalogue` plus link, Markdown-hygiene and cross-reference checks | `documentation` |
| `gnn` | the shared GNN–FEP reader from the pinned revision (pin, pointer and `*.gnn.md` validation), frozen-custody probe checks, GEO notation check, retained runner evidence, Gaussian composition replay | `gnn-conformance` |
| `static` | `uv lock --check`, `uv pip check`, composition inventory, catalogue, prose checks, lint, types, `git diff --check` | `static` |
| `all` | `fast`, `lint`, `types`, `docs`, `gnn` (not `full`) | none |

The `full` arm covers the Python component of the [Full integration
tier](../../AGENTS.md#ordinary-pull-request-integration). Also validate the exact
test collection against the two resulting JUnit files and combined coverage
with the [repository's acceptance validator](../../specs/publication-browser-acceptance/validate_acceptance.py).
Keep each required local result with the reviewed revision and its runtime
and source inputs.

Run `uv sync --locked --extra dev` before the arms. On a fresh checkout
`full` generates the manuscript variables and formalism catalogue before
pytest starts. This also prepares the Institute sidecar's test task.
If running `remainder` directly, run `catalogue` in the same checkout
first, as the hosted Python job does. The `catalogue` arm also audits
the generated projections and committed publication evidence.

The `gnn` arm, including
when it runs as part of `all`, installs the reader from the
[GNN custody pin](../../.github/GNN.md) for its `uv --with` invocation. To run
offline, first run `bash scripts/gate.sh gnn` with network access on the target
platform and Python version. Reuse its populated uv cache for the same pin
alongside the locked project environment. The
[native Lean setup guide](../guides/getting-started.md#native-lean-tier) covers
Lean and Mathlib for checks that need them.

The `full` arm's two live Chrome probes resolve the browser through
`shutil.which("google-chrome")` / `google-chrome-stable` (or Chromium's command
names), not through an application bundle or an environment variable. On macOS,
put a `google-chrome` shim on `PATH` before the arm; without one both probes
skip and the `fep_formal.output` line floor cannot be met, because the CI split
coverage depends on their appended lines.

## Measured wall time

One warm run per arm on the estate host (macOS arm64, Python 3.14.10, uv
0.13.7), 2026-11-12, before and after routing CI through the arms. "Before" is
the same command sequence run directly, which is what the replaced CI steps
executed; it is not a hosted-runner measurement.

| Arm | Before | After |
| --- | --- | --- |
| `fast` | not separately measured (new selection) | 3.8 s (9 s under load) |
| `lint` | 0.4 s | 0.1 s |
| `types` | 4 s | 0.9 s |
| `docs` | 74 s | 47 s (139 s under load) |
| `gnn` | 4 s | 6 s |
| `static` | not separately measured (new sequence) | 32 s (137 s under heavy host load) |
| `full` | 391 s (327 s remainder + 64 s Chrome probes, run separately) | not completed in one bounded run; see below |

The `gnn` arm gained the GNN–FEP reader later the same day. That step alone took
2.07 s, 2.52 s and 2.32 s in three warm runs — it overlays the pinned revision
onto the project environment, then validates the pin, the pointer and the one
`*.gnn.md` fixture. The whole arm took 4.97 s on `943be00` before the step and
3.99 s, 6.53 s and 7.17 s after it, so the arm's total moves less than the
retained runner tests do between runs.

The `lint` and `types` "after" values are warm-cache runs; the "before"
values are the first cold runs of the same commands. The `docs` "before" run
was the replaced documentation-job command list executed directly; its
"after" run reuses the catalogue and generated projections warm. The `full`
"before" number is the baseline parallel remainder with coverage, which is the
same command the arm now runs.

These measurements predate automatic catalogue preparation in `full`.
The `full` arm did not complete as one bounded run on this host. Its parallel
remainder completed once in 542 s with all tests passing; the following
package-floor step failed only because both live Chrome probes skipped while
`google-chrome` was absent from `PATH`, and the `fep_formal.output` floor needs
their appended lines. With a `google-chrome` shim the two probes pass in 64 s.
A combined rerun under concurrent host load reached 17% in 3 m 39 s and was
stopped at the 10-minute measurement bound. This measurement records bounded
component evidence. The hosted `python` job executes the same sequence for its
separate evidence profile.

Arm wall time is not a hosted-runner time. CI billing is locked for this
organization, so local runs are the only gate evidence; no hosted speedup is
claimed from these numbers.

### Lanes not measured here

The native Lean lane and the publication render are outside the arm table.
The exact native command

```bash
uv run fep-formal verify --fail-on-warnings --receipt output/native-verification.json
```

was stopped at 12 m 59 s after 159 of 168 topics under the 10-minute
measurement bound; it writes its receipt only after the full roster, so no
receipt was produced. `uv run python scripts/render_publication.py` was not run
because hydration refuses without that claim-ready receipt, and faking one is
not acceptable. The host did have the other render tools: pandoc 3.13,
`xelatex`, `rsvg-convert`, `@mermaid-js/mermaid-cli` 11.17.0, the two preamble
faces, and a `docxology/template` checkout at the workflow's pinned ref
`5b3c0f43940f0322fbc6205b3be4c2854f99329d`. The render lane remains a hosted
or long local run, not an arm.

## Keep the approved test collection stable across builds

After switching revisions in an existing checkout, the generated
`src/fep_formal.egg-info/PKG-INFO` can still describe the previous README.
A packaging test can then refresh that file during the run. The acceptance
validator checks the source digests as well as the test IDs, so a passing
suite can correctly fail acceptance.

After syncing dependencies, use a wheel build to refresh stale metadata
**before** collecting the tests. Keep the build output and each run's
receipts in separate, unused directories. For example, from the repository
root with a new `output/review` directory, run the following commands.

```bash
mkdir -p output/review
uv build --wheel --out-dir output/review/preflight
uv run python specs/publication-browser-acceptance/validate_acceptance.py \
  --collect output/review/approved.json
```

Run the [Full integration checks](../../AGENTS.md#ordinary-pull-request-integration)
on that same revision and use `output/review/approved.json` as the
`--collection` input to the validator. For CI or a script that already owns
collection, run only the preparation step before its existing collection
command. The preflight wheel is a local build product.

If validation reports a collection mismatch, retain the original JSON,
JUnit files, coverage and failure record. Collect again to a **different**
path for diagnosis. Compare `nodeids`, `source_sha256` and
`validator_python`. Investigate each difference, including tracked changes.
After correcting the cause, start a new run with its own pre-run collection.
Replacing the original JSON after testing breaks the link between the
approved inputs and the tests that actually ran.

## Documentation check

Run the local documentation gate and the separately required current-pin audit
from the synchronized checkout.

```bash
bash scripts/gate.sh docs
uv run python docs/pin_audit.py --check-latest
```

The `docs` arm materializes catalog and manuscript inputs, checks generated
projections and the retained render receipt, and validates relative links,
anchors, Markdown hygiene, and manuscript cross-references. It also runs
`git diff --check`.
The pin audit compares the selected Lean and Mathlib revisions with the latest
stable pair. The [required-check inventory](../../AGENTS.md#required-checks)
owns the check list.
