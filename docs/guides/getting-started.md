# Getting started

## Catalog-only tier

From the root of a source checkout on macOS or Linux, use Bash, Git and the uv
version pinned in `pyproject.toml`. The setup script reads `.python-version`,
installs the locked development dependencies, generates the offline catalog and
checks that the atlas and numerical dashboard match their sources. Allow
network access on the first install so uv can acquire Python and the packages.

```bash
bash scripts/setup_checkout.sh --catalogue-only
```

The catalog command prints JSON. Look for `status: "ok"`, `mode: "catalogue"`
and `complete: true`. Open `index.md` inside the reported `run_dir` for a
readable account of the stages, or read `summary.json` there for structured
results. The catalog validates the topics and generates the figures and
manuscript inputs offline. In this mode, `verified_topics: 0` and
`capabilities.verification: false` are expected. The kit finishes by checking
the [atlas](../formalism-atlas.html) and [dashboard](../formal-kernel-dashboard.html).

To regenerate the catalog after an edit, run `uv run --locked fep-formal catalogue`
from the same checkout. When invoking an installed executable from another
directory, put the global option before the command, as in
`fep-formal --project-root /path/to/fep_formal catalogue`.

## Read one formalism

Consider `fep-001`, the variational free energy bound. Inspect the current
checkout's reviewed claim, then read its Lean statement alongside the prose.

```bash
uv run --locked fep-formal --project-root . methods inspect --topic fep-001
uv run --locked fep-formal --project-root . methods analyze fep-001
```

In the first result, `body_source` points to the maintained theorem body and
`primary_theorem_qualified` gives its declaration in the aggregate namespace.
Read `semantic_review.invariant` together with `semantic_review.assumption_review`.
For this topic, adding the KL divergence between approximate and exact
posterior laws to surprisal gives an upper bound on surprisal. For finite measures and
finite surprisal, equality holds exactly when the posterior laws agree.
At infinite surprisal, adding a positive gap still gives infinity, so equality alone cannot identify the posterior.

Use the [authorship guide](../development/authorship-guide.md) to strengthen a
statement or its assumptions. To compile this example, follow the
[native Lean tier](#native-lean-tier). The [theorem maturity audit](../theorem-maturity-audit.md)
records the scientific scope assigned to each reviewed statement.

## Portable mathematical inspection

With an installed wheel, `fep-formal methods inspect --topic fep-001` reads
the packaged topic contracts. Use `fep-formal methods export --output-root
./mathematical-methods` to write an offline explorer. The checkout option
above selects current source inputs when developing a change.
See the [mathematical methods guide](../research/mathematical-methods.md) for
the Python API and numerical examples.

### Compare a blind signal with a perfect signal

The installed CLI can also compute with your own channel matrices.
Each row lists integer tickets for the possible outputs of one input.
A row `[1,1]` therefore reports either bit with equal probability. Here
the source emits that fair bit for both inputs, while the target reveals
the input exactly.

```bash
uv run --locked fep-formal methods channel-deficiency \
  --source '[[1,1],[1,1]]' --target '[[1,0],[0,1]]'
```

The CLI returns `result.distance` as `{"numerator": 1, "denominator": 2}`.
Any reporting rule applied to the blind source gives the same distribution
at both inputs. Its worst error against the two perfect reports is at least
1/2, and reporting a fair bit attains that bound. Swapping source and
target gives zero because the perfect signal can always be discarded.
This calculation runs in Python. From a prepared native checkout you can
also compile a Lean proof for a saved certificate. [Budgeted example](quickref.md#compare-two-observation-channels) · [Export and Lean replay](../reference/cli-reference.md#save-a-certificate-and-replay-it-in-lean)

## Portable checkout kit

To prepare both the Python and native Lean development environment, also
install elan (the pinned installer below) and `rsvg-convert` (`librsvg` on
Homebrew or `librsvg2-bin` on Debian/Ubuntu). From the checkout root run

```bash
bash scripts/setup_checkout.sh
```

The kit resolves its own checkout root, checks the validator interpreter and
locked environment, runs guarded Lean setup twice through its two entry
points, and generates the catalog and manuscript figures. Allow several
gigabytes for downloads and tens of gigabytes for the expanded toolchain and
workspace. Rerun the command after an interrupted acquisition. Each setup
pass has its own `FEP_FORMAL_SETUP_TIMEOUT_SEC` deadline.

Run catalog generation before projection-dependent manuscript checks, and
native verification before the strict manuscript-render check, which requires
a current native receipt. The [off-host inventory](../development/scaffold-portability.md)
lists dependencies and a clean-environment acceptance recipe. Use the
[testing guide](../development/testing.md) to select the gates for your change.

## Native Lean tier

Add elan, Git, and access to the pinned Lean release and Mathlib cache hosts.
The following installer source is pinned to the same commit as CI; elan then
acquires the exact Lean toolchain recorded in the checkout:

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/0e36a07b9bbcc5381fa6250df109f9a4f94d7bac/elan-init.sh -o elan-init.sh
sh elan-init.sh -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
uv run --locked fep-formal setup
uv run --locked fep-formal verify --topic fep-001 --fail-on-warnings
```

`setup` preserves the checked-in pins and uses a total deadline of 1800
seconds, configurable with `FEP_FORMAL_SETUP_TIMEOUT_SEC`. The shell entry point
`bash scripts/_maint_bootstrap_lean_toolchain.sh` delegates to the same setup
implementation. Neither entry point updates the manifest. See
[the pinned acquisition and repair procedure](../research/lean4.md#lock-preserving-setup).
An empty `ELAN_HOME` is supported; elan must already be installed or supplied
via `FEP_FORMAL_ELAN_EXE`. Cache acquisition can require several gigabytes and
several minutes. Do not copy another checkout's `.lake/packages` as a recipe.

After setup, the maintained formal kernel and catalog have distinct checks:

```bash
uv run --locked python scripts/_maint_build_formal_modules.py --check
(cd lean && lake build FepSketches)
uv run --locked python scripts/audit_formalisms.py --receipt output/formalism-audit.json
uv run --locked fep-formal verify --fail-on-warnings --receipt output/native-verification.json
```

The build checks projected formal modules; the audit resolves declarations
and their axioms; `verify` compiles canonical topic bodies. A one-topic smoke
is evidence for that topic only. Full native receipt validation belongs to a
settled source snapshot. None of these requires Hermes or the full pipeline. See
[formal-kernel methods](../research/formal-kernel-methods.md).

### Fast repeated local verification

Repeat `verify` runs in the same worktree (and after branch switches back to a
pin you have already built) can reuse the compiled Lake state instead of
rebuilding Mathlib from source:

```bash
uv run python specs/ci-velocity-local-cache/lean_cache.py -- uv run --locked fep-formal verify --fail-on-warnings
```

The wrapper validates the toolchain/Mathlib/manifest pins before invoking
Lake, restores a content-keyed snapshot of `lean/.lake` from
`~/.cache/fep-formal/lean-build` (override with `--store DIR` or
`FEP_FORMAL_CACHE_DIR`) when one exists for the current pins, and refreshes
that snapshot after a successful run. Unless `--skip-build` is passed it also
runs `lake --wfail build FepSketches` first — the same cache-get, aggregate
build, verify sequence CI's lean lane runs, and the prerequisite that makes
verify-class commands resolvable at all (`lake env lean` resolves
`FepSketches.*` imports only through the built library). Add `--no-cache` to
skip both restore and refresh, and `--key-print` to inspect the cache key.
The store holds only derived Lake build outputs: custody
receipts are never cached, and every run still recompiles changed sources
through Lake's own traces, so reuse cannot mask drift. CI mirrors this with
an `actions/cache` restore/save pair that restores `lean/.lake/build` under
a key derived from the same pin files.

## Publication-render tier

Add the shared rendering-template checkout, its matching project registration,
XeLaTeX/TeX packages, pandoc, `rsvg-convert`, the mermaid CLI, and the fonts
selected by `docs/manuscript/preamble.md`. Pass a real template path explicitly;
a symlink into a deleted worktree is not a portable dependency.

```bash
uv run --locked fep-formal catalogue
uv run --locked python scripts/build_manuscript_figures.py
uv run --locked python scripts/build_render_fonts.py --probe
uv run --locked python scripts/render_publication.py --template /path/to/template
```

Follow the
[local render runbook](../../scripts/README.md#local-render-runbook) for template
registration, font diagnostics, acceptance, and diagnosing a local
`check_render_log.py --verify-receipt` failure without paying for an
unnecessary render: it separates missing generated inputs from real
manuscript-source drift. A successful native build is not render acceptance,
and generated manuscript values are not native proof.

## External full-mode tier

Add configured Hermes and a writable SQLite session-state directory, including
the provider credentials for `OPENROUTER_API_KEY` or the configured
Anthropic-compatible Hermes endpoint. Keep credentials outside the checkout.
Native setup alone does not provide these services. The former upstream
OpenGauss CLI is not required.

```bash
uv run --locked fep-formal preflight
uv run --locked fep-formal run
```

`preflight` is read-only. `setup` acquires Lean dependencies; normal verification
does not install them. A failed full run returns nonzero and creates no
successful report. Full success requires every selected result to compile
without `sorry` or warnings; `review` also requires its prose-review stage.
A complete selected-topic run is not automatically a full-catalog,
publication-ready receipt.

Checkout portability does not resolve Q7's interpreter-dependent scaffold
serialization: its Python 3.14 guard and custody contract remain unchanged.
