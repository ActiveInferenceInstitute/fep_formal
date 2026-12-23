# AGENTS.md — FEP_Formal

Read this guide and the closest directory guide. Choose the check tier from [CONTRIBUTING.md](CONTRIBUTING.md) before editing, and attach the commands and results to the exact revision under review.

## Purpose

FEP_Formal is a standalone 168-topic FEP / Active Inference / Bayesian
Mechanics / Information Geometry / Thermodynamics catalog with Lean 4 source,
Hermes integration, OpenGauss SQLite persistence, deterministic manuscript
artifacts and strict reports. The repository is `fep_formal`; the
Python distribution and executable are `fep-formal`, and the import namespace is
`fep_formal`.
Preserve those package, CLI, environment-variable and Lean namespace interfaces
when updating project-facing prose. Legacy `fep_lean` imports, `fep-lean`
commands and public `FEP_LEAN_` variables are deprecated aliases through 2.x;
new implementation and instructions use the canonical names. The
[migration guide](docs/identity-migration.md) owns compatibility and evidence
refresh requirements. Preserve historical receipts and Lean theorem namespaces.

## Terminology

The Lean code for each catalog row is a **canonical topic body**. Family-owned
modules under `src/fep_formal/catalogue/bodies/` export those bodies, and
`src/fep_formal/catalogue/registry.py` validates and merges them. The generated
runtime field remains named `lean_sketch` for API compatibility. The reviewed
invariant, formal Lean identifiers, and explicit assumptions define the row's
**theorem proxy** and scientific scope in `config/theorem_maturity.yaml`.
Compilation without `sorry` establishes that exact Lean body only; it does not
promote the semantic disposition or prove the full FEP concept.

## Sidecar release identity

For this repository, the [release procedure](docs/publication/release.md#prepared-220-pair-release)
takes precedence over the generic edit-date advice in the generated sidecar
guide. Keep `.aii/config.yaml` field `meta.updated` equal to the release date
in `CITATION.cff`, including during documentation edits. Check the result
with `uv run python docs/release_check.py` before submitting a sidecar change.

## Which document is current

| Document | Role | Status |
| --- | --- | --- |
| [README.md](README.md) | Project overview, first run, release line, contracts | Authoritative |
| [.github/README.md](.github/README.md) | GitHub landing projection of the root README, with rebased local links | Generated; edit the root README |
| [AGENTS.md](AGENTS.md) | This agent contract; per-directory `AGENTS.md` files refine it | Authoritative |
| [CONTRIBUTING.md](CONTRIBUTING.md) | Environment, check tiers, repository rules, PR conventions | Authoritative |
| [TODO.md](TODO.md) | Canonical open-only backlog, one linked Issue per row | Authoritative |
| [CHANGELOG.md](CHANGELOG.md) | Release changes and their evidence boundary | Authoritative |
| [docs/release.md](docs/release.md) | Release procedure and gate | Authoritative |
| [SPEC.md](SPEC.md) | Functional specification of the validated catalog | Authoritative |
| [ISA.md](ISA.md) | Ideal state, anti-criteria, evidence gates and accepted source checkpoints | Authoritative; dated in its front matter |
| [Next-step campaign](specs/comprehensive-next-steps/README.md) | Active dependency graph, work-package contracts and current pickup point | Active implementation plan; acceptance remains package-specific |
| [PAI.md](PAI.md) | Agent command interface | Authoritative |
| [HANDOFF.md](HANDOFF.md) | Next-reviewer protocol and evidence receipt, dated 2026-10-11 | Dated snapshot |
| [SCOPE-2026-09-30.md](specs/comprehensive-science-improvement/SCOPE-2026-09-30.md) | Retained preimplementation baseline of that day's scope review | Dated snapshot |
| [SCOPE-2026-10-08.md](specs/comprehensive-science-improvement/SCOPE-2026-10-08.md) | Scope review of that day; every candidate is filed as an Issue and tracked in `TODO.md` | Dated snapshot |

When a snapshot and an authoritative document disagree, the authoritative
document wins.

## Source of truth

- `config/catalogue_metadata.yaml` — schema-2 roster seal, family membership,
  titles, areas, Mathlib hints, and compile-maturity metadata.
- `config/theorem_maturity.yaml` — maintained semantic review records for the
  catalog theorem proxies; `docs/theorem-maturity-audit.md` is generated from
  this file.
- `config/formalism_novelty.yaml` — maintained expansion ledger with earlier
  nearest topics, invariants, carrier deltas, and required `FEPComposed`
  bridges.
- `config/formalism_relations.yaml` — maintained derivational-formal,
  theorem-pairing, conceptual, and blocker relations plus retained capability
  status/evidence. Never infer these from shared imports; both theorem-backed
  kinds require qualified Lean witnesses. Shared imports never create
  scientific-dependency edges.
- `src/fep_formal/catalogue/bodies/*.py` — family-owned canonical Lean bodies.
- `src/fep_formal/catalogue/registry.py` and `latex.py` — validated body registry
  and deterministic theorem-signature projection.
- `src/fep_formal/catalogue/generation.py` — catalog join for checkout and
  package projections.
- `config/topics.yaml` and `src/fep_formal/data/topics.yaml` — byte-identical,
  generated catalog projections; never author either by hand.
- `scripts/_maint_build_topics_catalogue.py` — YAML regeneration.
- `scripts/_maint_build_fep_all_lean.py` — tracked family-shard and compatibility
  aggregate regeneration. Its check covers every manifest-owned output.
- `src/fep_formal/formal/manifest.py` — explicit foundation, leaf-composition,
  and aggregate resource roster. Cross-topic proofs live in
  `formal/compositions/*.lean`; `formal/composed.lean` is the import-only
  aggregate. `scripts/_maint_build_formal_modules.py` projects the manifest
  into the workspace.
- `lean/FepSketches/families/*.lean` — generated family topic modules with
  unchanged public namespaces; composition leaves import their actual families.
- `lean/FepSketches/fep_all.lean` — import-only whole-catalog compatibility target.
- `src/fep_formal/output/evidence.py` — frozen readiness/status models and their
  process-free snapshot builder; CLI JSON projects those same type/function
  objects. Native/full evidence policy and manuscript
  claim sentences.
- `src/fep_formal/verification/formalism_audit.py` — declaration and axiom audit
  with typed receipts.
- `src/fep_formal/output/formalism_atlas.py` — coverage-graph SVG/HTML renderer.
- `docs/manuscript/*.md` — authored chapters, rendered into `output/manuscript/`.
- `ISA.md` — ideal-state criteria, anti-criteria, and evidence gates.
- `TODO.md` — canonical open-only backlog; completed work is not retained as
  struck-through rows.
- `HANDOFF.md` — dated next-reviewer protocol and evidence snapshots; the
  [next-step campaign](specs/comprehensive-next-steps/README.md) owns the active
  implementation graph and pickup point.
- `src/fep_formal/output/provenance.py` — versioned source-owner roster
  (`OWNER_MANIFEST_VERSION`, `SOURCE_OWNER_ROSTER`). New files under
  `src/fep_formal/**/*.py` or `scripts/*.py` fail report and native receipts
  fail-closed until reviewed into the roster; roster growth is a coordinated
  evidence refresh (the completed refresh is recorded in
  [CHANGELOG.md](CHANGELOG.md); a further roster change re-opens the
  requirement), not a per-PR append. Sanctioned
  per-PR alternatives: fold new code into an existing owner or keep tooling
  slice-local under `specs/`.

Never hand-edit `config/topics.yaml`, `src/fep_formal/data/topics.yaml`,
`lean/FepSketches/fep_all.lean`, any manifested `lean/FepSketches` formal resource,
`docs/formalism-coverage.*`, `docs/formalism-atlas.*`, or generated manuscript
output. Use the owner-provided generators and their `--check` modes.

## Maintaining documentation

Use American English in maintained prose and comments. Preserve exact public
identifiers, quotations, external titles, and receipt-bound historical bytes.

Use **FEP_Formal** for the project and `fep_formal` for the checkout/repository.
Use `fep_formal` for the real Python distribution/import namespace and `fep-formal`
for the CLI. Historical titles, external integration paths, environment
variables, citation versions and accepted receipts retain their exact identities.

Root `README.md` is the canonical project overview and packaging long description.
`.github/README.md` is its generated GitHub presentation, with local links rebased
from the `.github` directory. After editing the root overview, regenerate it with
`uv run python docs/check_links.py --write-github-readme`; do not edit the mirror
by hand. The existing strict `--include-root` link check also refuses missing or
stale mirror bytes and scans maintained `.github` Markdown. See
[.github/AGENTS.md](.github/AGENTS.md) for repository presentation and workflow rules.

Directory READMEs explain responsibility and entry points; their AGENTS files
state local ownership and verification constraints. Keep the required-check list
below as its single owner, and link to canonical configuration or generated
inventories rather than copying changing rosters. Audit maintained prose against
actual source behavior. Mark dated reviews as dated, and preserve frozen specs,
receipt-bound captures and generated outputs under their existing contracts.

## Execution contract

- `uv run fep-formal catalogue` is explicit offline mode. It creates deterministic
  catalog artifacts and reports zero verified topics. It performs strict
  YAML/schema/source-parity validation and generates offline figures, manuscript
  variables, the unified appendix, and a report. It records
  `verified_topics: 0` and `capabilities.verification: false`.
- `uv run fep-formal verify` is the Lean-only native compile path. It requires
  the built pinned Mathlib cache but does not call Hermes, OpenGauss, or the
  full pipeline. Use `--receipt PATH --fail-on-warnings` for publication-grade
  native evidence. With `--receipt` it writes a typed, source-digest-bound receipt.
- `uv run fep-formal atlas` projects the canonical coverage graph to offline SVG
  and accessible HTML; `--check` is a non-mutating freshness gate. The graph distinguishes
  derivational formal edges from checked formal pairings that place two endpoint
  laws side by side without asserting implication. Both name qualified Lean
  witnesses; conceptual and blocker edges remain visibly non-proof evidence.
  It carries no compilation or full-run claim.
- `uv run fep-formal dashboard` evaluates the typed numerical witnesses and
  projects their shared model to offline SVG and accessible HTML; it is
  explanatory non-proof evidence, and `--check` is non-mutating. It renders a
  shared immutable model; every witness names theorem mirrors, parameters,
  typed exact checks with per-check tolerances, and boundary behavior.
- `uv run fep-formal run` is strict full mode. It requires configured Hermes,
  OpenGauss, Lean, Lake, and a complete pinned Mathlib build. This is the default
  for the programmatic API. It also requires the isolated `gauss --version` availability probe,
  writable configured output and persistence destinations, and Hermes
  credentials as defined in [Configuration](docs/configuration.md). The
  [OpenGauss guide](docs/opengauss.md) owns the credential-safe probe behavior. It executes one Hermes + Lean +
  SQLite session per selected topic. Every selected row must compile without
  `sorry` or Lean warnings, and a requested review workflow must complete its
  post-compile review turn. A topic succeeds only when the Hermes-derived
  sketch compiles without proof holes. Any failed capability or topic makes the
  pipeline incomplete and prevents a successful report.
- Missing capabilities, failed topics, or artifact errors produce a failed
  result and no successful report. **Missing capability or incomplete stage →
  `complete: false`, no report directory.**
- A full-mode report's `complete: true` means all *selected* topics passed (via
  `FEP_FORMAL_MAX_TOPICS` or the default full catalog). It is publication-ready
  only when `validate_report_receipt(...).claim_ready` independently validates
  the complete full-mode artifact set. Catalog-mode completion is never
  Hermes or Lean evidence. A native receipt is separately claim-ready only for
  the live-source-bound sealed roster, actual compiler output matching the pin,
  the resolved Mathlib revision, and zero errors, warnings, or `sorry`.
- `run_validation_checks` is read-only. Dependency acquisition belongs only to
  `uv run fep-formal setup` and is bounded by `FEP_FORMAL_SETUP_TIMEOUT_SEC`.
  It never downloads Mathlib, invokes a build, creates a database, or writes a
  report. The explicit setup command performs dependency acquisition and
  `lake build` with a bounded timeout.
- `preflight` JSON output is advisory subject to additive field changes between
  releases. Stable referential queries use the CLI exit code and `status` field.
- `uv run fep-formal status` composes a read-only evidence-currency report from
  existing checks; exit 0 means the report composed, not that evidence is
  current.
- `uv run fep-formal topic <id>` verifies one exact topic with the same workflow
  choices as `run`.
- `uv run fep-formal report` runs catalog mode and emits a complete report.
- Python 3.14 is the only accepted validator environment (see
  `.python-version`); `requires-python >=3.11` in `pyproject.toml` is the
  packaging floor, not the validator contract.

These witnesses expose computational behavior and boundary cases but
never replace native Lean or axiom-audit evidence. The declared test gate
requires at least 89% line coverage. Branch coverage, hosted wheel
compatibility, native compilation, and full-mode acceptance need their own
scoped evidence.

The same split Python/Chrome coverage XML must also pass the measured package
line floors in [docs/coverage-floors.json](docs/coverage-floors.json). The
[coverage guide](docs/coverage-branch.md) records their baseline and scope.
These floors do not measure branch arcs or supply native/scientific acceptance.

## Required checks

This block is the single owner of the required-check list. `docs/development.md`,
`docs/testing.md` and the root overview/specification/handoff link here instead
of re-listing it. Their source-owner and execution references also link to this
document. Setup examples remain examples rather than a second gate list, and
`tests/test_check_inventory.py` fails if a command below is neither executed in
`.github/workflows/ci.yml` nor on that test's commented hosted-only/local-only
allow-lists, if CI runs a gate that is missing here, or if those reference
sections duplicate the maintained definitions. Add a check to CI and to this
block in the same change.

The local executable projection is `bash scripts/gate.sh <arm>`
([arms and measured times](docs/gates.md)); CI calls the same arms (`static`,
`catalogue`, `docs`, `gnn`), and the inventory test resolves those calls back
to the commands below.

The `gnn` arm installs the shared GNN–FEP reader from the revision the custody
pin records: `gnn_pin_revision` in `scripts/gate.sh` prints that pin's `gnn`
commit, and `uv run --with` installs it. Nothing of the reader is vendored here,
so pin parsing, the pointer rules and the specification parser are the pinned
revision's; [`.github/GNN.md`](.github/GNN.md) records what the job parses.

Ruff checks all active Python tooling, including slice-local specs. The narrow
historical/generated/pinned-input exclusions in `pyproject.toml` follow
`specs/AGENTS.md`; their bytes remain unchanged. Strict mypy covers the package,
scripts, docs, and the render-dependency and native-supplement helpers at the
Python 3.14 validator target. Ruff uses the Python 3.11 packaging floor. The static Q7 parser/serializer
parity capture covers the supported Python 3.11–3.14 range. The installed-wheel matrix checks
Python 3.11–3.14 compatibility separately. Exceptions preserve
declared error or compatibility contracts and must be justified at the affected
line.

For credential-free local test runs, set `FEP_FORMAL_LIVE_TESTS=0` explicitly.
The [test contract](tests/AGENTS.md) explains the provider families whose
selection can otherwise depend on ambient credentials.

Hosted Python, isolated Chrome and serial Lean pytest components retain their
complete warning-inventory logs with CLI warning visibility enabled. This
measurement precedes any narrowing of the existing filters; it does not turn
warnings into errors or change Lean's zero-warning acceptance. The serial lane
also retains its per-case JUnit file so actual compiler-review outcomes and
skip reasons remain independently inspectable. Distribution,
supplemental specs and nested/consumed warnings retain separate measurement
boundaries. The production-capture executor is unchanged.

```bash
uv lock --check && uv pip check
uv run pytest tests/test_composition_source_inventory.py -q -n 0 --no-cov
uv run python scripts/_maint_build_topics_catalogue.py --check
uv run python scripts/_maint_build_fep_all_lean.py --check
uv run python scripts/_maint_build_formal_modules.py --check
uv run python scripts/theorem_maturity_audit.py --check
uv run python scripts/build_formalism_coverage.py --check
uv run python scripts/_maint_build_lean_landscape.py --check
uv run python scripts/build_formalism_atlas.py --check
uv run python scripts/build_formal_kernel_dashboard.py --check
uv run python specs/openai-math-methods/generate_package_methods.py --check
uv run python specs/identity-cutover/generate_legacy_stubs.py --check
uv run fep-formal --project-root . methods check --output-root docs/mathematical-positioning
uv run pytest specs/openai-math-methods/test_methods.py \
  specs/openai-math-methods/test_upstream.py \
  specs/openai-math-methods/test_visualization.py -q --no-cov
uv run pytest specs/cascadia-experiments/test_proof_impact.py -q --no-cov
uv run pytest specs/cascadia-experiments/test_diagnostic_bounds.py -q --no-cov
uv run pytest specs/gnn-semantic-witness-v1/test_composition.py -q -n 0 --no-cov \
  --junitxml=output/gnn-composition-acceptance.xml
uv run python scripts/audit_formalisms.py \
  --receipt output/formalism-audit.json
uv run python docs/theorem_ref_audit.py
uv run python docs/citation_audit.py
uv run fep-formal catalogue
uv run python scripts/render_manuscript.py --check
uv run python scripts/build_render_fonts.py --check
uv run python scripts/check_render_log.py --verify-receipt
uv run python scripts/build_manuscript_figures.py
uv run python scripts/build_manuscript_figures.py --check
uv run python -B specs/gnn-runner-execution/validate_retained.py
uv run python -B specs/gnn-runner-execution/test_validate_retained.py
uv run pytest specs/publication-browser-acceptance/test_validate_acceptance.py -q --no-cov
uv run python specs/publication-browser-acceptance/validate_acceptance.py --collect output/python-acceptance-collection.json
uv run pytest tests/ -q --cov=src --cov-report=xml --cov-fail-under=89 -m "not serial_lean"
uv run python docs/check_coverage_floors.py --coverage coverage.xml
uv run mypy src scripts docs specs/publication-browser-acceptance/wait_render_dependencies.py specs/publication-browser-acceptance/native_supplement.py
uv run python -m mypy --no-incremental src/fep_lean/__init__.py
uv run ruff check .
uv run ruff format --check src tests scripts docs specs/openai-math-methods specs/cascadia-experiments specs/gnn-runner-execution specs/publication-browser-acceptance specs/identity-cutover
git diff --check
uv run python docs/check_links.py --strict --include-root
uv run python docs/md_hygiene.py --strict --include-root
uv run python docs/pin_audit.py --check-latest
uv run python docs/xref_audit.py
uv run python docs/check_orphan_compiles.py
uv run --frozen --no-sync --with "generalized-notation-notation @ git+https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation@$(gnn_pin_revision)" python -B -m gnn.importers check --repo . --pin specs/gnn-bridge-w2-source-custody/source-pin.json --pin-party gnn --require-pointer --workflow .github/workflows/ci.yml --job gnn-conformance
uv run python specs/gnn-bridge-q5-artifact-proof/generate_probe.py --check
uv run python specs/gnn-bridge-q7-continuous-ou-proof/generate_probe.py --check
uv run python specs/cascadia-geo-act-proof/generate_probe.py --check
uv run python specs/geo-infer-notation-bridge/check_geo_notation_bridge.py --check
```

Native Lean checks need the built pinned Mathlib cache (`lake exe cache get`).
Run them for the local Full tier. The hosted `lean` job also executes this lane.

```bash
(cd lean && lake build FepSketches)
uv run pytest tests/ -q -m serial_lean -n 1 --no-cov
uv run fep-formal verify --fail-on-warnings --receipt output/native-verification.json
uv run python specs/cascadia-experiments/verify_diagnostic_bounds.py --compile output/cascadia-diagnostic-bounds
uv run python specs/cascadia-experiments/verify_diagnostic_bounds.py --check output/cascadia-diagnostic-bounds
uv run python specs/gnn-semantic-witness-v1/verify_composition_native.py --output output/gnn-composition-native
```

When reusing a checkout after changing package metadata or the README,
[refresh the generated metadata before collection](docs/development/gates.md#keep-the-approved-test-collection-stable-across-builds).
Preserve the pre-run collection and any rejected records.

Run the isolated live Chrome pair and its exact membership aggregate of
`validate_acceptance.py` for the local Full tier. Hosted CI runs both checks
and the `distribution` installed-wheel matrix. See [the test
contract](docs/testing.md) for their evidence boundaries.

The listed Q5/Q7 `generate_probe.py --check` and GEO notation checks validate
retained static artifacts without a sibling checkout. CI runs all four. Q5/Q7
generation establishes fixture/probe/manifest freshness, not current
GNN-renderer custody or native evidence.

Live source-custody and current native-receipt checks require the explicitly
named GNN pair: `fep-formal bridge status --gnn-root PATH`, both emitters'
`--check`, and the applicable `verify_native.py --check --gnn-root PATH
--receipt PATH`. These additional live checks are conditional, are not
executed by automatic CI, and never repair content drift. Select the exact receipt for
the claimed artifact proof. Historical Q5/Q6 receipts remain historical after
a source re-pin; a fresh Q7 receipt establishes only its own checked native
statements and source pair.

Do not claim Lean verification from catalog mode or from generated manuscript
values. Native compilation and full Hermes/OpenGauss execution are distinct
evidence planes; state exactly which validated receipt supports a claim.

## Reviewing a change to a mathematical claim

1. Identify the topic and inspect its source and assumption review using
   [the worked example](README.md#follow-a-claim-to-its-assumptions).
2. Compare quantifiers, supports and finiteness conditions in the theorem,
   the semantic review and the manuscript. For a policy score also record
   the horizon, preference law and optimization direction.
3. Follow the [specification contract](specs/AGENTS.md) for historical evidence.
   Link a moved target from a maintained guide when a receipt binds the old text.
4. Select the [check tier](CONTRIBUTING.md#check-tiers) for the files changed.
   Distinguish source inspection, numerical checks and native compilation in
   the review record. Identify the declaration actually checked.

## Ordinary pull request integration

Use the [check tier in CONTRIBUTING](CONTRIBUTING.md#check-tiers). For the
Full tier, use a qualified offline runner with the clean pull-request head
and the reviewed base. Prepare pinned dependencies and record any required
live pin observations before the offline execution. Retain each command's
terminal result and artifact digests with the reviewed head, tree, base,
runtime, and dependency identities.

Full evidence covers the [required checks](#required-checks), including the
[Python gate arms](docs/gates.md) and their membership and coverage validation.
Both real Chrome cases must pass. Retain strict native Lean verification
and serial checks, the pinned GNN conformance output, and the other required
results for the same candidate. Revalidate changes to the reviewed source or
its required inputs before applying the result.

Use the approved publication service to attest each live required status
against the exact commit and the evidence for that context. Record
the pinned GNN conformance gate separately. Retain the separate Full results in the merge record. Honor the active
branch protections and verify the reviewed tree at the resulting main
commit.

GitHub Actions provides supplemental evidence for ordinary integration.
[Versioned releases](docs/release.md) and explicitly [hosted publication
profiles](#full-automatic-pr-and-explicit-dual-shadow-acceptance-profiles)
have separate acceptance requirements and keep their own receipt identities.

## GNN bridge operations

`uv run fep-formal bridge --help` exposes explicit source pinning, emission,
read-only status, and numerical comparison receipts. Pass `--gnn-root`; normal
standalone tests require no sibling checkout. Source pins bind owner bytes,
not a perpetually refreshed HEAD. Default checks never regenerate reports.
The package tests include `tests/test_gnn_bridge_operations.py`.
Numerical agreement is not native proof or proof of current execution.


### Strict serial native producer and optional dual shadow

CI always selects the existing serial catalog node's strict, unfiltered
`verify_catalogue` operation and independently validates its fresh native receipt,
existing intent/API record and once-passing JUnit node. This is the reviewed CI
decomposition of the strict `fep-formal verify --fail-on-warnings` operation below;
local CLI and the default local catalog test remain unchanged. Missing, failed
or stale producer evidence fails; the job never hides it with another compile.

The manual `native_producer_shadow` input defaults to false. When selected, the
ordinary CLI additionally executes and its receipt is compared with the retained
first receipt on every non-duration field. Both actual execution origins and
workflow run/attempt/checkout bindings remain independently validated. Standard
native artifacts retain the existing intent/API records, without a new schema.
Until the versioned supplement is qualified, rollout of the native producer
requires actual full automatic PR/default and explicit dual-shadow acceptance.
No measured release speedup follows from this source change alone.


### Full automatic PR and explicit dual-shadow acceptance profiles

For hosted publication acceptance, the automatic code PR and fresh merged-main
profiles retain all 20 role contexts,
12 wheel cells, source-bound native evidence and independently scoped PDF
acceptance. Release supplement profile `native-api-cli-supplement-v1` requires
`run_lean=true`, `native_producer_shadow=false`, and the exact automatic run ID,
attempt and PR number. It may dispatch concurrently with automatic CI; that
reference is identity only. Release acceptance joins the exact terminal and
independently accepted automatic full profile, its five original artifacts/PDF,
and independently replayed supplement custody with two genuinely fresh 168-topic
API/ordinary CLI receipts equal on all non-duration fields. One producer node
is never described as a 640-case serial run. Fresh full merged-main acceptance
remains mandatory for these hosted publication profiles.

The disabled profile retains existing full manual debug behavior, including
optional shadow comparison. The versioned release supplement has separate
acceptance requirements. Actual checkout, source and synthetic parent/tree identities
remain distinct. Exact final test membership and a new closed validator/source
projection must qualify before this profile can replace release manual dual
execution. No production owner, compiler budget, retry or measured speedup is
changed. See `specs/publication-browser-acceptance/README.md`.


### Explicit hosted source-pair qualification

The dispatch-only [source-pair qualification workflow](.github/workflows/source-pair-qualification.yml)
selects explicit canonical FEP and GNN source SHAs and exports owner-generated
bridge/Q7 projections, real parser observations and a producer-validated native
Q7 receipt. Workflow, source and compiler identities remain separately recorded.
These artifacts have source/static-proof scope; the full catalog, full mode,
publication and release retain their own acceptance gates.
