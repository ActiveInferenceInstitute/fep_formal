# GNN bridge program

This document defines the design and operation of the bridge with
`GeneralizedNotationNotation` (GNN). The package command surface is maintained
in [`src/fep_formal/bridge/cli.py`](../../../src/fep_formal/bridge/cli.py); owner
selection, emission, and receipt checks are maintained in
[`src/fep_formal/bridge/operations.py`](../../../src/fep_formal/bridge/operations.py).
The [bridge contract](bridge-contract.md) owns the shared scientific and custody
boundaries. Current open acceptance work belongs in
[`TODO.md`](../../../TODO.md), not a completed-stage checklist.

FEP_Formal uses `fep_formal` for the repository and Python namespace.
The [W2 source pin](../../../specs/gnn-bridge-w2-source-custody/source-pin.json)
keeps the key `fep_lean`. The GNN mirror also keeps `docs/other/fep_lean/`.
The [migration guide](../../development/identity-migration.md#preserved-identities-and-follow-through)
explains why these names persist.

The mirrored version-0.7 contract retains its 2026-09-06 source epoch and
155-topic baseline. Use the [current source owners](../../../AGENTS.md#source-of-truth)
for the live catalog; changing that shared contract requires coordinated
review and publication on both sides.

The [design lifecycle](../README.md) governs bounded implementation slices. The
active catalog program lives in
[FEP research horizons](../fep-research-program/README.md); this bridge adds no
topics, formalism relations, atlas edges, or reserved `fep-NNN` identifiers.
Implemented artifacts include Q1–Q4 foundation modules, Q5–Q7 slice-local proof
probes, and the package bridge operations. Their existence is not a claim that
their retained receipts are current for a changed source pair.

## Why this program exists

GNN is a text-based notation for Active Inference generative models. Its
`docs/gnn/gnn_syntax.md` and `src/gnn/pipeline/step_registry.py` define its
syntax and processing surface. The [comparative manuscript chapter](../../manuscript/05d_comparative_analysis.md)
traces a discrete model from a GNN document to a finite generative model in
Lean. The matrix comparison assumes the renderer emits the specified layout
faithfully. Applying the result to a particular program requires checking that
assumption against its output.

## Parties and authority

| Party | Role in the bridge |
| --- | --- |
| FEP_Formal | Lean 4 semantic authority: laws, kernels, blankets, free-energy and decision quantities, and their proofs; the pinned workspace is the compilation authority |
| GNN | Notation and tooling authority: GNN document syntax, the pipeline step registry, render targets, and execution semantics |
| Interchange artifact | GNN document files carrying mandatory provenance back to the Lean source |

## North star

```text
named Lean generative-model definition
  -> deterministic projection (variables, index types, dependencies, parameters)
  -> GNN document with provenance
  -> GNN validate / ontology / render / execute (steps 3, 5, 10, 11, 12)
  -> execution artifacts (render and execution summaries)
  -> certificate: execution-derived quantities vs Lean-witnessed properties
```

and the reverse direction:

```text
GNN syntax and step inventory (docs/gnn/gnn_syntax.md; src/gnn/pipeline/step_registry.py)
  -> Lean AST and decidable well-formedness
  -> static and dynamic semantics
  -> denotations reusing FEP_Formal carriers (FiniteLaw, FiniteKernel, FiniteHMM, LinearGaussianParameters)
  -> FEP instantiation and renderer-preservation statements
```

Every arrow must be deterministic and name its evidence plane. An arrow that
requires judgment calls is a finding to resolve, not a pipeline stage.

## The two directions

- [Direction 1 — render and execute Lean-expressed generative models](direction-1-lean-to-gnn.md):
  from a Lean expression of a generative model to a GNN document the GNN
  toolchain renders and executes, with certificates back to Lean.
- [Direction 2 — formalize GNN steps and methods](direction-2-gnn-to-lean.md):
  from the frozen GNN syntax surface and step registry to Lean ASTs, decidable
  well-formedness, dynamic semantics, and alignment theorems on FEP_Formal
  carriers.
- [Bridge contract](bridge-contract.md): the shared, mirrored agreement both
  sides edit and honor.

## Model-kind alignment

The bridge contract aligns two model families:

| GNN model kind | FEP_Formal counterpart |
| --- | --- |
| Discrete POMDP family: `A` likelihood, `B` transition ordered `(next_state, previous_state, action)`, `C` preferences, `D` initial prior, optional `E` habit, `F[1]` variational-free-energy readout | finite carrier family: `lean/FepSketches/active_inference.lean` (`GenerativeModel`), `lean/FepSketches/finite_probability.lean` (`FiniteLaw`, `FiniteKernel`), `lean/FepSketches/temporal_inference.lean` (`FiniteHMM`) |
| Continuous linear-Gaussian family: `F/H/Q/R` with `prior_mean`/`prior_cov`, `x_t = F x_{t-1} + u_{t-1} + N(0,Q)`, `y_t = H x_t + N(0,R)` | smooth/stochastic carrier family: `lean/FepSketches/linear_gaussian_semigroup.lean`, `lean/FepSketches/scalar_gaussian_semigroup.lean`, `lean/FepSketches/continuous_time_markov.lean` |

The [factorized Lean denotation](../../../src/fep_formal/formal/README.md#factorized-gnn-payloads)
extends the discrete family for independent state factors and outcome
modalities. Lawful component tables give a joint payload satisfying the
payload fields of `DiscreteConforms`. `FactorizedConforms` adds document
conditions, verified for a two-factor Boolean exemplar. `GenerativeModel`
construction, ontology terms, and executable renderer qualification have
separate scopes.

### Likelihood axes in a factorized document

The declaration check reads the outcome dimension first and then the state
dimensions in the caller's `Naming.factorOrder`. Two factors can have the
same cardinality. In the Boolean exemplar, an axis list containing the first
factor twice would produce the same dimension list as the intended order:
`[2, 2, 2]`. Comparing dimensions alone cannot detect that substitution.

[Issue #283](https://github.com/ActiveInferenceInstitute/fep_formal/issues/283)
has three [executable axis controls](../../../specs/gnn-factor-order/README.md) for the shared full order.

| Candidate axis list | Required result in a strengthened conformance check |
| --- | --- |
| Each named factor occurs once | Accept its declared enumeration and check dimensions in that order. |
| One factor is duplicated and another is absent, with matching cardinalities | Reject by factor identity even though the dimension list agrees. |
| A factor is omitted and the likelihood declaration is shortened to match | Reject the missing factor independently of the shape check. |

A permutation of equal-size axes also preserves shape. If a format or renderer
fixes their semantic order, qualification needs an independent axis-to-factor
binding. A likelihood that depends on fewer factors can still be represented on
the full product by making its entries constant along unused axes.
The [restriction theorem](../../../specs/gnn-factor-order/Representations.lean)
proves that, given a joint state, this condition is necessary and sufficient
for a unique lawful table on the selected factors of a lawful likelihood.
The same module defines the explicit ontology check, unit habit and
conversion of log scores used at the payload boundary.

Blanket structure and the ontology bindings `s=HiddenState`, `o=Observation`,
`π=PolicyVector`, `u=Action` correspond to
`lean/FepSketches/markov_blanket.lean` and `lean/FepSketches/native_blanket.lean`.

## Decisions fixed by this design

1. **One interchange artifact.** GNN document files only. Any typed
   intermediate projection stays private to the emitter.
2. **Provenance is mandatory.** Every emitted document records source
   repository, commit digest, Lean module and definition, and generator
   identity in a provenance section.
3. **Deterministic projection or nothing.** No heuristic or model-based
   extraction sits inside the emitter; judgment belongs to the mapping
   review, not the pipeline.
4. **Evidence planes stay distinct.** Lean native compilation, semantic
   review, numerical witnesses, and GNN pipeline execution remain separate
   evidence classes. A GNN run never promotes a Lean claim, and a Lean claim
   never substitutes for an executed artifact.
5. **Two model kinds only.** Discrete/categorical and continuous
   linear-Gaussian. Anything else is out of scope until the contract is
   reopened.
6. **Misfit is reported, not repaired.** Where a projected model exceeds a
   backend, the GNN `unsupported` render status applies; the bridge never
   distorts a model to force a fit.
7. **No catalog or relation claims.** This program adds no topics, no
   formalism relations, no atlas edges, and reserves no `fep-NNN`
   identifiers. Future rows arrive only through the existing novelty and
   semantic-review gates.
8. **Inline-code cross-references only.** Cross-repo paths are written as
   code, never as markdown links, because each repository validates links
   independently and relative links across repositories would break on
   either side's hosting.
9. **Mirrored contract.** The canonical contract lives in this directory;
   the mirror lives at
   `GeneralizedNotationNotation/docs/other/fep_lean/bridge-contract.md`.
   Contract edits land in both checkouts in the same working session.
10. **Spec-first lifecycle.** A bounded spec under `specs/` precedes any
    code: no projection module, emitter, or Lean AST lands without an opened
    slice, and the slice's acceptance record owns implementation status.

## Evidence and acceptance

Source pinning binds reviewed owner bytes on the explicitly selected pair. It
does not establish renderer correctness or refresh an older native or execution
receipt. Generated probes are static artifacts; native compilation establishes
their exact Lean statements under the pinned compiler and assumptions. Numerical
agreement and runner execution remain separate evidence planes.

The [Q5](../../../specs/gnn-bridge-q5-artifact-proof/README.md),
[Q6](../../../specs/gnn-bridge-q6-activeinference-artifact/README.md), and
[Q7](../../../specs/gnn-bridge-q7-continuous-ou-proof/README.md) contracts own
their distinct table, embedded-input, and scalar-OU coefficient claims. Select
the exact receipt and validate its source pair, manifest, toolchain, and outputs
before making a current claim. A fresh Q7 capture does not refresh Q5 or Q6.

The documented [continuous extraction boundary](../../../specs/gnn-bridge-p4-continuous-spike/REPORT.md)
and other dated slice reports remain scientific provenance. New model kinds,
extraction policies, or semantic claims require a bounded slice and explicit
review under the [design lifecycle](../README.md).

### Finding the Lean declarations behind the emitted models

The emitted [Boolean model](../../../specs/gnn-bridge-p1-finite-spike/gnn-input/FepLeanSymmetricBool.md)
and [continuous OU model](../../../specs/gnn-bridge-p4b-continuous-emission/gnn-input/FepLeanContinuousOU.md)
cite current workspace lines and declarations. The earlier
[P1 report](../../../specs/gnn-bridge-p1-finite-spike/REPORT.md) and
[P4b report](../../../specs/gnn-bridge-p4b-continuous-emission/REPORT.md)
retain line references from their own 2026-09-03 and 2026-09-04 runs as
historical bytes. Use the declaration names below to locate fields if the
Lean layout moves again.

| Model field | Where to look in Lean |
| --- | --- |
| Boolean parameters | [`FEP.ActiveInference.symmetricBoolModel`](../../../lean/FepSketches/active_inference.lean) uses `fairBoolLaw` for the initial state and preferences, and `fairBoolKernel` for transition and likelihood. The projection supplies `trueBiasedPolicyPrior`. |
| Boolean prediction and scores | In [`active_inference.lean`](../../../lean/FepSketches/active_inference.lean), follow `predictedState`, `predictedOutcome`, `variationalFreeEnergy` and `policyPosterior`. The risk and ambiguity decomposition uses `expectedFreeEnergy_eq_risk_add_ambiguity` with `symmetricBoolModel_fullSupport`. |
| OU dynamics, prior and filter | [`FEPComposed.SmoothReferenceKernel`](../../../lean/FepSketches/compositions/smooth_reference_kernel.lean) defines `selectedDynamics`, `selectedPrior` and `selectedFilter`. The stationary variance result is `selectedDynamics_stationaryVariance`. |
| OU transition | [`ScalarOUParameters`](../../../lean/FepSketches/scalar_gaussian_semigroup.lean) defines `decay` and `transitionVariance` for the coefficients `F` and `Q`. |
| OU observation | [`observationKernel`](../../../lean/FepSketches/compositions/gaussian_filter.lean) uses the state as the observation mean. [`selectedGaussianFamily`](../../../lean/FepSketches/posterior_convergence.lean) supplies the noise variance. |

The current continuous model's `lean_structure` field, the [Q7 fixture](../../../specs/gnn-bridge-q7-continuous-ou-proof/fixtures/FepLeanContinuousOU.md),
and the [Q7 probe](../../../specs/gnn-bridge-q7-continuous-ou-proof/generated/probe.lean)
use the declared `FEPComposed.SmoothReferenceKernel` namespace. Both model
signatures name `docs/gnn/gnn_syntax.md`. Earlier retained slice reports and
receipts preserve their original spellings as historical bytes.

A successful emission check establishes that the emitter reproduced the text. Correcting
the text itself requires [reviewing and regenerating the pair](#re-pin-runbook-canonical-order).

### Which ontology does a GNN label use?

The six GNN files in the [source pin](../../../specs/gnn-bridge-w2-source-custody/source-pin.json)
cover notation and its dependencies. To check the
vocabulary, the [ontology replay](../../../specs/ontology-bridge/README.md#compare-the-ontology-export-with-the-copy-bundled-in-gnn)
also reads three files from the GNN ontology module. Of 64 labels, 15
resolve to the same term in both snapshots and 47 remain unresolved in
both. The current ontology also maps `LikelihoodMatrix` to `term-likelihood`
and `PriorOverHiddenStates` to `term-prior`. Run
`fep-formal methods ontology term-likelihood` and follow the
[reviewed links](../../../specs/ontology-bridge/links.yaml) to read the
Lean hypotheses.

## Reading order

1. This README.
2. [Bridge contract](bridge-contract.md) — the shared rules both sides honor.
3. [Direction 1](direction-1-lean-to-gnn.md) and
   [Direction 2](direction-2-gnn-to-lean.md).
4. Background: [FEP background](../../research/fep-background.md) and
   [formal-kernel methods](../../research/formal-kernel-methods.md); on the GNN side,
   the mirror folder `GeneralizedNotationNotation/docs/other/fep_lean/`.

## Source pin and conformance job

The repository has no `.github/gnn-pin.json` and no `gnn-importer-pin/v1`
record. The canonical custody file is
[`specs/gnn-bridge-w2-source-custody/source-pin.json`](../../../specs/gnn-bridge-w2-source-custody/source-pin.json),
which uses `schema_version: 1`. Read the `commit` and `owners` fields in both
`fep_lean` and `gnn` for the stored pair. The commits identify source
references. The owner hashes identify the exact files, which can change
while a reference stays fixed.

The source pin for the [import audit](../../development/testing.md) records FEP_Formal
`ece0f0c97b6a77ff8f63a2c9a063f4c1e1d04212` and GNN
`16188499178b1c6249eb16315900a8961108b850`. Of the 331 FEP source files,
four changed since the state-resolution update. They are the Lean header
parser, its [legacy type stub](../../../src/fep_lean/lean_source.pyi), the
catalogue generator and the coverage reporter. The six GNN files stayed
identical. In both emitted models only `source_commit` and
`source_owners_sha256` changed. The parameters, equations and ontology
annotations are byte-identical. A static proof for this pair requires a
fresh Q7 capture. Historical receipts retain their original inputs.

In the December 29 state-resolution update the FEP reference was
`b0d9300b1955621dfed9ae042c2f07c85bef5f45`. The roster grew from 329 to
331 files with the addition of [state resolution](../../../src/fep_formal/formal/state_resolution.lean)
and [generalized inference](../../../src/fep_formal/formal/generalized_inference.lean).
Both model signatures changed while the numerical fields stayed identical.

For the 2.6.0 release the pin recorded 329 FEP owners with reference
`0cd1da6bf52933524d8aa216d98715e82932e736` and six GNN owners with reference
`16188499178b1c6249eb16315900a8961108b850`. The FEP roster had expanded to
include six Lean modules and the implementation and compatibility stub for
`jet_control`. Use the linked record for later snapshots.

The [rewritten history renewal](../../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#rewritten-history-renewal-2026-12-25)
documents a different pair. Hosted Q7 run 51875888436 checked the twelve
static statements for FEP `0e32b259fee25c537d9a9d9d49ad995cee2163a8`
and the same GNN reference. Each later pair needs its own qualification.
The earlier [manuscript citation renewal](../../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#manuscript-citation-renewal-2026-12-24)
records the one owner changed for the published 2.2.0 citation.
The earlier [release candidate source renewal](../../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#release-candidate-source-renewal-2026-12-23)
records the five changed FEP owners, the refreshed model signatures, the
renewed scalar render provenance and proof manifest, and the correction of
stale emitter annotations. The earlier [GNN dependency review](../../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#gnn-dependency-review)
records the GNN lock update to `66cb7e44`; the pin later moved to `84d551bb`
for the docutils floor in #439. The earlier [package build review](../../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#package-build-requirements)
identifies the three FEP owners changed at that checkpoint.
The [toolchain patch review](../../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#toolchain-patch-review)
gives the replay commands for the scalar program.

The earlier [lockfile review](../../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#lockfile-review)
isolates the effect of a dependency update. Only `uv.lock` changed within
these inventories. The finite and continuous channels, emitted scalar
program and Lean statements retain their previous meaning. The
[earlier checkpoint](../../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#dependency-checkpoint)
also changed the package metadata.

An earlier verifier review paired FEP `a2e373b6083421a38632f77f8ddca2b39d85984e`
with GNN `6afbe61780837238cda9fde008b33ae539b3a818`.
Only [`LeanVerifier`](../../../src/fep_formal/verification/lean_verifier.py)
changed among the 323 FEP owners at that checkpoint.
Each verification now removes only the temporary source it created. Both
emitted documents changed only in `source_commit` and
`source_owners_sha256`. The GNN revision and all six GNN owners stayed
fixed. The [verifier checkpoint proof](../../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#verifier-cleanup-checkpoint)
covers scalar coefficients and prediction bounds.

### Earlier pair checkpoints

The [earlier December 13 checkpoint](../../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#source-pair-refresh-2026-12-13)
bound three FEP plotting changes at
`fab3336122175877060adadb2b02b19548837b2a` to the same GNN revision.
The discrete JAX scoring heuristic is outside that continuous model.

On December 1, 2026 the GNN entry bound six owner files at
`3f507ea140987e07da39f7b25aef9d3d29d8423f`, the frozen GNN 5.4.1 release
candidate (branch `claude/gnn-v5.4.1`), sealed pair-wide on 2026-12-01 for the
FEP_Formal 2.2.0 pair release. The `fep_lean` entry independently bound
FEP_Formal owner bytes at `0709496ef75ce99a787b83a51d48cab553353eee`, the 2.2.0
version bump. Relative to the 2026-11-30 seal (GNN 5.4.0 relicensing branch
head `37e75649898e2d5891c64558318a12e2b3a42a17` with FEP_Formal
`9ee0ab4b4fdc8371cb202b09622b90ca8e5f9fe0`), only GNN's `pyproject.toml` and
`uv.lock` changed on the GNN side. An earlier seal bound GNN
publication checkpoint `d5687ba31efd2607848c5e50c74ae08824cbc477` and
`1472a9f1489e1abe0863eaf3bd20e02c9ca87d38`, and GNN v5.3.0 source commit
`8db7dab691a9707854f7aa9622b3e2c269383332` matched its six reviewed GNN
hashes. [FEP_Formal #285](https://github.com/ActiveInferenceInstitute/fep_formal/pull/285)
records the reciprocal local checks and fresh native compilation of the
static Q7 probe. The qualification applies to the named source pair and
the probe's coefficient and prediction-bound statements.

The 2026-11-16 re-freeze at GNN `d38a2097` addressed extractor diagnostics
`GNN-E006` and `GNN-E007`, resealed the earlier syntax and FEP_Formal owner
digests, re-emitted both documents, and refreshed that pair's Q7 evidence.
Earlier Q5, Q6, and Q7 receipts retain their recorded source pairs.

### Conformance checks

The hosted conformance context is job key `gnn-conformance` with display name
`gnn conformance (pinned)`. [`.github/GNN.md`](../../../.github/GNN.md) owns
what that job parses: the shared GNN–FEP reader from the pinned revision, the
frozen-custody Q5 and Cascadia probe checks, the GEO notation bridge check
against `config/theorem_maturity.yaml`, retained runner evidence validation, and
the Gaussian composition replay controls. The job installs the pinned revision
to run the reader but does not check out a GNN working tree, so the pin's owner
digests are re-verified against a checkout by `bridge status --gnn-root PATH`
alone.
Run the same checks locally with `bash scripts/gate.sh gnn`; see the
[gate arms](../../development/gates.md).

## Operating the bridge

[W2 source custody](../../../specs/gnn-bridge-w2-source-custody/README.md)
describes the package operations contract, whose current implementation is
defined by the CLI and operations sources linked above. For the re-pin order, see
[Re-pin runbook (canonical order)](#re-pin-runbook-canonical-order) below.

Run from the FEP_Formal checkout, replacing `GNN_PATH` with the explicit GNN root:

```bash
uv run fep-formal bridge pin --gnn-root GNN_PATH
uv run fep-formal bridge emit --gnn-root GNN_PATH --model finite
uv run fep-formal bridge emit --gnn-root GNN_PATH --model continuous
uv run fep-formal bridge status --gnn-root GNN_PATH
uv run fep-formal bridge emit --gnn-root GNN_PATH --model finite --check
uv run fep-formal bridge emit --gnn-root GNN_PATH --model continuous --check
uv run fep-formal bridge verify-document --gnn-root GNN_PATH --model MODEL \
  --document PATH --fail-on-warnings
```

Pin only after reviewing the settled owner changes — on BOTH sides of the
pair: any `src/fep_formal/**` owner-file change (this repo) invalidates an
existing seal exactly as a GNN owner-file change does, so land FEP_Formal
owner edits BEFORE starting the pin cycle, or the cycle must re-run after
them (a pin sealed pre-change fails `bridge status` with
"owner content changed" on the touched files). Pin and emit are explicit
writes; status and `--check` never emit. A provenance-only migration uses
`emit --refresh-digests`; content drift is rejected, not repaired. The pin
records actual owner bytes separately from descriptive commit references.

Use `bridge certify --gnn-root GNN_PATH --results PATH` to compare one
identified result without writing. Add `--receipt PATH` for explicit JSON and
Markdown output, then use `bridge verify-certificate --gnn-root GNN_PATH
--receipt PATH`. Agreement does not establish that the current source produced
an older execution artifact, and never establishes native Lean proof.

Concrete artifact acceptance follows the selected slice's render, probe,
native, and current-source checks. Use the applicable Q5, Q6, or Q7 contract
linked above, the explicitly named source pair, and its exact receipt. A fresh
render invalidates dependent probe and native receipts; reproduce and validate
that evidence in dependency order.

P3 `certify.py` is a read-only historical numerical comparator
unless `--output PATH` is supplied. Its retained reports are not silently
rewritten by status. Package regression tests run without an adjacent GNN
checkout; live bridge checks require the explicitly named pair.

## Checking a native receipt from two checkouts

A schema-2 receipt records an execution. Its probe command contains the
absolute path after `-R` to the recording checkout's `src/fep_formal/formal`.
The [verifier](../../../src/fep_formal/verification/gnn_artifact_receipt.py)
checks that argument against its own root. Copying the JSON to a different
location is fine. Running the verifier in another checkout can produce
`native argv mismatch` even when both trees and all compiled imports match.

### Validate the original execution record

For [Q7](../../../specs/gnn-bridge-q7-continuous-ou-proof/README.md), set
`FEP_RECORDING` to the original FEP_Formal checkout, `GNN_ROOT` to the
reviewed GNN checkout and `ORIGINAL` to the retained receipt. Use absolute
paths. Set `ORIGINAL_SHA256` from the recording log.
Keep the recording root, resolved Lean and Lake executables, source
pair and compiled imports available.
Verify the original digest before and after both procedures.

```bash
set -eu
slice=specs/gnn-bridge-q7-continuous-ou-proof
test "$(shasum -a 256 < "$ORIGINAL" | cut -d " " -f1)" = "$ORIGINAL_SHA256"
(
  cd "$FEP_RECORDING"
  uv run --frozen --no-sync python "$slice/verify_native.py" --check \
    --gnn-root "$GNN_ROOT" --receipt "$ORIGINAL"
)
test "$(shasum -a 256 < "$ORIGINAL" | cut -d " " -f1)" = "$ORIGINAL_SHA256"
```

If the recording root is unavailable, report that this check remains
unverified. Preserve the record unchanged. Never edit the recorded command
to make a relocated check pass.

### Reconstruct the proof in a second checkout

The example below assumes both roots are available. Set `FEP_REPLAY`
to a different clean FEP_Formal checkout of the same
tracked tree. Prepare its locked Python environment, pinned Lean
toolchain and Mathlib cache using the [development setup](../../development.md).
Use the same reviewed GNN source. Record both commits and tree identities.
Use a new physical path outside both repositories for each compilation.
The compiler builds the required local imports. The subsequent check
reads the new receipt in the checkout that produced it.

```bash
set -eu
slice=specs/gnn-bridge-q7-continuous-ou-proof
test "$(shasum -a 256 < "$ORIGINAL" | cut -d " " -f1)" = "$ORIGINAL_SHA256"
test "$(cd "$FEP_RECORDING" && pwd -P)" != "$(cd "$FEP_REPLAY" && pwd -P)"
for repo in "$FEP_RECORDING" "$FEP_REPLAY" "$GNN_ROOT"; do
  git -C "$repo" rev-parse HEAD 'HEAD^{tree}'
  test -z "$(git -C "$repo" status --porcelain)"
done
test "$(git -C "$FEP_RECORDING" rev-parse 'HEAD^{tree}')" = \
     "$(git -C "$FEP_REPLAY" rev-parse 'HEAD^{tree}')"
run_dir=$(mktemp -d "${TMPDIR:-/tmp}/q7.XXXXXXXX")
fresh="$(cd "$run_dir" && pwd -P)/native.json"
test ! -e "$fresh"
(
  cd "$FEP_REPLAY"
  uv run --frozen --no-sync python "$slice/verify_native.py" --compile \
    --gnn-root "$GNN_ROOT" --receipt "$fresh"
  uv run --frozen --no-sync python "$slice/verify_native.py" --check \
    --gnn-root "$GNN_ROOT" --receipt "$fresh"
)
test "$(shasum -a 256 < "$ORIGINAL" | cut -d " " -f1)" = "$ORIGINAL_SHA256"
shasum -a 256 "$fresh"
```

### Compare the two results

Retain the complete original and fresh command vectors. Compare both
source snapshots, toolchain identities, compiled import digests, probe and
audit digests, theorem names, axiom reports and raw transcripts. Record
every difference. In the [two-root exercise](https://github.com/ActiveInferenceInstitute/fep_formal/issues/385)
all 26 import digests and 12 Q7 statements matched. Only the probe command
and dependency build output differed. A changed probe, binary, import,
flag, audit variant, theorem or axiom report warrants investigation.
Each receipt must pass at its own root before comparing results.

For public reporting, review `toolchain.binaries`, every `command` and
all stdout and stderr fields for machine-local paths, including usernames,
toolchain locations, checkout roots and temporary probe names. Redact only
a separately labelled derivative. Keep the originals and their digests
for verification. This procedure checks static coefficient and
real-arithmetic bounds. JAX execution requires its own evidence.

## Re-pin runbook (canonical order)

Settle and review the relevant owner edits on both sides before re-pinning.
The CLI performs one pair-wide pin; `--model` selects emission and document
verification, not a separate source-owner seal.

1. Inspect the explicit pair with
   `uv run fep-formal bridge status --gnn-root GNN_PATH`. A drift result identifies
   changes requiring review; status never repairs them.
2. Seal the settled pair once:

   ```bash
   uv run fep-formal bridge pin --gnn-root GNN_PATH
   ```

3. Emit both reviewed model documents:

   ```bash
   uv run fep-formal bridge emit --gnn-root GNN_PATH --model finite
   uv run fep-formal bridge emit --gnn-root GNN_PATH --model continuous
   ```

   For a provenance-only change, `--refresh-digests` permits only Signature
   custody updates; it rejects content drift. `certify` consumes `--results`
   and optionally writes `--receipt`; `verify-certificate` checks `--receipt`.
   `verify-document` consumes `--document` and supports `--receipt` and
   `--fail-on-warnings`. Emission does not consume these inputs.
4. Check both emitted documents and the pair without writes:

   ```bash
   uv run fep-formal bridge emit --gnn-root GNN_PATH --model finite --check
   uv run fep-formal bridge emit --gnn-root GNN_PATH --model continuous --check
   uv run fep-formal bridge status --gnn-root GNN_PATH
   ```

5. Complete any required fresh artifact/native acceptance under its selected
   slice contract. Publish the reviewed source and evidence changes through the
   repository's normal process; owner hashes and descriptive commit references
   remain distinct.
6. Update `.github/fep-lean-pair.json` in the GNN repository only after the
   intended FEP_Formal publication SHA is settled. Its pair reference is the final
   GNN publication change; it does not promote old evidence.

Canonical release references. `bridge pin` records each checkout's current HEAD
as the descriptive commit reference. When the intended reference is a release
commit whose tree the checkout matches but which is not the checkout HEAD — for
example a tagged release merge — seal with `bridge pin`, then set the two
`commit` fields to the exact release commits and verify every owner digest
against that commit's blobs (`git -C GNN_PATH show <commit>:<path>`). A digest
that disagrees with the live owner bytes is a re-drift: review it, never adopt
it silently. Re-emit both documents and re-run `status` after any reference
change; owner bytes and descriptive references remain separate claims.

Any GNN contract-owner edit (`pyproject.toml`, `uv.lock`, `src/gnn/main.py`,
the contract mirror, `docs/gnn/gnn_syntax.md`,
`src/gnn/pipeline/step_registry.py`) after sealing re-drifts the pair — land
all GNN content edits BEFORE re-pinning. The `src/gnn/**/*.py` implementation
tree is GNN-owned and is not pinned.

Mirror rule: `GeneralizedNotationNotation/docs/other/fep_lean/bridge-contract.md`
(the GNN side) and `docs/design/gnn-bridge/bridge-contract.md` on this side
must have matching normalized contract bodies. The status comparison splits
lines and excludes only rows starting with `| Canonical copy |` or
`| Mirror copy |`, which describe the two locations. Other body divergence
rejects; matching bodies do not waive either file's pinned source-byte checks.
