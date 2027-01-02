# Q7: fixed scalar OU artifact and coefficient-error certificate

This slice connects a canonical GNN JAX render of the P4b scalar OU document
to exact real one-step coefficients and bounds the error of its six embedded
binary64 parameters. The independently reviewed
[2026-10-05 source-pair capture](../comprehensive-science-improvement/evidence/public-q7-current-source-20261005-r1/summary.json)
passed all twelve stages and four closing checks on 2026-10-05. Its separate
native receipt binds the 291-input roster of that epoch and covers static coefficient
statements; generated-runner execution remains unverified.

The [proof report](REPORT.md) distinguishes this capture from the retained
2026-10-02 observations and the original [native JSON](native_receipt.json).
Historical receipts and failed attempts remain unchanged, with no promotion
of failed prefixes. Active GNN work is preserved. Package, hosted and H3
acceptance remain separately tracked in
[remaining acceptance](../comprehensive-science-improvement/NEXT.md).

The exact source model is `FEPComposed.SmoothReferenceKernel.selectedDynamics`
(rate 1, center 0, diffusion variance rate 2), its unit-duration `selectedFilter`,
and its centered unit-variance `selectedPrior`. The independent expected contract
requires `a = Real.exp (-1)`, `q = 1 - a^2`, identity observation, unit observation
variance, and passive control. This is not Q3 prior-gauge denotation: F and Q are
consumed here. P4b's declared `[1,1]` prior mean and emitted length-one vector are
explicitly frozen representations, not a claim of Q3 `ContinuousConforms`.

The artifact extractor reads literal assignments without importing or executing
the runner. Decimal source text is retained as an exact decimal rational, while
the parsed finite Python binary64 value is separately retained as an exact
dyadic rational. These values are not equated. No claim of correctly rounded
`Real.exp` evaluation is made: P4b currently uses powers of a rounded constant.

The Lean probe uses the pinned `Real.exp_one_near_20` bound to prove independently
that the actual dyadic F and Q are within `10^-15` of their exact OU formulas.
It then bounds one-step mean error by `epsilon * abs mean`, variance error by
`(2 * variance + 1) * epsilon`, and the stationary variance defect by
`3 * epsilon`. A nonstationary witness has mean 1 and variance 2, so replacing
prediction by the prior cannot pass the same narrow approximation bound. A
scalar Joseph-update identity connects the exact real arithmetic formulas.

The bounds concern real arithmetic over decoded coefficients. They do not bound
JAX arithmetic, solve operations, sampling, or accumulated trajectory error.
This slice proves no compiler/extractor correctness, generic LGSSM equivalence,
continuous path, SDE solution, control theorem, or physical applicability.

`refresh_render.py --fep-root ... --gnn-root ...` retains a canonical render under
this slice with before/after owner digests and exact input bytes. It invokes
`extract_pomdp_from_file(strict_validation=True)` followed by
`POMDPRenderProcessor._pomdp_to_gnn_spec` and public `render_gnn_spec(..., 'jax', ...)`.
An initial discovery run found that the generic dispatcher rejected this model
at a categorical A/B/C/D requirement; the parent repaired the dispatcher and
the final retained fixture is refreshed through that generic public route.
It never executes the emitted runner. `generate_probe.py --output-root PATH`
creates a fresh probe and manifest; `--check --output-root PATH` compares bytes
without writing. `--source-root PATH` selects the current source and parity input
profile; it defaults to this checkout. Generation refuses existing output paths.
The retained pre-cutover parity bindings were stale against the canonical
cutover source and were correctly refused. The October 28 hosted checkpoint
below explicitly refreshes the mutable working projections. Historical source-pair and native
receipts remain historical; no identity translation grants current acceptance. The parent
receipt engine owns source/toolchain/native custody and must check the manifest's
complete `receipt_contract` before accepting evidence. A generated manifest is
explicitly not native evidence.

The retained P4b `NUM_TIMESTEPS=1` observes the prior and never exercises F or Q:
`kalman_step(..., first=True)` skips prediction, and transitions run only for
`range(1, T)`. Separate numerical evidence must invoke `first=False` on a
nonstationary belief or use at least two samples. The GNN three-step nonstationary regression exercises that runtime route.
It remains execution evidence, distinct from the static coefficient proof.

## 2026-10-20 source-pair refresh

The [fresh native receipt](native_receipt_20261020_c06.json) binds GNN source
`c06d867efa914a52c76d584cacf2fff8ad5d01ea` and its recorded FEP source-owner set.
The owning render refresher renewed the emitted input, source-pin and owner
provenance, and the probe generator renewed the artifact manifest. The canonical
JAX runner, reviewed scaffold, Lean probe and all four historical
`native_receipt.json` files retain their earlier bytes.

A fresh compile and independent retained check passed on the recorded Lean
4.35.0 toolchain, including all twelve axiom reports with no compiler warnings
or admissions. Its scope is the static coefficient and real-arithmetic bounds
above; `runtime_execution_verified` remains false. It supplies no generated
runner, SDE or physical-model execution claim. Later source changes require
another fresh capture rather than editing this receipt's hashes.

The GNN paired workflow also checks current-Q7 source/provenance and generated
scaffold freshness on CPython 3.14. That read-only gate supplies no new native
proof evidence; the native receipt remains a distinct acceptance surface.

## 2026-10-20 Pillow 13 source epoch

The [new native receipt](native_receipt_20261020_e928.json) binds GNN
`e92883b22feb7a28f0b386e8aa2bc3d87236e459`, whose lock upgrades Pillow to 13.
The source pin and both emitted signatures were regenerated through the bridge
CLI, then the owning render refresher and probe generator renewed current
provenance. The actual JAX runner and Lean probe retain their earlier bytes.
The four original receipts and the earlier C06 receipt remain byte-identical
historical observations of their own source pairs.

A fresh native compile and retained check pass with all twelve standard-axiom
reports, no compiler warnings or admissions. The scope remains static binary64
coefficient approximation and real-arithmetic prediction bounds;
`runtime_execution_verified` is false. This capture does not renew generated
runner, SDE or physical execution evidence. Later source changes still require
fresh capture; the current-Q7 paired gate only checks read-only source freshness.

## Interpreter contract for the frozen scaffold

The [schema-1 serialization protocol](scaffold-serialization.md) retains all
reviewed AST fields, types and order, with absent/empty
`FunctionDef.type_params` normalized and CPython 3.15's normal/absent
`Import.is_lazy` and `ImportFrom.is_lazy` accepted without serialization.
Ordinary comments and locations are excluded; type comments are retained.
Unknown grammar, fields, nonempty type parameters and non-default lazy imports
fail closed. The schema-2 expected contract explicitly binds this serialization
and the independently reviewed new scaffold digest.

The [dated 2026-10-02 capture](../comprehensive-science-improvement/evidence/public-q7-final-source-20261002-r1/summary.json)
recorded 56,968 identical candidate bytes on real CPython 3.10.20, 3.11.15,
3.12.13, 3.13.16 and 3.14.4, with all 11 semantic/schema controls per runtime,
at SHA-256
`b34a350a0c66bd611c19cd87e2343592c6ee7d15ed2fd6e422b1f891597febec`.
The earlier 62,013-byte `f8dfe844…` observation is historical for the fixture
before its NumPyro-only branch was removed from the canonical JAX output.

The working [parity projection](generated/scaffold-runtime-parity.json) and
[canonical bytes](generated/scaffold-canonical.json) are mutable projections.
Their earlier bytes are bound by the 2026-10-05 source-pair capture. The current
2026-10-19 renderer adds quotes around the same model title in the module
docstring. Independent review confirms that all executable AST fields and six
parameter tables are identical. The exact new scaffold digest is
`0cf5e8b1afbfa7b82cd3c3cbaa5c22ba0931738030ed83195b944936a3a8b4ce`;
all five real CPython runtimes serialize the same 56,972 bytes. The complete
Lean probe and historical native receipts are unchanged. This parser refresh
supplies no new native or generated-runner execution evidence. A later source
change still requires fresh acceptance. Observe a current static parity projection
in a fresh directory with installed runtimes, without network access:

```bash
uv run --locked python specs/gnn-bridge-q7-continuous-ou-proof/generate_probe.py \
  --record-scaffold-portability --output-root output/q7-current-parser-observations
```

The observation directory is separate from retained records. To generate a fresh
probe, explicitly prepare a separate source profile containing its own matching
parity projection, then pass that profile as `--source-root` and a new
`--output-root`. Unit tests use clearly labeled synthetic profiles solely to test
schema acceptance and rejection; they supply no observed runtime evidence.

Candidate serialization parity is static syntax evidence. Actual
`scaffold_digest`, extraction and receipt validation still accept exactly
**CPython 3.14** and refuse unsupported interpreters before parsing. The
installed-wheel matrix checks both candidate parity and that refusal. Q5/Q6
whole-file custody has its own evidence boundaries. Their native and delivery
observations remain historical after the W2 source re-pin; this Q7 capture does
not refresh them. The previous Q7 native receipt is retained as history;
updating hashes cannot replace a new native capture.

Acceptance requires focused extraction/custody-negative tests, current render
provenance, exact probe regeneration, native compilation with no warnings or
`sorryAx`, and axiom reports containing only the established standard axioms.
The implementation is integrated; changes require fresh source-bound evidence.

## Earlier isolated native evidence and reproduction

This historical checkpoint retains its exact earlier source pair. The
[fresh full capture](../comprehensive-science-improvement/evidence/public-q7-final-source-20261002-r1/summary.json)
supersedes it for the newly checked native inputs; the prose update preserves
the capture-time preimage and does not change native input bytes.

The [public Q7 observation](../comprehensive-science-improvement/evidence/public-q7-closure-20261002-r1/summary.json)
records earlier recapture r3 accepted across 12 stages in 644.5096 seconds: seven actual
accepted substages of failed r2 were freshly revalidated, and stages 8–12
actually ran in r3. All 124 pure
controls pass without skips. The isolated GNN pair owns its Git checkout and
private copied runtime at exact commit
`536d949829f6aed11dc540e5c5dec77578b25016`; all 703 owners are bound, with
191 FEP and 291 native owners guarded. The active GNN checkout/output remain
outside this isolated work.

The exact [new native receipt copy](../comprehensive-science-improvement/evidence/q7-accepted-native-retention-20261002-r1/native-receipt.json)
has SHA-256 `b0ecf640fffa06f019d67c74a2d02e22715120165a98d218d61f49f98366bc3b`.
It records `native_claim_ready: true`, `runtime_execution_verified: false`,
the warning-free positive probe and all 12 standard-axiom results.
The public observation also records postcapture closure r2 accepted across
seven actual stages in 1,648.1618 seconds, including the real positive
axiom census and both wrong-F/wrong-Q native controls. Its outer process exits
0 with accepted transport. The dated [post-guidance observation](../comprehensive-science-improvement/evidence/public-q7-current-doc-20261002-r1/summary.json)
records independent review and three passing read-only checks with stable source
custody; that acceptance closes the portability backlog probe.
Full operator-custody records remain local. The public summary is observational;
only the separately validated official native receipt supplies the native claim.

For a new coordinated capture, refresh the exact selected owners first. Use a
fresh candidate path and the same explicitly named GNN root for both commands;
never overwrite the historical `native_receipt.json`:

```bash
GNN_ROOT=/absolute/path/to/GeneralizedNotationNotation
uv run python specs/gnn-bridge-q7-continuous-ou-proof/verify_native.py \
  --compile --gnn-root "$GNN_ROOT" --receipt output/bridge/q7-native-candidate.json
uv run python specs/gnn-bridge-q7-continuous-ou-proof/verify_native.py \
  --check --gnn-root "$GNN_ROOT" --receipt output/bridge/q7-native-candidate.json
```

## 2026-10-21 GNN 4.2 source epoch

The [fresh native receipt](native_receipt_20261021_gnn420.json) binds GNN
`0b0028aaa2cc3c40bddf47ac934a1f7e6b8644fe`, including package 4.2.0 and its
current compatible dependency lock. Bridge pin/emissions, canonical render and
probe provenance were regenerated with their owning tools. A fresh native
compile and retained check pass all twelve standard-axiom reports without
warnings or admissions. The canonical runner, probe and every historical receipt
retain their prior bytes. Scope remains static binary64 coefficient and
real-arithmetic bounds; generated-runner execution remains unverified.

## 2026-10-21 repaired GNN 4.2 entrypoint epoch

The [new capture](native_receipt_20261021_gnn420_startup.json) binds GNN
`fb67431ee073fa27c0ce0c9e9336c7ff50e5737b` after its direct/supervised Python
entrypoint repair and fresh manuscript render. The earlier 4.2 capture above
retains its original source identity. Bridge signatures, Q7 render provenance
and probe metadata were regenerated again through their owners; a new native
compile and independent retained check pass all twelve axiom reports without
warnings/admissions. The runner, Lean probe and historical receipts are unchanged.
Scope remains static coefficients and real-arithmetic bounds, without emitted
runner execution or a general Python import-safety theorem.

## 2026-10-21 final typed GNN 4.2 source epoch

The [final source-pair capture](native_receipt_20261021_gnn420_typed.json) binds
GNN `097328f40299de1469df1e4a5c027d535e3c7132`. Its direct-script guard reads the
actual optional runtime package state while satisfying static type checks.
The scientific runner, counts, manuscript inputs and Lean probe are unchanged;
strict manuscript/token/hydration checks still pass. Owner hashes nevertheless
changed, so bridge emissions, Q7 render provenance and the native capture were
freshly regenerated again. All twelve standard-axiom reports pass without
warnings/admissions. Earlier receipts retain their own identities. This remains
static coefficient/real-arithmetic evidence and supplies no generated-runner
execution or general import-safety proof.

## 2026-10-23 GNN 5.0 metadata and source epoch

The [new source-pair observation](review_20261023_gnn500.json) records the
FEP_Formal 2.0 authored source and GNN
`15b4bbe2cab77753981673f69bcbde0d2bc99203`. Canonical bridge pinning, both
emissions, render provenance, generated scaffold and probe freshness were
renewed through their owners. Historical receipts retain their original bytes.

The GNN runner adds fourteen result metadata fields and a `hashlib` import.
Independent AST review found the six parameter tables and all existing
filtering, Joseph-update, control, sampling and timing expressions unchanged.
The new fields report schema, parameters, axes, conditioning, precision,
interpreter/library versions and the script digest. Reading that digest can
refuse an unreadable script and contributes to execution overhead; this review
makes no speed claim. The old scaffold correctly refused the new runner before
reviewed admission. The new canonical scaffold digest is
`0a7efe879324b4234283615fe2caf92c473060a2c6c8228e32c1a3c6b41fdf25`.
No serializer rule, numerical tolerance or scientific assumption was relaxed.

All five real Python parser/serializer observations agree; the validator still
requires CPython 3.14. There were 413 passing extraction/custody controls and
three passing native positive/wrong-F/wrong-Q controls. A new typed native
receipt passed compilation and independent retained validation on Lean compiler version `4.35.0`
with the pinned Mathlib revision. Its exact hash is retained in the public
observation; the typed receipt stays in the operator evidence set. The public
observation does not replace that validator. The Lean probe is byte-identical.

This evidence remains static binary64 coefficient and real-arithmetic bounds.
`runtime_execution_verified` is false. Separate GNN numerical filtering tests
do not turn this certificate into generated-runner, SDE, multidimensional
filtering or universal translation equivalence evidence.

### Publishing current working projections

After preserving the old projections and recording five fresh real interpreter
observations into a new output directory, explicitly adopt that directory:

```bash
uv run python specs/gnn-bridge-q7-continuous-ou-proof/generate_probe.py \
  --publish-scaffold-from output/q7-current-parser-observations
uv run python specs/gnn-bridge-q7-continuous-ou-proof/generate_probe.py \
  --output-root output/q7-current-generated
uv run python specs/gnn-bridge-q7-continuous-ou-proof/generate_probe.py \
  --publish-generated-from output/q7-current-generated
```

Publication rejects incomplete, extra, aliased, symlinked, tampered or stale
inputs before replacing the working projections. Scaffold adoption checks the
current owner hashes, canonical bytes and all five runtime records; it validates
stored observations and does not establish that new runtimes were executed.
Probe adoption requires exact regeneration against current source and parity.
Generation still requires a fresh output directory, and `--check` remains
read-only and refuses stale projections. Neither operation updates historical
receipts or supplies native evidence.

The publisher stages all four working files and retains the previous directory
as `.generated-before-<unique-id>` beside `generated`. Two directory renames
expose complete projections or a briefly absent directory, so concurrent readers
fail closed instead of consuming a mixed pair. An installation error restores
the old directory; a process interruption between renames requires restoring the
retained backup before retrying. Run publication under the repository lease.

The parity record's `probe_command` is a portable producer recipe, not a captured
exact invocation. New records include `--output-root NEW_DIRECTORY`; substitute
a fresh directory when executing the recipe. Publication accepts earlier
nonempty string recipes under the same schema, while rejecting missing, empty
or non-string recipes. Recipe text alone never establishes runtime execution.


### Hosted canonical-identity checkpoint (2026-10-28)

[Source-pair qualification run 40765894086](https://github.com/ActiveInferenceInstitute/fep_formal/actions/runs/40765894086)
captured the canonical working projections for FEP source
`36669da54690ddfdc3ee29f5135f79e44f9d0f03` and GNN source
`714cea22eeb68991c364cef11a23b57f1a618932`. The
[transport context](source_qualification_ci40765894086.json) retains the
separate workflow revision, attempt and exact exported-file hashes.
The [native receipt](native_receipt_ci40765894086_fep36669da_gnn714cea22.json)
was compiled and independently checked on that Linux producer. Current source
binding also matches the imported projections locally.

These are five real parser observations and twelve static coefficient/prediction
bounds, without generated-runner execution, full-mode or release acceptance.
Native receipts retain their actual compiler environment and command paths;
a local native claim requires the applicable local capture and check.
Earlier receipts remain unchanged historical evidence.


### Website shutdown source checkpoint (2026-10-28)

[Source-pair qualification run40786981014](https://github.com/ActiveInferenceInstitute/fep_formal/actions/runs/40786981014)
captured FEP source `daae1d2928fe295c0eea6629f0857d4cb5cdc6d1` with
GNN source `e7cad532b5a0dea156fa39c9e918cd80f0ef99bb`, after the loopback
website server retained its bound HTTP server across immediate shutdown.
The [transport context](source_qualification_ci40786981014.json) records the exact source and workflow
revisions, attempt and exported-file hashes. The only changed GNN Python
owner is `src/gnn/website/serve.py`; the source roster and FEP owner bytes
match the previous checkpoint. The rendered runner, canonical scaffold and
Lean probe retain their previous bytes.

The [new native receipt](native_receipt_ci40786981014_fepdaae1d2_gnne7cad532.json) compiled and independently checked all
twelve static Q7 statements on its recorded Linux Lean4.35.0 producer, with
zero compiler warnings and the same three standard axioms. Five real parser
observations renew the working serialization projection. Local read-only
source checks must independently match these imported projections; this does
not claim local native execution, generated-runner execution, full mode or
release acceptance. Earlier source and native receipts remain unchanged.

## Supported portability refresh (2026-11-16)

The active static capture now checks five real CPython runtimes, 3.11–3.15.
The 2026-11-16 refresh dropped EOL Python 3.10 from candidate serialization
and source-pair CI; the 3.15 observation records the normal/absent
`Import.is_lazy` and `ImportFrom.is_lazy` observed fields while the accepted
serialization schema and canonical bytes stay unchanged. Historical
five-runtime observations above retain their dates and evidence boundaries.
Current native qualification remains separate from these static observations.

## GNN integration source-pair checkpoint

This checkpoint binds FEP source
`40e985910fe413f6355a75b706ec48ffeb29ea9f` and GNN source
`c44896439ad8e2e2b50ef99f519182550098807e`. Both bridge emissions
and the canonical Q7 render were regenerated from that pair.
[GNN source checkpoint](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/tree/c44896439ad8e2e2b50ef99f519182550098807e)

The scaffold serialization matched across CPython 3.11–3.14. A fresh Lean
4.36.0 compile and an independent retained check validated all twelve Q7
statements with standard axioms. The receipt covers the static binary64
coefficient and real-arithmetic prediction bounds for this source pair.
[Native receipt](native_receipt_20261128_fep40e9859_gnnc4489643.json)

## GNN 5.2.0 candidate source-pair checkpoint

The refreshed bridge and Q7 projections bind FEP source
`440bcaa0eeb4f7948b774ef9c118f83adbb61719` and GNN source
`1e3235b06aab576369a522b1dd330692e0457390`.
[GNN candidate source checkpoint](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/tree/1e3235b06aab576369a522b1dd330692e0457390)

Canonical scaffold serialization matched across CPython 3.11–3.14. Lean
4.36.0 and the pinned Mathlib compiled all twelve static Q7 statements
with standard axioms. An independent retained check validated the new
receipt against the same source pair.
[Native receipt](native_receipt_20261128_fep440bcaa_gnn1e3235b.json)

## GNN main re-freeze checkpoint (2026-12-09)

The refreshed bridge and Q7 projections bind FEP source
`d30d0f46c080133283eaafd06f518a26845c7a70` and GNN main source
`e365e166cedb1ee57025331fd3c3e21f5d8bcf78`.
[GNN main source checkpoint](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/tree/e365e166cedb1ee57025331fd3c3e21f5d8bcf78)

Canonical scaffold serialization matched across CPython 3.11–3.14. Lean
4.36.0 and the pinned Mathlib compiled all twelve static Q7 statements with
standard axioms, no warnings or admissions. An independent retained check
validated the new receipt against the same source pair.
[Native receipt](native_receipt_20261209_fepd30d0f4_gnne365e16.json)

This receipt was produced locally on workstation `institute` (macOS arm64),
not by hosted Actions. Its scope remains the static binary64 coefficient and
real-arithmetic prediction bounds above; `runtime_execution_verified` is false.

## GNN main syntax-surface re-freeze checkpoint (2026-12-09)

GNN #575 moved the bound `docs/gnn/gnn_syntax.md` surface: symbolic
parameterizations now report `GNN-W005` instead of `GNN-E002`. The refreshed
bridge and Q7 projections bind FEP source
`e93196848646bb9106e6f31c067dc70f2121e93f` and GNN main source
`75d38fc78cda06c8e72966c15b4fc99b4e8df291`.
[GNN main source checkpoint](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/tree/75d38fc78cda06c8e72966c15b4fc99b4e8df291)

The W1 [syntax-surface pin](../gnn-bridge-w1-bridge-operations/syntax-pin.json)
is re-frozen to the new syntax digest. The canonical renderer output, the Lean
probe and the other five GNN owner hashes are unchanged. Canonical scaffold
serialization matched across CPython 3.11–3.14. Lean version 4.36.0 and the pinned
Mathlib compiled all twelve static Q7 statements with standard axioms, no
warnings or admissions, and an independent retained check validated the new
receipt against the same source pair.
[Native receipt](native_receipt_20261209_fepe931968_gnn75d38fc.json)

This receipt was produced locally on workstation `institute` (macOS arm64),
not by hosted Actions. Its scope remains the static binary64 coefficient and
real-arithmetic prediction bounds above; `runtime_execution_verified` is false.

## Calendar-version source candidate for GNN

The [earlier calendar-version receipt](native_receipt_20261212_fep0f1e034_gnnaaa1976.json)
covers the first source pair. Updating the test dependency lock changed
one FEP owner digest. The next receipt binds the refreshed emissions to
the reviewed lock, with unchanged GNN owner bytes and unchanged scalar
proof source.

The December 12 projections bound the FEP source at
`68cf757ea30924848abed716ac580e7d7b6fb655` to the GNN source and manuscript
at `aaa19769b84a40b455e90c4f8796a10da1b05242`. The GNN syntax document now
describes conflicting declaration attributes, explicitly declared transition
tensor orders, and strict probability checks. The W1 syntax pin records the
reviewed document and step registry. Both W2 model emissions pass their
freshness checks. [GNN source and manuscript](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/tree/aaa19769b84a40b455e90c4f8796a10da1b05242)

The canonical render produced the same scalar JAX artifact. CPython 3.11,
3.12, 3.13, and 3.14 independently serialized the same Q7 scaffold. The
source hashes are recorded in the [render provenance](render_provenance.json)
and the [generated manifest](generated/artifact_proof_manifest.json).

The [native receipt](native_receipt_20261212_fep68cf757_gnnaaa1976.json)
records a fresh Lean version 4.36.0 build of 26 modules on macOS arm64. All 12 Q7
theorems passed the axiom audit with only `propext`, `Classical.choice`
and `Quot.sound`. The result covers coefficient approximation and
real-arithmetic prediction. Execution of the emitted JAX code is outside
this claim.

## Source pair refresh (2026-12-13)

The earlier W2 record bound FEP
`fab3336122175877060adadb2b02b19548837b2a` to GNN
[`6afbe61780837238cda9fde008b33ae539b3a818`](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/commit/6afbe61780837238cda9fde008b33ae539b3a818).
Three FEP plotting owners changed. The six GNN contract owners and the
syntax pin stayed fixed. The finite and continuous documents changed only
in the source revisions and FEP owner digest.

The canonical continuous renderer reproduced the scalar JAX program.
CPython 3.11 through 3.14 each passed eleven controls and serialized the
same 63,595 scaffold bytes. The [manifest](generated/artifact_proof_manifest.json)
binds the refreshed input and render provenance to the unchanged Lean probe.
The discrete JAX action heuristic has no role in this scalar filter.

The [plotting checkpoint receipt](native_receipt_20261213_fepfab3336_gnn6afbe61.json)
records 26 imports and twelve statements checked by Lean version 4.36.0 on macOS
arm64. All reported axioms are standard. Replacing either the transition
coefficient or the process variance with one half caused the corresponding
bound to fail. The receipt passed read-only validation before and after
those tests. Its scope is the static coefficient and prediction bounds
above. It does not establish runner execution or renew Q5 or Q6.

## Verifier cleanup checkpoint

The [W2 record](../gnn-bridge-w2-source-custody/source-pin.json) binds FEP
`a2e373b6083421a38632f77f8ddca2b39d85984e` to GNN
`6afbe61780837238cda9fde008b33ae539b3a818`. The [Lean verifier](../../src/fep_formal/verification/lean_verifier.py)
now removes only the temporary source it created. Keep compilation serial
when sharing a Lake workspace. The [cleanup guide](../../docs/guides/cold-start-and-cleanup.md)
covers files left behind after forced termination.

Only the FEP source revision and owner digest changed in the two model
documents. The fresh render reproduced the same scalar JAX program.
CPython 3.11 through 3.14 reproduced the same scaffold, and the Lean
probe stayed byte-identical. The [new native receipt](native_receipt_20261213_fepa2e373b_gnn6afbe61.json)
records 26 imports and 12 theorems checked with Lean version 4.36.0 on macOS
arm64. Only standard axioms appear. The proof failed as expected when
either the transition coefficient or the process variance was set to one half.
This proof covers static coefficient approximations and real-arithmetic
prediction bounds. It makes no claim about JAX execution or concurrent
Lake builds.

Set `GNN_ROOT` to the GNN checkout named above. On the recording host,
with the same toolchain and compiled imports, check the retained
receipt, then use a fresh directory for an independent compilation.

```sh
slice=specs/gnn-bridge-q7-continuous-ou-proof
uv run --frozen --no-sync python "$slice/verify_native.py" --check \
  --gnn-root "$GNN_ROOT" --receipt "$slice/native_receipt_20261213_fepa2e373b_gnn6afbe61.json"
receipt="$(mktemp -d)/native_receipt.json"
uv run --frozen --no-sync python "$slice/verify_native.py" --compile \
  --gnn-root "$GNN_ROOT" --receipt "$receipt"
uv run --frozen --no-sync python "$slice/verify_native.py" --check \
  --gnn-root "$GNN_ROOT" --receipt "$receipt"
```

## Lockfile review

What survives a change to a locked dependency? The
[dependency update](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/pull/636)
changed only `uv.lock` among the six GNN files in the W2 record.
All 323 FEP files matched. With the previous record the source
check refused both channels before numerical agreement could be used
as evidence.

The reviewed source pair is FEP `717a2279cf1e7509b046599e5020ff7addd63553` and
[GNN `aaf21d32`](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/commit/aaf21d3273f60a667bf3f11fd14bc461f253823a).
Both emitted documents differ from the earlier versions only in
`source_commit`, `pipeline_commit` and `pipeline_owners_sha256`.
The scalar JAX source, canonical scaffold and Lean probe matched the
previous bytes. Four CPython versions reproduced the scaffold.

The [native receipt](native_receipt_20261214_fep717a227_gnnaaf21d3.json)
records the 26 compiled imports and 12 static results for the OU channel.
These bounds concern binary64 coefficient approximations and a prediction
in real arithmetic. Executing the generated program and verifying its
numerical output require separate evidence.

For each dependency review, check the proposed lockfile against the
[bound files](../gnn-bridge-w2-source-custody/source-pin.json) before
approving the pair. Run `bridge status` and both `bridge emit --check`
commands against the exact candidate. On drift, compare the owner
inventories and regenerated documents, then compile and check a fresh
receipt. Preserve earlier receipts with their own source identifiers.

## Dependency checkpoint

The W2 source record pairs FEP `37c07422247fe4ceb8391fc2297a9c163e4651d5`
with [GNN `325dc92c`](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/commit/325dc92c138d82680894857cb055502e5e16a9f5).
Two of the six GNN owners changed in the
[dependency proposal](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/pull/632).
The project metadata raises the minimum versions of Pydantic, python-dotenv,
msgpack, Starlette, scikit-learn, setuptools, distributed and Ray. The
lockfile records the selected versions.
All 323 FEP owners retain their previous hashes. The finite and continuous
documents changed only in their two revision fields and the digest of
the GNN owners. The syntax pin and contract mirror remain unchanged.

The public renderer reproduced the same scalar JAX program. CPython 3.11
through 3.14 each serialized the same 63,595 scaffold bytes. The resulting
Lean probe is byte-identical. The [new receipt](native_receipt_20261213_fep37c0742_gnn325dc92.json)
records 26 imports and 12 static coefficient and prediction statements
checked by Lean version 4.36.0 on macOS arm64. All reported axioms are standard.

The earlier [verifier receipt](native_receipt_20261213_fepa2e373b_gnn6afbe61.json)
retains its original source pair. The new check does not execute the
generated JAX program, qualify Julia environments, establish the package
matrix or approve a distribution.

On another checkout, use a fresh receipt path because the compiler
command records the location of the source tree. From the repository
root with `GNN_ROOT` set to the reviewed GNN checkout, run

```sh
slice=specs/gnn-bridge-q7-continuous-ou-proof
receipt="$(mktemp -d)/native_receipt.json"
uv run --frozen --no-sync python "$slice/verify_native.py" --compile \
  --gnn-root "$GNN_ROOT" --receipt "$receipt"
uv run --frozen --no-sync python "$slice/verify_native.py" --check \
  --gnn-root "$GNN_ROOT" --receipt "$receipt"
```


## Source review

The document verifier now rejects missing mandatory Markdown sections
and invalid state declarations before constructing its Lean input.
Only the bridge operation changed among the 323 FEP files in this
record. A receipt for a well-formed projection alone cannot establish
source fidelity or model-specific equivalence.

The source pair uses FEP `63ad4504e9fd8aea9271bf666d4d6a8225646ae9` with
GNN `aaf21d3273f60a667bf3f11fd14bc461f253823a`. The six GNN files
are unchanged. Both Markdown projections differ only in the FEP source
revision and its owner digest. Four CPython versions reproduced the same
canonical representation of the scalar JAX source. The generated Lean
probe also kept its previous bytes.

The [fresh native receipt](native_receipt_20261215_fep63ad450_gnnaaf21d3.json) records the
compilation and axiom checks. These establish static coefficient and
prediction bounds. They leave the execution of the numerical runner
and the interpretation of other models outside the proof.

## Finite-channel source review

The finite-channel diagnostic computes mutual information for a supplied
prior and channel. Its implementation, public import and compatibility
stub changed three of the 323 FEP owners relative to the
[document verifier checkpoint](#source-review). The bridge refused that
earlier source pin on the new files. The six GNN owners stayed fixed.

The updated pin pairs FEP `68eb9e7eda27dd6aac79261c27afeb7add370291` with
GNN `aaf21d3273f60a667bf3f11fd14bc461f253823a`. The finite and
continuous Markdown projections changed only in the source revision and
owner digest. CPython 3.11 to 3.14 yielded identical canonical scaffold
bytes. The scalar JAX source and the generated Lean probe are unchanged.

The [native receipt](native_receipt_20261215_fep68eb9e7_gnnaaf21d3.json) verifies
the twelve static coefficient and real-arithmetic statements for this
pair. It does not establish numerical execution of the generated runner,
correctness of the information diagnostic or formal equivalence between
the diagnostic and the [priced selector](../mathematical-foundations/selector-budget/information/optimizer/README.md).

## Lean 4.37 source review

The development workspace moved to Lean and Mathlib 4.37.0. The three
workspace inputs and three packaged Lean modules changed. The other
317 FEP owners and all six GNN owners stayed byte-identical. The new
source revision is `1ecf3bf1f0be88062ee6581fc70101a50b985d13`. The
[previous pair](#finite-channel-source-review) remains a separate
historical observation.

The [native replay](native_receipt_20261215_fep1ecf3bf_gnnaaf21d3.json) checked
26 imported modules and all twelve static statements with the new
compiler. The generated Lean probe and the scalar JAX fixture are
unchanged. The certificate covers the coefficient and prediction
bounds for this source pair. Numerical execution of the runner and
the information diagnostic have separate tests.

## Manuscript identity review

The preview and citation checks at FEP
`2ba462405ad5d7c973a5578a09c3952ac3561f36` changed three files in the
[owner inventory](../gnn-bridge-w2-source-custody/source-pin.json).
The cover projection, release constants and identity checks changed.
The other 320 FEP files and all six GNN files match the
[Lean 4.37 review](#lean-437-source-review). GNN remains at
`aaf21d3273f60a667bf3f11fd14bc461f253823a`.

The finite and continuous documents changed only in their source
signatures. Four CPython versions (3.11 through 3.14) reproduced the
canonical scaffold. The scalar JAX source and Lean probe remain
byte-identical. Lean 4.37 checked 26 imports and twelve static
statements. Running the numerical model and publishing a paper
require separate evidence.

| Checked artifact | SHA-256 |
| --- | --- |
| Scalar JAX fixture | `07f34e713d5dff0addf17af90c45eb2cab925ee18a0d6b5b34b98a744519c8d0` |
| Generated Lean probe | `54730472f92737bce66581d713c249f7f655905992285b5c8eb153dea4e7358a` |
| Local native receipt | `3a072bcccdbb0506b46335528c55c72aaa22af9ba998ba320a3f1fff8bfa11e8` |

The receipt records absolute toolchain and checkout paths, so its
original bytes stay local. Use the GNN checkout above and the
[prepared development environment](../../CONTRIBUTING.md) to create
and check a fresh receipt. Compare the fixture and probe hashes, then
check the theorem names, axiom lists and execution scope. The receipt
digest identifies one run and will differ across environments.

```bash
q7=specs/gnn-bridge-q7-continuous-ou-proof
mkdir -p output
uv run python "$q7/generate_probe.py" --check
uv run python "$q7/verify_native.py" --compile --gnn-root "$GNN_ROOT" \
  --receipt output/q7-manuscript-review.json
uv run python "$q7/verify_native.py" --check --gnn-root "$GNN_ROOT" \
  --receipt output/q7-manuscript-review.json
```


## Historical finite-channel source review on Lean 4.36

The finite-channel information diagnostic changed the methods module,
its public export and its compatibility stub. The bridge refused to
use the earlier source record for all three files. Rechecking the
projections separates the new numerical diagnostic from the claims
about the continuous filter.

The source pair uses FEP `7b2a65f92a27eefc6c2467cf92b83f0761bbd966` with
GNN `aaf21d3273f60a667bf3f11fd14bc461f253823a`. The six GNN files
are unchanged. Both Markdown projections differ only in the FEP source
revision and its owner digest. Four CPython versions reproduced the same
canonical representation of the scalar JAX source. The generated Lean
probe also kept its previous bytes.

The [fresh native receipt](native_receipt_20261215_fep7b2a65f_gnnaaf21d3.json) records the
compilation and axiom checks. These establish static coefficient and
prediction bounds. They leave the execution of the numerical runner
and the interpretation of other models outside the proof.

## Toolchain patch review

The W2 record at the toolchain checkpoint paired
FEP `7825eae937e65a2aa85b9f593455f12a0cac8ef7` with
GNN `7990ff8863ee28e75e5f025770f0a9ce897ab4b0`. Compared with
the FEP `be32b8e6` record, four of 323 FEP owner files changed.
The Lean toolchain, Lake configuration and manifest select Lean and
Mathlib 4.37.1. The Python lockfile also changed. All six GNN owner
digests stayed fixed.

Both emitted documents differ only in their FEP source signatures.
Rendering the scalar model again produced the same JAX source. CPython
3.11 through 3.14 reproduced the same canonical scaffold. The proof
manifest now refers to the new input and render provenance. The generated
Lean probe stayed byte-identical.

| Artifact | SHA-256 |
| --- | --- |
| [Scalar JAX source](fixtures/continuous_ou_jax.py) | `07f34e713d5dff0addf17af90c45eb2cab925ee18a0d6b5b34b98a744519c8d0` |
| [Lean probe](generated/probe.lean) | `54730472f92737bce66581d713c249f7f655905992285b5c8eb153dea4e7358a` |

For a fresh static proof, set `GNN_ROOT` to the reviewed GNN checkout.
Use the [development environment](../../CONTRIBUTING.md), the pinned
Mathlib cache and a new receipt path. The proof covers the twelve
coefficient and real-arithmetic statements. It does not run JAX.

```bash
q7=specs/gnn-bridge-q7-continuous-ou-proof
mkdir -p output
uv run fep-formal bridge status --gnn-root "$GNN_ROOT"
uv run python "$q7/generate_probe.py" --check
uv run python "$q7/verify_native.py" --compile --gnn-root "$GNN_ROOT" \
  --receipt output/q7-toolchain-review.json
uv run python "$q7/verify_native.py" --check --gnn-root "$GNN_ROOT" \
  --receipt output/q7-toolchain-review.json
```

## Package build requirements

The [W2 record at the package build checkpoint](https://github.com/ActiveInferenceInstitute/fep_formal/blob/f5de96905f03070cb1bae62c1b972033aacf54af/specs/gnn-bridge-w2-source-custody/source-pin.json)
paired FEP `424d80972dbe263b2a2086955e44b16a3dae220b` with GNN
`7990ff8863ee28e75e5f025770f0a9ce897ab4b0`. Compared with the
[toolchain patch review](#toolchain-patch-review), three of 323 FEP
owner files changed. Both `pyproject.toml` and
`compat/fep-lean/pyproject.toml` require `setuptools>=84.1.0` for builds.
The release bundle checks that requirement using
`src/fep_formal/output/release_bundle/_constants.py`. All six GNN
owner digests stayed fixed.

Only the FEP signatures changed in the two emitted models. The scalar
render and the Lean probe retained the hashes in the toolchain review.
The scaffold checks covered CPython 3.11 through 3.14. The proof manifest
binds the refreshed continuous input and render provenance. To check
the static statements for this pair, use the replay commands above
with a new receipt path. Earlier native receipts remain tied to their
original sources.

## GNN dependency review

The [W2 source record](../gnn-bridge-w2-source-custody/source-pin.json)
pairs FEP `f5de96905f03070cb1bae62c1b972033aacf54af` with
[GNN](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/commit/66cb7e44fc17eaa669d34fc58c02bf6915daa48d)
`66cb7e44fc17eaa669d34fc58c02bf6915daa48d`. All 323 FEP owner hashes
match the package build checkpoint. Of the six GNN owners, only `uv.lock`
changed. Its new SHA-256 is
`0c399eabdf423933b1cda0f6ebeeacedfe15bc60c56311afcd2a58a60328f568`.
Both model signatures changed in `source_commit`, `pipeline_commit` and
`pipeline_owners_sha256`. The model bodies and FEP owner digest stayed fixed.

The [frozen GNN source](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/compare/28fca21c9cc9c69d58cfc01a78fa4aad1c29aadf...66cb7e44fc17eaa669d34fc58c02bf6915daa48d)
changed only the lock relative to its base `28fca21c`. Since the earlier
W2 checkpoint, GNN also changed how its renderer handles factored
transitions. That code lies outside the six owners.

Strict extraction and the public JAX renderer reproduced the same
[scalar program](fixtures/continuous_ou_jax.py). CPython 3.11 through
3.14 reproduced the same scaffold. The
[proof manifest](generated/artifact_proof_manifest.json) records new
input hashes only for the continuous fixture and render provenance.
The decoded coefficients, Lean probe and twelve statements stayed fixed.

Use the [replay commands](#toolchain-patch-review) with this GNN checkout
and a new receipt path to compile and check the static bounds for this pair.
Earlier receipts apply to their recorded sources. Executing the generated
runner requires separate evidence.

## Release candidate source renewal (2026-12-23)

The [W2 source record](../gnn-bridge-w2-source-custody/source-pin.json)
pairs FEP `ed2dff000bc1b26a4a64d63f4ce6c4e6ed68c2d7` with GNN
`84d551bb293f9749dcf01dc8b31162bdd1abbb54`. Relative to the previous W2
seal at FEP `f5de96905f03070cb1bae62c1b972033aacf54af`, five of 323 FEP
owner files changed: `src/fep_formal/output/fsutil.py`,
`src/fep_formal/verification/_subprocess.py`, and
`src/fep_formal/output/release_bundle/_core.py` from the output-guard and
portable Windows atomic-write repairs, plus the finite and continuous
projection emitters. The emitters now cite the current Lean declaration
lines, use the declared `FEPComposed.SmoothReferenceKernel` namespace, and
name `docs/gnn/gnn_syntax.md`. All six GNN owner hashes stayed fixed at the
`84d551bb` pin.

Both emitted model documents were regenerated from the same pair. Their
numeric content is unchanged, while each Signature records the new source
commit, GNN commit, and owner digests. The canonical scalar JAX render
reproduced byte-for-byte, the four-interpreter scaffold stayed fixed, and the
Lean probe retained its historical bytes. The proof manifest binds the
regenerated continuous input and render provenance. Earlier native receipts
remain bound to their source pairs. To compile and check the static bounds for
this pair, use the [replay commands](#toolchain-patch-review) with a GNN
checkout at `84d551bb` and a new receipt path. No generated runner was executed.

## Manuscript edition renewal (2026-12-24)

The [W2 source record](../gnn-bridge-w2-source-custody/source-pin.json) pairs
FEP `01072bc54e487fc73393e746852c670b406a9558` with GNN
`84d551bb293f9749dcf01dc8b31162bdd1abbb54`. Two of 323 FEP owner files changed
from the previous record: `src/fep_formal/output/publication_metadata.py` and
`src/fep_formal/output/release_bundle/_identity.py`, which check the final
2.2.0 manuscript edition and its reserved DOI. All six GNN owner hashes stayed
fixed.

Both emitted model documents differ only in their FEP source signatures. The
scalar JAX render and the Lean probe are byte-identical. The proof manifest
binds the new input and render provenance. Earlier native receipts remain
bound to their source pairs. No generated runner was executed.

## Manuscript citation renewal (2026-12-24)

The [W2 source record](../gnn-bridge-w2-source-custody/source-pin.json) now
pairs FEP `f90f3bd3f0cbed4fc3243954a5241242df9ecdfd` with GNN
`84d551bb293f9749dcf01dc8b31162bdd1abbb54`. One of 323 FEP owner files changed:
`src/fep_formal/output/release_bundle/_constants.py`, which names the published
2.2.0 manuscript as the preferred citation. All six GNN owner hashes stayed
fixed. The scalar JAX render and the Lean probe are byte-identical, and earlier
native receipts remain bound to their source pairs. No generated runner was
executed.

## Working source pair

The [working fixture](fixtures/FepLeanContinuousOU.md) records FEP_Formal
`ccb3b84fa895a177d6efabd889111f4962ed4351` and GNN
`551b942263b2a745f3b5f7d5b46a696cf8393dbf`. The
[render record](render_provenance.json) binds the input and the 364 FEP
and six GNN owner files. The [proof manifest](generated/artifact_proof_manifest.json)
records the refreshed inputs. The scalar JAX program, canonical scaffold
and Lean probe are byte-identical to the previous working projections.
CPython 3.11 through 3.15 produced the same scaffold bytes.

When renewing the fixture, record the source pair here and verify the
fresh native receipt separately. Earlier hosted runs cover their recorded
inputs only. The render and parser checks do not execute the JAX program.

## Rewritten history renewal (2026-12-25)

Both repositories rewrote their Git history on 24 December 2026, so the two
commits in the previous record are no longer on either `main` branch.

| Repository | Commit before the rewrite | Same files after the rewrite |
| --- | --- | --- |
| FEP_Formal | `f90f3bd3f0cbed4fc3243954a5241242df9ecdfd` | `0f72f18ab9a8311c1d9286d840717b8a1d5a156e` |
| GNN | `84d551bb293f9749dcf01dc8b31162bdd1abbb54` | `fa2562186e62a7ec8061a18c09edf4bf2ea776d7` |

On 25 December the [W2 source record](../gnn-bridge-w2-source-custody/source-pin.json)
paired FEP `0e32b259fee25c537d9a9d9d49ad995cee2163a8` with GNN
`16188499178b1c6249eb16315900a8961108b850`, GNN's `main` on 25 December.
Compared with the previous record:

- **FEP:** none of the 321 owner hashes changed in this renewal. The
  [later W2 snapshot](../../docs/design/gnn-bridge/README.md#source-pin-and-conformance-job)
  includes additional owners and a different FEP reference. The hosted
  qualification below applies only to the December 25 pair.
- **GNN:** one of six owner hashes changed, `docs/gnn/gnn_syntax.md`. GNN added
  a section on matrices kept in a separate NumPy file, written `@file(...)`.
  Neither bridge model uses that form, and no existing line of the page
  changed. The [W1 syntax pin](../gnn-bridge-w1-bridge-operations/syntax-pin.json)
  records the new hash.

Both model documents differ only in their source signatures. The scalar JAX
render, the scaffold and the Lean probe are byte-identical. The proof manifest
binds the new input and render provenance.

[Source-pair qualification run 51875888436](https://github.com/ActiveInferenceInstitute/fep_formal/actions/runs/51875888436)
checked out this pair on a GitHub-hosted Linux runner. It installed Lean 4.37.1
with the pinned Mathlib, compiled the twelve static statements and checked the
new native receipt with a second command. The verifier rejects errors,
warnings, `sorry` and any axiom outside its allowed list. The runner recorded
its own four-interpreter observation in its workspace; the committed
observation is unchanged.
[Run 51874802281](https://github.com/ActiveInferenceInstitute/fep_formal/actions/runs/51874802281)
passed the same steps for FEP `c35fe0c55ef1f214e4510577279b0e2fd28c0b29` and
the renamed GNN commit in the table.

The receipt is `native-q7.json` in the run's artifact, which GitHub keeps until
26 March 2027. The artifact's SHA-256 is
`a64d0cc423730d75cda7bb9b1c14078ae7d664fa91f44f4071202171e660c693`.
Earlier receipts and sections keep the commit names they recorded. No
generated runner was executed.
