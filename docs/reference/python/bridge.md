# GNN and Lean bridge API

Inspect GNN source custody, bridge artifacts, and their formal Lean contracts.

[Python API index](README.md)

## GNN bridge

The portable [ontology crosswalk](../../../specs/ontology-gnn/README.md) supports exact lookups.

```python
from fep_formal.bridge import ontology_bindings, ontology_trace
from fep_formal.methods import build_mathematical_positioning

query = ontology_bindings(label="LikelihoodMatrix")
snapshot = build_mathematical_positioning()
policy = ontology_trace(snapshot, term_id="term-policy")
cost = ontology_trace(snapshot, symbol="FEP.StateResolution.policy_regret_le")
for row in query["bindings"]:
    print(row["term_id"], row["module"], row["symbol"], row["scope"])
```

Use at most one of `symbol`, `term_id` and `label`. With no selector the
result includes all rows. `project_root` compares the canonical bindings,
while `ontology_root` and `gnn_root` compare the recorded vocabulary
files. Each accepts a `pathlib.Path`. The returned `compared_owners`
lists only the comparisons performed. The installed snapshot is checked
against its digest on every call. Unresolved labels never become inferred
IDs. The correspondence check is independent of execution custody.

`fep_formal.bridge` exposes the cross-repo operations surface (contract v0.7):

- CLI: `fep-formal bridge {status,pin,emit,certify,verify-certificate,verify-document} --gnn-root PATH`.
- Python: `status`, `pin_sources`, `check_sources`, `emit`,
  `certificate_receipt`, `emit_certificate`, `validate_certificate`,
  `verify_document`.
- Custody constants: `PIN`, `EMITTERS`, `DOCUMENTS`, `CONTRACT`, `MIRROR`,
  `SYNTAX_PIN`, `SYNTAX_FILES`; primitives `fingerprint`, `binding_digest`,
  `validate_binding`.

The source-custody pin (`specs/gnn-bridge-w2-source-custody/source-pin.json`)
seals owner bytes on both sides. The GNN owner roster binds the declared
notation contract — `pyproject.toml`, `uv.lock`, `src/gnn/main.py`, the mirror,
and the pinned syntax files (`docs/gnn/gnn_syntax.md`,
`src/gnn/pipeline/step_registry.py`) — not the `src/gnn/**/*.py` implementation
tree; the pin JSON shape is
`{"schema_version": 1, "fep_lean": {"commit", "owners"}, "gnn": {"commit", "tag", "owners"}}`,
where `tag` names the release tag that points at the `gnn` commit and is
absent when no release tag names the sealed commit (as for the current
untagged checkpoint that [`.github/GNN.md`](../../../.github/GNN.md) names)
or the record predates a named release. The shared
GNN–FEP reader reads that same record with
`python -m gnn.importers check --repo . --pin specs/gnn-bridge-w2-source-custody/source-pin.json --pin-party gnn`
from the pinned revision; `bash scripts/gate.sh gnn` runs it.

`verify-document --document PATH` uses the explicitly selected `--gnn-root`
extractor and schema routes. Required modules must originate inside that source
tree; conflicting cached `gnn` origins or package search paths refuse rather
than silently reusing or evicting host modules. Missing routes and dependencies
use the existing structured operational CLI failure.

The document digest, strict extractor and schema checks share one capture of
the input bytes. The path-only extractor receives a private read-only snapshot
with the original basename. Intervening changes to the live document's identity
or contents prevent receipt publication.

1. **Markdown source.** The selected reader's `validate_required_sections`
   checks the parse-level headers. At the pinned revision these are
   `GNNSection`, `GNNVersionAndFlags`, `ModelName`, `StateSpaceBlock` and
   `Connections`. The bridge also rejects diagnostics from `parse_state_space`,
   including duplicate and malformed declarations. Either failure stops
   before the Lean probe and leaves any previous receipt untouched, even
   without `--fail-on-warnings`. A retained receipt still belongs to the
   input digest of the earlier run. Use `gnn validate --strict --json PATH`
   separately for the reader's additional checks.
2. **Extracted projection.** The bridge builds a canonical section sequence
   and asks Lean to decide `FEP.GnnDocument.documentWellFormed` on that
   constructed value. The `.lean` carrier route retains its existing
   extraction behavior and skips the Markdown source checks. The probe
   does not compile the supplied carrier as Lean code or authenticate
   its embedded `MODEL_DATA`.
3. **Model conformance.** A successful projection does not establish
   `DiscreteConforms` or `ContinuousConforms`. These require separate
   [document-specific proofs](../../design/gnn-bridge/bridge-contract.md#13-gnn-package-layout-and-verify-document-v05).

The receipt schema remains
`{"schema_version": 2, "document", "model_family", "extracted_family", "toolchain", "status", "warnings"}`.
Warning, skipped, failed and successful probe outcomes retain their existing
meanings. A skipped probe supplies no native success evidence.

`emit_certificate(path, receipt, *, inputs)` requires every consumed
document/results/pin/source input path. Before publishing either JSON or adjacent
Markdown, it rejects input aliases, output aliases, `.md`/`.MD` JSON destinations,
symlink destinations and nonregular destinations. Alias checks include resolved
paths and existing device/inode identities. The CLI supplies its source/pin/document
inventory; the historical P3 script remains numerical-only and protects its own
consumed inputs. Existing per-file atomic replacement is retained, not a
transaction or rollback guarantee across the pair. These checks do not
authenticate generated execution or expand the GNN custody roster.

The additive `fep_formal.bridge.operations.semantic_witness_audit` operation
accepts a retained `gnn-semantic-witness-v2` JSON artifact and emits the
`fep-semantic-witness-audit-v1` record. The CLI entry point is
`fep-formal bridge audit-semantic --gnn-root PATH --results WITNESS.json`;
`--receipt NEW.json` is an explicit optional write. Independent numerical
replay, current owner hashes, formal references and pair currency remain
separate from execution authentication and native proof. The
[bridge module guide](../../../src/fep_formal/bridge/README.md#independent-semantic-audit)
owns the admitted source subset, limits and refusal boundaries.

## Formal Lean modules

The `fep_formal.formal` namespace carries the bridge's typed surface:

- `FEP.GnnDocument` — `GnnSectionKind` (frozen 13-kind inventory in canonical
  rank order), `GnnDocument`, `documentWellFormed`, and `WellFormed`
  (decidable mechanical well-formedness).
- `FEP.GnnDenotation` — `DiscreteConforms` / `ContinuousConforms` for the two
  model families.
- `FEP.GnnRenderStatements` — renderer statement contracts.

Compile with the committed workspace: `lean/` (Lake + Mathlib4); see
`lean/README.md`.
