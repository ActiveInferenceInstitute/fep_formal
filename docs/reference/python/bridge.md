# GNN and Lean bridge API

Inspect GNN source custody, bridge artifacts, and their formal Lean contracts.

[Python API index](README.md)

## GNN bridge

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

The document digest, strict extractor input and state-space parse share one
captured byte observation. The path-only extractor receives a private read-only
snapshot with the original basename. Intervening live-document identity or
content changes refuse before receipt publication. The compile-once Lean probe
still decides only `FEP.GnnDocument.documentWellFormed`; receipt schema remains
`{"schema_version": 2, "document", "model_family", "extracted_family", "toolchain", "status", "warnings"}`.
Warning, skipped, failed and successful outcomes retain their existing meanings;
a skipped probe is not native success.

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
