# Evidence and readiness API

Read receipts and compose a read-only readiness report.

[Python API index](README.md)

## Evidence receipts

```python
from fep_formal.output import (
    validate_native_lean_receipt,
    validate_report_receipt,
)

native = validate_native_lean_receipt(
    Path("output/native-verification.json"),
    project_root=Path.cwd(),
)
full = validate_report_receipt(
    report_dir,
    require_complete=True,
    project_root=Path.cwd(),
)
```

`validate_native_lean_receipt` independently recomputes row totals and live
catalogue/body-source digests. `native_claim_ready` requires an explicitly
supplied live project root, the exact sealed roster, current sources, uniform actual
Lean output matching the pin, the resolved Mathlib revision, finite timing
records, complete clean compilation, zero errors, zero warnings, and zero
`sorry`.

`validate_report_receipt` verifies a report bundle's paths, artifact hashes,
source digests, selected-topic counts, exact per-topic artifact roster, complete
topic evidence rows, compiler/Mathlib identity, warning lists/counts, and
completion fields. Full claim readiness requires successful provider and
direct-compile evidence, nonempty session/model provenance, exact compiled
source digests, zero warnings, and live-source binding.
Catalog reports may be structurally valid but are never claim-ready full-run
evidence. `latest_claim_ready_full_report` searches only independently accepted
full-mode bundles.

## Readiness snapshots

The root and `fep_formal.output` export the same frozen `SectionReport`,
`PublicationReadinessReport` and `StatusReport` types, owned by
`fep_formal.output.evidence`. The public builder composes existing validators:

```python
from pathlib import Path
from fep_formal import build_status_report, report_to_json

root = Path("/path/to/fep_formal")
snapshot = build_status_report(root, gnn_root=None)
print(report_to_json(snapshot))
```

Snapshot inspection starts no process and writes no consumed input. Findings,
source bindings and named evidence planes retain their individual states.
Omitting the sibling checkout leaves that comparison unverified. The immutable
nested publication report distinguishes static currency from runtime execution
and two-archive parity; static all-green results remain unverified. The CLI
serializes this same snapshot.
New input-stability records name the public
`fep_formal.output.release_bundle.publication_input_snapshot` owner; historical
receipts keep their original provenance.

The release owner also exposes `inspect_stored_publication_evidence(root, plane)`
for exactly `publication_inputs`, `python_acceptance_receipt` and
`browser_acceptance_receipt`; unknown planes reject before inspection. These
are stored-evidence checks. The separate
`validate_render_acceptance_barrier(root)` performs the existing strict source
and reproduction checks, including bounded child processes and temporary
render work; it preserves publication files.
