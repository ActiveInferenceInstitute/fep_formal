# Lean verification API

Select a source checkout, build its workspace, and verify catalog topics.

[Python API index](README.md)

## Native Lean verification

```python
from fep_formal.verification import LeanVerifier, VerifyResult

verifier = LeanVerifier(project_root=project_root)
result = verifier.verify_sketch(topic.id, topic.lean_sketch)
batch = verifier.verify_batch([(topic.id, topic.lean_sketch)])
```

`VerifyResult` keeps compiler success, warning lines, `sorry` detection,
diagnostics, duration, Lean version, skip reason, and failure classification
separate. Batch verification is serial because topic checks share one Lake
workspace.

Environment validation is read-only:

```python
from fep_formal import run_validation_checks

catalogue_checks = run_validation_checks(project_root, mode="catalogue")
full_checks = run_validation_checks(
    project_root, mode="full", output_root=chosen_output
)
```

Dependency acquisition belongs to the explicit `fep-formal setup` command, not
to validation or package import.

The declaration/axiom audit is a separate native evidence surface:

```python
from fep_formal.verification import (
    run_formalism_audit,
    write_formalism_audit_receipt,
)

audit = run_formalism_audit(project_root)
write_formalism_audit_receipt(Path("output/formalism-audit.json"), audit)
```

It resolves every reviewed primary and semantic-evidence declaration through
the generated topic aggregate and every foundation, leaf-composition, and
aggregate module in the formal resource manifest, requires one parsed
`#print axioms` result for every
declaration, normalizes Lean's hard-wrapped messages in the receipt, and fails
on missing declaration evidence, projection drift, warnings, compiler errors,
timeouts, or `sorryAx`.

## Explicit caller roots and native operations

```python
from fep_formal import project_root_context
from fep_formal.verification import setup_workspace, verify_catalogue

with project_root_context(root):
    snapshot = build_status_report(root)

# Explicit acquisition/build, with the existing total deadline and pin checks:
setup_exit = setup_workspace(root)
# Explicit native execution, independent of CLI parsing or provider calls:
outcome = verify_catalogue(
    root,
    ["fep-001"],
    None,
    receipt_path=root / "output/native-verification.json",
    fail_on_warnings=True,
)
print(outcome.to_json())
verify_exit = outcome.exit_code
```

Project-root precedence is explicit CLI `--project-root`, then caller context,
then `FEP_FORMAL_PROJECT_ROOT`, then the package checkout fallback. The context
resets on exit or error and does not mutate the process environment. It applies
to the current execution context; pass roots explicitly to new threads and
OS processes. The capture owner explicitly projects the caller root into a
copied child environment. Compiler children retain their separate allowlist.
`CatalogueVerification` carries a result mapping, canonical JSON indentation
and the original native exit status; its mapping is an ordinary result value.
Receipt validation and warning/admission counts are shared with the CLI. The
CLI returns 1 for operational failures and preserves the original native code
inside `details.exit_code`. Read-only preflight remains separate from setup
acquisition and native compilation.
