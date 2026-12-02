# Public Python API

FEP_Formal's canonical Python namespace is `fep_formal`. The package version
is declared in [`pyproject.toml`](../../../pyproject.toml). The deprecated
`fep_lean` namespace resolves to the same canonical objects during the
[2.x compatibility period](../../development/identity-migration.md).
Import catalog, pipeline, and output modules through `fep_formal`.
The root package re-exports the stable
operator-facing types and functions listed in `fep_formal.__all__`; direct
submodule imports make ownership clearest in application code.

This reference covers the supported contracts. Runtime annotations
and docstrings in `src/fep_formal/` are the executable signature source, and the
distribution tests pin the installed import and console-script boundary.

| Document | Use |
| --- | --- |
| [Python catalog and authoring](catalog.md) | Load catalog entries, authoring metadata, and coverage records. |
| [Mathematical methods API](methods.md) | Load portable contracts and use finite numerical methods. |
| [Pipeline and operator API](execution.md) | Run a pipeline or CLI entry point and handle provider results and operational errors. |
| [Lean verification API](verification.md) | Select a source checkout, build its workspace, and verify catalog topics. |
| [Evidence and readiness API](evidence.md) | Read receipts and compose a read-only readiness report. |
| [Manuscript, reports, and visualizations](outputs.md) | Build reports, manuscript inputs, the formalism atlas, and the numerical dashboard. |
| [GNN and Lean bridge API](bridge.md) | Inspect GNN source custody, bridge artifacts, and their formal Lean contracts. |

## Stability boundary

- Stable: the `fep_formal` root namespace, documented exports, CLI command names,
  stable topic IDs, and receipt validators.
- Versioned data: generated catalog rows, semantic dispositions, formalism
  relations, and receipt schemas.
- Internal: underscore-prefixed helpers, raw SQLite tables, temporary Lean file
  layout, and exact report-rendering helpers not re-exported at a package
  boundary.

For architecture and source ownership, continue with
[Architecture](../../development/architecture.md) and [Development](../../development/development.md).

[Reference](../README.md)
