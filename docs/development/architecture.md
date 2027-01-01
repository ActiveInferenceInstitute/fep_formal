# Architecture

```mermaid
flowchart TD
  M[roster + semantic review + family body registry] --> C[generated checkout and wheel catalogue]
  J[novelty ledger + required bridges] --> X
  E[authored relations + capability history] --> P[coverage projections]
  E --> T[offline SVG + HTML atlas]
  C --> L[catalogue loader]
  L --> V[read-only validation]
  V --> G[full: Hermes + Lean + SQLite]
  L --> A[catalogue: figures + manuscript]
  L --> N[native Lean receipt]
  G --> A
  A --> R[catalogue or full report]
  C --> P
  C --> T
  C --> X[manifested formal kernel]
  E --> X
  X --> D[separate module-dependency projection]
  X --> O[reviewed theorem and term bindings]
  B[ontology and GNN vocabularies] --> O
  O --> U[offline bridge lookup]
  X --> Q[declaration + axiom audit]
  X --> W[deterministic numerical witness dashboard]
```

See [Growing the formal library](modular-growth.md) for a worked change plan, the boundaries between the graphs and a scale review.

FEP_Formal's installable `fep_formal` namespace separates these responsibilities:

- `catalogue` validates YAML and source parity;
- `formal` packages the manifested foundations and leaf cross-topic
  compositions, plus an import-only aggregate, and projects them into Lake;
- `bridge` validates cross-repository interchange and source custody;
- `custody` coordinates census and staged refresh without silently rewriting owners;
- `methods` exposes portable mathematical contracts and positioning diagnostics;
- `verification` probes the pinned Lean workspace without building it;
- `llm` performs configured Hermes HTTP calls;
- `gauss` persists sessions and runs per-topic verification;
- `output` writes typed native evidence, source-preserving manuscript renders,
  deterministic artifacts, and full-run manifests;
- `pipeline` enforces the `full`/`catalogue` execution contract.

`src/fep_formal/cli.py` is the only public command surface. Canonical Lean bodies
live in family modules under `src/fep_formal/catalogue/bodies/`; the validated
registry merges them and `latex.py` projects theorem signatures.
The checkout/package YAML pair, aggregate Lean file, formal-module workspace
copies, semantic audit, coverage map, formalism atlas, and formal-kernel
dashboard are generated projections with non-mutating freshness checks.
`config/formalism_relations.yaml` is maintained review data: it distinguishes
declaration-witnessed formal composition, conceptual adjacency, and missing
capabilities from mechanically derived import incidence. Capability nodes are
retained when satisfied so resolution evidence is not erased.
The atlas gives formal modules their own cards and renders internal import
dependencies in purple, outside the authored scientific-edge collection. The
dashboard renders deterministic finite witnesses for selected laws; it is an
explanatory projection, not proof evidence.

Catalog generation, native Lean verification, and a credentialed full
Hermes/Lean pipeline run are separate evidence planes. No completion flag is
reused across those boundaries without independent receipt validation.

The shared mathematical contracts and the distinction between structural,
numerical, deductive, and execution evidence are documented in
[Formal-kernel methods](../research/formal-kernel-methods.md).
