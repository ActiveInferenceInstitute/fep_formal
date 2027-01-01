# Source ownership and catalog changes

Find the maintained source for a formalism and update its roster and projections.

[Development guide](development.md)

## Canonical authoring graph

- `config/catalogue_metadata.yaml`: stable topic metadata and Mathlib hints.
- `config/theorem_maturity.yaml`: semantic review and primary theorem.
- `config/formalism_novelty.yaml`: expansion-row nearest topics, carrier delta,
  invariant, and required composition bridge.
- `config/formalism_relations.yaml`: explicit derivational formal,
  non-implicational formal-pairing, conceptual, and blocker relations plus
  retained capability status/evidence.
- `src/fep_formal/catalogue/bodies/*.py`: family-owned canonical Lean bodies;
  `registry.py` validates their sole ordered union and `latex.py` derives
  theorem signatures.
- `src/fep_formal/formal/`: reusable finite and measure-theoretic foundations plus
  exact cross-topic proofs; `manifest.py` owns foundation, leaf-composition,
  and aggregate roles.
- `config/topics.yaml`, packaged `src/fep_formal/data/topics.yaml`, aggregate
  Lean, maturity audit, and coverage files: generated projections.

Every body keeps its `namespace FEPNNN ... end FEPNNN` wrapper and may declare
the narrow Mathlib imports it needs. Generated aggregate wrappers add a second
topic namespace to prevent helper collisions.

## Package boundaries

| Area | Path | Contract |
| --- | --- | --- |
| Catalog | `src/fep_formal/catalogue/` | typed authoring, loading, audits, coverage |
| Formal kernel | `src/fep_formal/formal/` | reusable finite carriers, cross-topic proofs, and exact Lake projection |
| Bridge | `src/fep_formal/bridge/` | typed cross-repository interchange, AST analysis and custody validation |
| Custody | `src/fep_formal/custody/` | census, staged refresh and bounded orchestration |
| Methods | `src/fep_formal/methods/` | portable mathematical contracts, positioning and transfer diagnostics |
| Verification | `src/fep_formal/verification/` | read-only capability probes, Lean subprocesses, declaration/axiom audit |
| Hermes | `src/fep_formal/llm/` | provider request, retry, and response validation |
| Sessions | `src/fep_formal/gauss/` | SQLite ownership and per-topic runner |
| Pipeline | `src/fep_formal/pipeline/` | strict `catalogue`/`full` orchestration |
| Output | `src/fep_formal/output/` | receipts, reports, figures, rendering, atlas, and numerical witness dashboard |

Use type hints on public APIs, immutable dataclasses for source records,
structured results at subprocess/network boundaries, and temporary paths in
tests. Preserve catalog, native, and full-run evidence as separate types and
claims.

For theorem ownership, support conventions, the validation ladder, and the
limits of numerical witnesses, see
[formal-kernel methods](../research/formal-kernel-methods.md).

## Roster expansion

The [growth guide](modular-growth.md) explains identifier width, numeric
order and how to inspect downstream imports before an expansion.
The current schema deliberately seals a reviewed, family-partitioned roster.
Adding another topic is a policy/schema change, not a YAML append. It requires
updating the roster seal and family metadata, semantic record, canonical body,
novelty record and composition bridge, generated projections, registry and
coverage tests, and manuscript review together. A new ID is not accepted until
that scientific review and its native acceptance plan are explicit.

## Source-owner roster expansion

The report and native receipts bind a versioned owner roster
(`SOURCE_OWNER_ROSTER` in `src/fep_formal/output/provenance.py`), not a
recursive checkout snapshot. Adding a file under `src/fep_formal/**/*.py` or
`scripts/*.py` fails receipt validation fail-closed until the file is
reviewed into the roster and `OWNER_MANIFEST_VERSION` is bumped. The bump
orphans every retained receipt that pins the previous version, so roster
growth is a coordinated evidence refresh (the completed refresh is recorded
in [CHANGELOG.md](../../CHANGELOG.md); a further roster change re-opens the
requirement), not a per-PR append. Per-PR alternatives: fold the new code
into an existing
rostered owner (the status verb lives in `cli.py`), or keep tooling
slice-local under `specs/`, which is not rostered.

See [authorship-guide.md](authorship-guide.md), [testing.md](testing.md), and
[troubleshooting.md](../guides/troubleshooting.md).
