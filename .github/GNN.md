# GNN conformance

`gnn conformance (pinned)` is the display name of the `gnn-conformance` job in
`.github/workflows/ci.yml`. The job reads the
[W2 source custody record](../specs/gnn-bridge-w2-source-custody/source-pin.json).
Its `gnn` entry names `551b942263b2a745f3b5f7d5b46a696cf8393dbf`,
the [GNN source checked here](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/commit/551b942263b2a745f3b5f7d5b46a696cf8393dbf),
and records SHA-256 digests for six GNN owner files (`pyproject.toml`, `uv.lock`,
`src/gnn/main.py`, `src/gnn/pipeline/step_registry.py`, `docs/gnn/gnn_syntax.md`
and `docs/other/fep_lean/bridge-contract.md`). The `fep_lean` entry seals this
repository's owner bytes separately. Update this pointer when `gnn.commit` in
the custody record changes.

Before merging a reader update, check that the pinned commit can be fetched
from the public repository. Check the [current reader](../specs/ontology-bridge/README.md#compare-the-ontology-export-with-the-copy-bundled-in-gnn)
and the [historical crosswalk](../specs/ontology-gnn/README.md#which-identifiers-travel-between-repositories)
separately. The active reader has its own owner and ontology digests.

```bash
bash scripts/gate.sh gnn
uv run python specs/ontology-gnn/check.py
uv run python specs/ontology-gnn/exchange.py --execution-root ../Generalized_Notation_Notation
uv run pytest tests/test_ontology_reader.py tests/test_ontology_gnn.py specs/ontology-gnn -q --no-cov
```

Read `fep_lean.commit` and `fep_lean.owners` in that file together. The
[2.6.0 snapshot](../docs/design/gnn-bridge/README.md#source-pin-and-conformance-job)
used GNN `16188499178b1c6249eb16315900a8961108b850`. The current reader
uses the [updated ontology export](../specs/ontology-gnn/exchange.md#verify-the-sources-and-lean-evidence).

The [rewritten history renewal](../specs/gnn-bridge-q7-continuous-ou-proof/README.md#rewritten-history-renewal-2026-12-25)
records the earlier FEP `0e32b259fee25c537d9a9d9d49ad995cee2163a8` pair.
Hosted Q7 run 51875888436 checked the twelve static statements for that
pair only. The following checkpoints predate the history rewrite.

The earlier [manuscript citation renewal](../specs/gnn-bridge-q7-continuous-ou-proof/README.md#manuscript-citation-renewal-2026-12-24)
paired GNN `84d551bb293f9749dcf01dc8b31162bdd1abbb54`
with FEP `f90f3bd3f0cbed4fc3243954a5241242df9ecdfd`.
One of 323 FEP owners changed, the citation constants.

The earlier [release candidate source renewal](../specs/gnn-bridge-q7-continuous-ou-proof/README.md#release-candidate-source-renewal-2026-12-23)
paired the same GNN source with FEP `ed2dff000bc1b26a4a64d63f4ce6c4e6ed68c2d7`.
Five of 323 FEP owners changed: the two projection emitters correct their
Lean declaration lines, namespace, and syntax path; two output/subprocess
owners and the capture-journal core gained portable Windows atomic-write
fallbacks. All six GNN owner digests stayed fixed. Both model signatures, the
scalar render provenance, and the proof manifest were regenerated; the
rendered runner and Lean probe are byte-identical.

The earlier [GNN dependency review](../specs/gnn-bridge-q7-continuous-ou-proof/README.md#gnn-dependency-review)
paired FEP `f5de96905f03070cb1bae62c1b972033aacf54af` with GNN
`66cb7e44fc17eaa669d34fc58c02bf6915daa48d`. All 323 FEP owner hashes stayed
fixed, only `uv.lock` changed among the six GNN owners, and the Q7 review
checked the scalar program emitted by the updated renderer.

The earlier [package build review](../specs/gnn-bridge-q7-continuous-ou-proof/README.md#package-build-requirements)
paired FEP `424d80972dbe263b2a2086955e44b16a3dae220b` with GNN
`7990ff8863ee28e75e5f025770f0a9ce897ab4b0`. Three FEP owners defined or
checked the setuptools requirement for both distributions.

The earlier [Q7 toolchain patch review](../specs/gnn-bridge-q7-continuous-ou-proof/README.md#toolchain-patch-review)
paired FEP `7825eae937e65a2aa85b9f593455f12a0cac8ef7` with GNN
`7990ff8863ee28e75e5f025770f0a9ce897ab4b0`. Four FEP owner digests changed.
Both model signatures were renewed.

The [Q7 manuscript identity review](../specs/gnn-bridge-q7-continuous-ou-proof/README.md#manuscript-identity-review)
covers the earlier FEP `2ba462405ad5d7c973a5578a09c3952ac3561f36` and GNN
`aaf21d3273f60a667bf3f11fd14bc461f253823a` pair, not the stored W2 pair.
That replay used Lean version 4.37.0 to check 26 FEP modules and 12 Q7 theorems using only
standard axioms. The receipt establishes static
coefficient-approximation and real-arithmetic bounds. It records
`runtime_execution_verified: false`. Local verification on macOS arm64 used the
same scalar JAX artifact as the previous checkpoint. The W1 syntax pin
tracks the revised GNN rules for declaration attributes, tensor orders
and probability checks.

The job uses the pinned `actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1`
(v7.0.1), `astral-sh/setup-uv@36300bab3f61b84e19f32b6bd26b7897f3c7e951`
(v10.4.2) and `actions/upload-artifact@cf430e030ddbb5b0abf93d22962f4752f3646cd9`
(v7.0.2), and calls `bash scripts/gate.sh gnn`. It does not use
`ActiveInferenceInstitute/.github/.github/actions/setup-python-uv@7159e67315330aac8e414aebae0ad1e999a41448`.

The workflow defines this job for all pull requests. It skips the conformance
arm for Markdown changes admitted by the documentation allowlist. This
pointer's `.github/` location is outside that allowlist. The arm runs the
GNN–FEP reader described below, then
`generate_probe.py --check` under `specs/gnn-bridge-q5-artifact-proof` and
`specs/cascadia-geo-act-proof`,
`check_geo_notation_bridge.py --check` over
`specs/geo-infer-notation-bridge/data/notation-map.yaml` against
`config/theorem_maturity.yaml`, `validate_retained.py` with
`test_validate_retained.py`, and `pytest` on
`specs/gnn-semantic-witness-v1/test_composition.py`. The Cascadia gate
regenerates its instance in memory from
`specs/cascadia-geo-act-proof/fixtures/smith_river_homing.gnn.md`, failing on
any byte difference; the reader's own scan finds that one `*.gnn.md` and no
other. The job installs the pinned GNN revision but does not check out a GNN
working tree, so the pin's owner digests are re-verified against a checkout by
`fep-formal bridge status --gnn-root PATH`, not here.

## GNN–FEP reader: adopted

The [GNN–FEP workflow contract](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/blob/main/docs/workflows/gnn-fep.md)
gives pin parsing, pin and pointer validation, and `*.gnn.md` validation one
home: `gnn.importers` in the pinned GNN revision. This repository adopts that
reader and keeps no copy of it.

Before the shared-reader cutover, the recorded revision was
`2778e65c2228148417b2cf71832eb86a019785fb`, with no release tag. That tree
predates `src/gnn/importers.py` (`e6a9d3917`), so neither the module nor
`python -m gnn.importers` existed in the environment the pin named:
`git show 2778e65c:src/gnn/importers.py` fails, and a checker run against a
newer checkout was diagnostic only. The pin then named `v5.1.0` at
`75c834bd8519dc7b5adc4d24f16bf393cfd1ecdf`, the first release carrying the
reader. The custody record subsequently named `2001b94fe6f55f7532619d8d53bb28c705997a94`
and the integration checkpoint `c44896439ad8e2e2b50ef99f519182550098807e`.
It later named `1e3235b06aab576369a522b1dd330692e0457390`, then
`034c41ba4347bda17a7908d5b7870559f9ce6772` followed by
`e365e166cedb1ee57025331fd3c3e21f5d8bcf78` and
`75d38fc78cda06c8e72966c15b4fc99b4e8df291`. The later checkpoint
`aaa19769b84a40b455e90c4f8796a10da1b05242` is also historical.
`bash scripts/gate.sh gnn` installs the revision named in the custody record and runs:

```bash
python -m gnn.importers check --repo . \
  --pin specs/gnn-bridge-w2-source-custody/source-pin.json --pin-party gnn \
  --require-pointer --workflow .github/workflows/ci.yml --job gnn-conformance
```

The arm installs the package from the pinned commit rather than from a checkout
(`uv run --with "generalized-notation-notation @ git+https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation@<pinned commit>"`,
where the commit is read from the pin), so the pin reader, the pointer rules and
the specification parser are the ones shipped by the current revision.

The reader reports one warning, `pin-schema-unversioned`: a two-party custody
pin keeps `schema_version: 1` plus per-file owner digests, so it does not
declare the flat `gnn-importer-pin/v1` shape. That is the expected state for
this artifact, not a field this repository should invent.

The cutover deleted no local reader, because this repository never added one:
the blocked state was a documented pointer with no GNN reader at all. The
duplicate the contract names, `bridge/operations.py:pin_sources`, produces both
parties' owner-digest records and is not a pin parser; the contract's own
member note keeps `fep_formal`'s owner-digest and paired-revision gates, so it
stays.
