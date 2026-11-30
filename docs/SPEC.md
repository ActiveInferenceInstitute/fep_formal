# Documentation specification

Documentation is self-contained within this checkout and must describe the
current FEP_Formal project, `fep-formal` CLI and `fep_formal` package contract.
Project branding must not rename actual imports, commands, environment
variables, serialized keys or historical mirror identities. Every relative
link must resolve from its owning Markdown file. Generated manuscript inputs are materialized by
`uv run fep-formal catalogue` before cross-reference validation.

The [root required-check inventory](../AGENTS.md#required-checks) owns the
complete command list, including strict root-inclusive links and Markdown
hygiene, pin/latest-stable audit and manuscript cross-references.
[Testing](development/testing.md) explains local and hosted acceptance boundaries.

Claims about catalog compilation must be backed by a current validated
native receipt. Claims about maintained-module declarations and axioms must be
backed by the formalism audit. Claims about Hermes/OpenGauss execution must be
backed by an independently validated complete `full` result and its manifest.
Offline catalog output must be labeled as catalog data, and numerical
dashboard witnesses must never be described as proof evidence.

## Documentation layout

The [documentation map](README.md) routes readers through the operator,
reference, development, integration, research, publication, and review
sections. Each section has its own index. The [flat index](documentation-index.md)
lists canonical paths. Generated reports and historical records keep the
paths used by their producers and receipts.

## Prospective design boundary

Files under [`docs/design/`](design/README.md) describe proposed research and
architecture. They may name target declarations and acceptance probes, but
they do not extend the current topic roster, maturity ledger, capability graph,
formal module manifest, or evidence receipts. A design goal becomes active only
through a bounded implementation spec under `specs/`; generated coverage must
never project unimplemented design objects.

Current-state documentation links to canonical source or generated evidence.
Design documentation links back to those owners and must not copy their live
counts, theorem rosters, or capability status as a second authority.
