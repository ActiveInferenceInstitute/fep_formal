# Python catalog and authoring

Load catalog entries, authoring metadata, and coverage records.

[Python API index](README.md)

## Catalog

```python
from fep_formal.catalogue import FEPTopicCatalogue, TopicEntry

catalogue = FEPTopicCatalogue.default()
assert catalogue.topics[0].id == "fep-001"
assert catalogue.topics[-1].id == "fep-168"
summary = catalogue.summary()
```

`FEPTopicCatalogue.default()` reads the generated `topics.yaml` bundled in the
wheel through `importlib.resources`; it does not require a repository checkout.
`from_yaml(path)` is the explicit-path variant. Both reject an incomplete or
reordered roster, malformed fields, unknown areas/dispositions, empty Lean or
equation data, and theorem/equation-count drift.

`TopicEntry` is an immutable projection with these fields:

| Field | Meaning |
| --- | --- |
| `id`, `title`, `area` | Stable identity and five-area classification |
| `mathlib`, `mathlib_status` | Declared library surface and syntactic maturity |
| `primary_theorem` | Audited principal declaration for the row |
| `semantic_disposition` | Claim-alignment class, independent of compilation |
| `nl`, `assumption_review`, `non_vacuity`, `acceptance_probe` | Reviewed semantic projection |
| `lean_sketch` | Canonical generated Lean body |
| `latex_equations` | Typeset signatures in declaration order |

`summary()` returns topic, area, Mathlib-maturity, semantic-disposition, and
area-by-disposition counts computed from the loaded rows. It does not report
verification success.

## Authoring and coverage loaders

The maintainer-facing catalog API also exports:

```python
from fep_formal.catalogue import (
    load_catalogue_metadata,
    load_formalism_graph,
    load_formalism_novelty,
    load_theorem_maturity,
)
```

These functions accept explicit `Path` inputs and strictly validate the four
maintained checkout sources. The formalism graph distinguishes derivational
`formal`, non-implicational `formal_pairing`, `conceptual`, and `blocked_by`
edges and rejects unknown targets, self-edges, duplicates, unsorted data,
formal cycles, and unused capability nodes. Both theorem-witnessed edge kinds
require qualified composition-leaf declarations that use both endpoints;
capability nodes retain an
`open`/`partial`/`satisfied` status and declaration evidence when resolved.

The metadata, semantic review and relation sources remain authored in the
checkout. The methods module packages byte-identical generated copies for
portable mathematical inspection; novelty remains a checkout authoring input.
These low-level loaders still take explicit paths. The portable default is the
validated `fep_formal.methods` join documented below.
