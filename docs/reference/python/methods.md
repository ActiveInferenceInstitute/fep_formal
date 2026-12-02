# Mathematical methods API

Load portable contracts and use finite numerical methods.

[Python API index](README.md)

## Mathematical methods

```python
from fep_formal.methods import (
    build_mathematical_positioning,
    inspect_topic,
    analyze_topic,
    inspect_theorem,
    cross_corpus_embedding,
)

model = build_mathematical_positioning()
contract = inspect_topic(model, "fep-001")
analysis = analyze_topic(model, "fep-001")
statement = inspect_theorem(model, contract["primary_theorem_qualified"])
embedding = cross_corpus_embedding(model)
```

`build_mathematical_positioning()` validates the installed metadata, semantic
contracts, authored relations, family positioning policy and packaged Lean
resources. Pass an explicit checkout path to inspect its canonical owners.
The model labels its origin; source resolution supplies no native receipt.
Family features are inherited context. Neighbor queries use explicit binary
features, and bounded probes make failed transfers visible. Export/check
interfaces produce/read exactly the same JSON, Markdown, HTML and SVG model;
checks do not repair drift. See [mathematical methods](../../research/mathematical-methods.md)
for all public commands, mathematical scope and maintenance ownership.

For an installed wheel with an independent file-integrity check, use the same
immutable query type through the narrower entry point:

```python
from fep_formal.methods import load_packaged_formalism_query, inspect_topic

query = load_packaged_formalism_query()
contract = inspect_topic(query, "fep-001")
```

This entry point checks every consumed owner/resource and package Python file
against the installed distribution's standard `RECORD` hashes and sizes, builds
the existing canonical join, and checks the binding again. Missing or malformed
RECORD members, mismatched consumed bytes and a foreign selected distribution
raise `PositioningError`. Resolved directory aliases can identify the same
installed package without changing its RECORD member names or checks.
Editable checkouts use `build_mathematical_positioning(project_root)` instead.
The query retains schema version 1, exact assumptions, qualified declarations,
relation kinds, capability states, owner digests and its installed origin.
`as_dict()` returns a detached view; no additional mathematical registry or
materialized query snapshot is shipped.

The integrity boundary is the trusted installed wheel metadata. Replacing the
whole distribution and its `RECORD` is outside that boundary. The operation
reads files without launching Lean, a provider, a subprocess or a network call.
Its source-text model contains no live proof receipt; native and full-run
acceptance retain their separate validators.

The development checkout adds four reusable finite numerical methods:

```python
from fep_formal.methods import (
    finite_expectation,
    log_partition,
    exponential_tilt,
    gibbs_duality_diagnostics,
)

q, potential = (0.5, 0.5), (0.0, -1000.0)
mean = finite_expectation(q, potential)
log_z = log_partition(q, potential)
optimizer = exponential_tilt(q, potential)
diagnostic = gibbs_duality_diagnostics(q, q, potential)
```

These functions operate on numerical inputs without building a positioning
model. The [numerical contract](../../research/mathematical-methods.md#reusable-finite-variational-methods)
defines literal versus normalized masses, exact weighted accumulation,
supported log-domain scaling, true support failure and optimizer underflow.
