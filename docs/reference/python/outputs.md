# Manuscript, reports, and visualizations

Build reports, manuscript inputs, the formalism atlas, and the numerical dashboard.

[Python API index](README.md)

## Manuscript and reports

```python
from fep_formal.output import (
    Reporter,
    build_manuscript_vars,
    manuscript_projection_drift,
    render_manuscript,
)

variables = build_manuscript_vars(catalogue, project_root)
assert manuscript_projection_drift(project_root, catalogue) == ()
rendered = render_manuscript(source_dir, destination_dir, variables)
paths = Reporter(project_root).generate(catalogue, pipeline_result)
```

Manuscript variables contain semantic counts and complete evidence sentences;
they do not turn unavailable run metrics into zero-valued success. The drift
check pins canonical topic, formalism, toolchain, test-census, and appendix
bytes while comparing only the schema—not local values—of receipt/provider
blocks. Rendering validates the full placeholder inventory before writing,
rejects source and destination aliasing, and atomically writes a separate
build tree.

The unified formalism appendix is assembled from two pure component renderers:
the exact Lean catalog and its typeset theorem signatures. There is one
writer for the unified appendix and one writer for manuscript variables.

`Reporter.generate` writes a timestamped Markdown/JSON report bundle and its
verification manifest. Use `ReportPaths` for emitted locations and validate the
bundle before making evidence claims.

## Formalism atlas

```python
from fep_formal.output import (
    atlas_projection_drift,
    build_formalism_atlas,
    render_formalism_atlas_html,
    render_formalism_atlas_svg,
    write_formalism_atlas,
)

atlas = build_formalism_atlas(project_root)
svg = render_formalism_atlas_svg(atlas)
html = render_formalism_atlas_html(atlas)
paths = write_formalism_atlas(project_root)
```

Both renderers consume one positioned immutable model built from canonical
coverage. They conserve every topic, retained capability, and authored edge;
formal witnesses are displayed but never inferred. The outputs use no external
assets, and the HTML includes keyboard interaction and complete tables.

## Formal-kernel dashboard

```python
from fep_formal.output import (
    build_formal_kernel_dashboard,
    formal_kernel_dashboard_drift,
    render_formal_kernel_dashboard_html,
    render_formal_kernel_dashboard_svg,
    write_formal_kernel_dashboard,
)

dashboard = build_formal_kernel_dashboard(project_root)
svg = render_formal_kernel_dashboard_svg(dashboard)
html = render_formal_kernel_dashboard_html(dashboard)
paths = write_formal_kernel_dashboard(project_root)
assert formal_kernel_dashboard_drift(project_root) == ()
```

The immutable dashboard model binds summary metrics to canonical formalism
coverage and evaluates one deterministic witness for each of the seventeen
expansion families: Bayesian reconstruction, variational duality, control,
temporal inference, causal intervention, generalized predictive coding, path
thermodynamics, categorical Fisher geometry, consensus, concentration,
Laplace/Brier risk, policy-tree feedback, native blanket transfer,
exponential-family duality, the two-state master equation, the standalone
expected-free-energy floor, and geometric-mechanics skew cancellation. Every witness
owns typed equality, inequality, or predicate checks with per-check tolerances;
acceptance is their conjunction plus the boundary observation. The SVG and
HTML are offline projections of the same source data. They are explanatory
numerical checks, not theorem or empirical-evidence receipts.
