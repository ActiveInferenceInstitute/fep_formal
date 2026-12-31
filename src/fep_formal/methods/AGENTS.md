# `fep_formal.methods` contract

- `model.py` owns source resolution (installed package data or an explicit
  checkout), strict YAML loading, policy and cross-corpus validation, the
  immutable `MathematicalPositioning` model, the exact-query functions and
  installed-wheel `RECORD` integrity checks.
- `probes.py` owns deterministic numerical boundary probes, reusable finite
  Gibbs methods, exact count-table decision values, rational replay of
  the finite ontology experiments and the fixed-precision
  `classical_mds`. It uses the shared `FepFormalError` base and the strict JSON loader
  for serialized deficiency certificates.
- `projection.py` owns the JSON and Markdown renderers, the combined artifact
  byte map, atomic export, and the non-mutating drift check.
- `visualization.py` owns the visual model, SVG panels, and the offline
  `mathematical-map.html`. It is not re-exported from `__init__.py`; import
  its names from `fep_formal.methods.visualization`.

This package is offline and non-proof. Do not add a Lean declaration, native
receipt, Hermes/OpenGauss call, upstream execution, or scientific promotion.
Declaration resolution is source-text validation, never compilation. Feature
proximity, MDS coordinates, and probes must never create a relation edge or
witness. `build_mathematical_positioning` reads owner bytes and must refuse
(raise `PositioningError`) when they disagree with the imported runtime
snapshot or change during analysis. Do not weaken the duplicate-key YAML
loader. Exports go through `atomic_write_bytes`; `mathematical_positioning_drift`
must stay read-only and must not create the output directory.

Generated copies under `src/fep_formal/data/` are byte copies of the canonical
`config/`, `specs/openai-math-methods/positioning.yaml` and
[ontology exchange](../../../specs/ontology-bridge/README.md) owners. Refresh them
with `specs/openai-math-methods/generate_package_methods.py`, never by hand.
Changing any `methods/*.py` file changes the owner hashes it validates against.

Keep published definitions, aliases and nulls verbatim. `inspect_ontology`
uses exact selectors. Labels that are absent from the GNN declarations differ
from those present with no unique match. Keep a resolved ID outside the
selection distinct from either case. A topic link provides context only.
Review the declaration owner, statement and namespace variables before any
digest change. Keep live sibling reads in the opt-in spec replay.
Keep exact query indexes local to a validated model. Retain only immutable
row bytes. Never cache a successful file or wheel integrity decision.
Validate the experiment roster and recompute all products when building
the model. Preserve null conditionals in the output. Derive signs and
policy modes from exact fractions. Round only the display and chart
geometry. Include the static results when scripting is disabled.

Keep the original exchange bytes and reviewed policy bound to the model.
The complete export writes a [portable pair](../../../specs/ontology-bridge/portable.md).
Only this export supplies the trace digest to the HTML renderer. A saved
visual model can be projected again without its neighboring files. Check that
this standalone path emits no links to missing downloads.

```python
from fep_formal.methods import (
    BoundaryProbeError,
    ChannelDeficiency,
    ChannelDeficiencyBounds,
    ChannelDeficiencyCertificate,
    ChannelDeficiencyCheck,
    ChannelDeficiencyIntervalCertificate,
    ChannelGarblingCheck,
    ChannelGarblingSearch,
    ChannelProbabilityMismatch,
    ChannelSearchLimit,
    ChannelSeparation,
    FiniteChannelDecisionValue,
    FiniteDecisionValue,
    FiniteGroupedDecisionValue,
    FiniteMapValue,
    MathematicalPositioning,
    PositioningError,
    SourceOrigin,
    analyze_topic,
    bernoulli_fisher,
    build_mathematical_positioning,
    channel_deficiency,
    channel_deficiency_bounds,
    check_channel_deficiency,
    check_channel_garbling,
    check_channel_separation,
    classical_mds,
    cross_corpus_embedding,
    evaluate_boundary_probes,
    exponential_tilt,
    export_mathematical_positioning,
    extended_kl,
    find_channel_garbling,
    finite_channel_decision_value,
    finite_channel_information,
    finite_decision_value,
    finite_expectation,
    finite_grouped_decision_value,
    finite_kl_totalized,
    finite_map_value,
    gibbs_duality_diagnostics,
    inspect_family,
    inspect_ontology,
    inspect_theorem,
    inspect_topic,
    load_packaged_formalism_query,
    log_partition,
    mathematical_positioning_bytes,
    mathematical_positioning_drift,
    package_resource_drift,
    positioning_neighbors,
    read_deficiency_certificate,
)
```

The CLI branch is `fep-formal methods {inspect,neighbors,probe,gibbs,map-value,decision-value,check-garbling,find-garbling,channel-deficiency,analyze,theorem,embedding,export,check}`.
It needs no checkout (installed data is used); `export` writes only under
`--output-root`, and `check` is read-only. Test in
`tests/test_mathematical_methods.py` (import surface also in
`tests/test_subpackage_imports.py`; slice tests in
`specs/openai-math-methods/test_*.py`). The existing export tests write to
`tmp_path`; follow that.

The arbitrary-input Gibbs CLI requires JSON arrays for `--candidate`,
`--reference` and `--potential`. It does not load a positioning model or claim
source validation. Scalar helpers retain accepted literal masses; diagnostics
normalize explicitly and report original mass sums. Keep true reference zeros
separate from floating optimizer underflow, and calculate the gap against
analytic log weights. Preserve the existing totalized/extended KL conventions.
Finite unrepresentable outputs fail explicitly; true extended-domain infinities
are JSON strings. Numerical identity residuals are not proof certificates.
Independent arithmetic contracts live in
`tests/test_generic_variational_methods.py`.

`finite_grouped_decision_value` and `methods decision-value --groups` assign
one nonnegative integer label to each observation row. Keep group labels in
first-appearance order, including labels on zero-mass rows. Boolean labels,
negative labels and length mismatches raise `BoundaryProbeError` at the API.
`group_gain`, `refinement_gain` and total `gain` use the full table's count
as denominator. The API returns reduced `Fraction` values and the CLI emits
integer numerator/denominator pairs. The direct policy enumeration in
`tests/test_finite_grouped_decision_value.py` covers all five partitions of
three rows.

`finite_channel_decision_value(counts, losses, channel)` uses an
observation-by-output matrix with nonnegative integer entries and the same
positive row sum `channel_denominator` on every row, including zero-count
inputs. `total_count`, `fixed_loss_sum` and `observed_loss_sum` use the original
count units. `output_counts` and `scaled_channel_loss_sum` are scaled by the
channel denominator. `channel_risk` divides the scaled loss by
`total_count * channel_denominator`. Preserve all minimizing action indices
per output and the actions minimizing every contributing input's loss.
An impossible output admits all actions in both tuples.

`check_channel_garbling(source, target, postprocessor)` compares the
source–postprocessor product with the target after accounting for each
matrix's denominator. Preserve raw product tickets, compare probabilities
by exact cross-multiplication, and report the first row-major mismatch.
The decision is specific to the supplied postprocessor.

`find_channel_garbling(source, target)` searches the full rational
postprocessor polytope. Keep pivot arithmetic exact and use Bland’s rule
for both entering and leaving variables. Verify positive results through
`check_channel_garbling` and negative results through `check_channel_separation`.
A caller’s pivot limit reports undetermined feasibility via `ChannelSearchLimit`.

The directed distance from `channel_deficiency(source, target)` minimizes
worst-input total variation over stochastic postprocessors. Preserve replay
through `check_channel_deficiency` with integer tickets and payoffs.

Use `channel_deficiency_bounds` for an opt-in budget-limited interval.
Check endpoints against the original matrices, and preserve the separate
exact and interval schema tags and exact-search exception behavior.

See [README.md](README.md), [../AGENTS.md](../AGENTS.md),
[../../../docs/mathematical-methods.md](../../../docs/mathematical-methods.md),
and [../../../specs/openai-math-methods/README.md](../../../specs/openai-math-methods/README.md).
