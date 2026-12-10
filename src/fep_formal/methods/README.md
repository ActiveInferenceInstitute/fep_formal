# `fep_formal.methods`

Portable, offline mathematical positioning of the FEP_Formal catalog. The
package validates the canonical topic, maturity, relation, and positioning
inputs, then answers exact queries and renders deterministic artifacts: a JSON
and Markdown projection, a visual model, SVG panels, and a self-contained
`mathematical-map.html`.

```text
installed data or explicit checkout → validated MathematicalPositioning
                                    → queries (CLI / API)
                                    → positioning.json / .md, visual-model.json,
                                      mathematical-map.html, panels/*.svg
```

`build_mathematical_positioning(project_root=None)` uses the installed package
data; passing a checkout root reads the canonical owners instead. The result
records its `SourceOrigin` and the SHA-256 of every byte read. Queries
(`inspect_topic`, `inspect_family`, `inspect_theorem`, `analyze_topic`,
`positioning_neighbors`, `cross_corpus_embedding`) return detached copies.

`load_packaged_formalism_query()` returns that same immutable model after
checking its consumed resources and package Python files against the installed
wheel's `RECORD` hashes/sizes, before and after analysis. It rejects missing or
unverifiable metadata and changed members, including coherent relation edits.
It requires a real wheel installation; use the explicit checkout builder while
authoring. Integrity is relative to trusted installation metadata, and does not
authenticate replacement of the entire distribution. No extra query registry,
subprocess, network operation or native receipt is introduced. See the
[installed query API](../../../docs/api.md#mathematical-methods).

Use `uv run fep-formal methods --help`. `inspect`, `neighbors`, `probe`, `gibbs`, `map-value`, `decision-value`,
`analyze`, `theorem`, `embedding`, and `check` perform no writes; `export`
writes the artifact tree under `--output-root` (default
`output/mathematical-methods`). Failures print a JSON error and exit 1.

`probes.py` owns finite diagnostic examples (Bernoulli Fisher interior,
KL support boundary, Fisher chart degeneracy, descent without identification)
and a deterministic two-dimensional classical MDS over binary feature vectors,
computed with its declared fixed-precision `Decimal` contract so artifact bytes
do not depend on LAPACK or platform libm.

The same owner exposes `finite_expectation`, `log_partition`,
`exponential_tilt` and `gibbs_duality_diagnostics` for arbitrary finite inputs.
The expectation accumulates products exactly before rounding. Gibbs weights
use supported, centered high-precision arithmetic; diagnostics distinguish
reference zeros from numerical underflow and report normalization explicitly.
The `gibbs` CLI accepts three required JSON arrays and works without loading a
catalog model. See the [numerical API guide](../../../docs/mathematical-methods.md#reusable-finite-variational-methods)
for conventions, examples and range boundaries.

For zero-one classification loss, `finite_map_value` compares optimal success
counts before and after observing a row of a joint count table. The
[`map-value` command](../../../docs/reference/cli-reference.md#portable-mathematical-methods)
accepts the same table as JSON and reports the exact gain in accuracy.
For arbitrary nonnegative integer costs, `finite_decision_value` and
`methods decision-value` take an additional class-by-action loss matrix.
The result is the exact reduction in expected loss from observing the row.
See the [worked example](../../../docs/reference/python/methods.md#value-of-information-under-a-loss-matrix).

`finite_grouped_decision_value(counts, losses, groups)` lets several rows
share an action. Supply one nonnegative integer label per row, or pass the
same list as JSON with `methods decision-value --groups`. In the 14-case
example, the fixed, grouped and row-specific losses are 14, 12 and 4.
Observing the group saves 1/7 loss units per case and observing the full row
saves a further 4/7. See the [grouped API example](../../../docs/reference/python/methods.md#observing-a-group-before-the-full-row).

`finite_channel_decision_value(counts, losses, channel)` evaluates a noisy
observation. Each input row of `channel` gives integer weights for the
possible outputs. Dividing by their common positive row sum gives the
conditional probabilities. Here the binary channel flips a label one quarter
of the time.

```python
from fractions import Fraction
from fep_formal.methods import finite_channel_decision_value

result = finite_channel_decision_value(
    counts=[[4, 1], [1, 4]], losses=[[0, 1], [1, 0]], channel=[[3, 1], [1, 3]]
)
assert result.output_counts == ((13, 7), (7, 13))
assert result.channel_risk == Fraction(7, 20)  # 14 mistakes in 40 weighted cases
```

The original 10 cases have fixed-action risk 5/10 and fully observed risk
2/10. The channel therefore saves 3/20 loss units per case, and seeing its
input would save a further 3/20. For successive channels, pass
`result.output_counts` to the next calculation with the same loss matrix.

To check how two channels are related independently of a particular loss
matrix, use `check_channel_garbling(source, target, postprocessor)`. The
result compares every target probability with the source followed by the
supplied postprocessor. See the [worked comparison](../../../docs/reference/python/methods.md#checking-a-proposed-channel-postprocessor).

Use `find_channel_garbling(source, target)` when the postprocessor is
unknown. It returns a stochastic ticket matrix or a payoff table that
separates the two experiments under a uniform input prior.
[Exact feasibility and certificate verification](../../../docs/reference/python/methods.md#finding-a-postprocessor-or-a-separating-decision-problem)

Use `channel_deficiency(source, target)` to compute the minimum worst-input
total variation error. It returns an optimal postprocessor and a payoff table
that gives the same lower bound. [Approximate simulation and certificates](../../../docs/reference/python/methods.md#how-closely-can-one-channel-simulate-another)

Use `channel_deficiency_bounds` to keep independently checked lower and
upper witnesses when a pivot budget expires. Exact and interval v1 files
share a strict schema-dispatching reader, `read_deficiency_certificate`.
[Partial certificates](../../../docs/reference/python/methods.md#checking-an-interval-certificate)

Everything here is explanatory context, not proof. Source validation is text
analysis, not Lean elaboration; family domains are editorial unions; feature
distance and MDS coordinates compare authored assignments and create no
theorem relation. No native receipt, Hermes/OpenGauss execution, or upstream
code execution is involved.

```python
from fep_formal.methods import build_mathematical_positioning, inspect_topic

model = build_mathematical_positioning()
print(inspect_topic(model, "fep-038")["primary_theorem_qualified"])
```

See the [guide](../../../docs/mathematical-methods.md), the
[slice README](../../../specs/openai-math-methods/README.md), and the
[generated outputs](../../../docs/mathematical-positioning/positioning.md).
