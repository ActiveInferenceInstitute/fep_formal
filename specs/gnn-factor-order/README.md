# Factor-axis coverage and reordering

This opt-in Lean module for [FEP_Formal #283](https://github.com/ActiveInferenceInstitute/fep_formal/issues/283) imports the
[factorized denotation](../../src/fep_formal/formal/gnn_denotation_factorized.lean).
The existing `FactorizedConforms` checks a likelihood's dimensions in the supplied
order. When two factors both have cardinality two, replacing the second label by the
first leaves that dimension list unchanged.

## What changes

`Naming.HasFullFactorOrder` requires no repeated factor and membership of every
factor. `Naming.checkFullOrder` decides this property for finite labels.
`FactorizedConforms.WithFullFactorOrder` pairs the original proof (`.base`) with that
property (`.full`). Existing callers and constructors need no changes. The check
concerns a shared, full list of likelihood state axes. It imposes no preferred
permutation.

| Order in the Boolean exemplar | Full order | What the proof checks |
|---|---|---|
| `[false,true]` | yes | The original document and payload conform. |
| `[true,false]` | yes | Equal dimensions preserve conformance. Entries must follow their labels. |
| `[false,false]` | no | The old predicate still holds. The distinct states `id` and `fun _ => false` encode identically. |
| `[false,true,true]` | no | Coverage holds and uniqueness fails. |
| `[false]` | no | Uniqueness holds and coverage fails. |

The last two rows isolate independent conditions on the order. They make no claim that
the fixed document passes its original rank check with those lengths.

## Mathematical guarantee

In `FEP.GnnFactorized`, the position map $i\mapsto L_i$ for a list $L$ is bijective
exactly when the order is full. `Naming.full_iff_lossless_bool` proves an independent
characterization. Reading every Boolean assignment in list order gives a bijection
precisely for full orders. An omitted label hides the difference between two
assignments. A duplicate prevents assigning different bits to its two positions.

For arbitrary state carriers $S_f$, the proof derives an inverse between positional
tuples $\prod_i S_{L_i}$ and labeled states $\prod_f S_f$. `Naming.reorder` decodes
the source tuple and reads it in the target order. `FactorizedPayload.reorder_entries`
proves preservation of each likelihood, transition and initial probability when state
arguments travel with their labels. `WithFullFactorOrder.inOrder_lawful` transfers all
five laws, using a change of variables for both the next-state and prior sums.
`FactorizedPayload.predict_inOrder` proves that the outcome marginal $\sum_s
A(y,s)D(s)$ is independent of the full order.

The counterexample `AxisExamples.raw_swap_changes_entries` keeps the tuple
`[false,true]` fixed while reversing its interpretation. The exemplar's asymmetric
prior assigns $3/8$ in one order and $1/8$ in the other. Its likelihood is constant,
so a separate lawful likelihood that reads the first named factor demonstrates a flip
from one to zero. Transport restores the entry. With unequal cardinalities,
`FactorizedConforms.reject_stale_swap` shows that a two-factor swap with an unchanged
declaration already violates the original predicate when a modality exists.

## Replay

From the repository root, use the pinned Lean 4.36.0 toolchain, its
Mathlib cache, Elan, Git and a filesystem that supports symbolic links.

```sh
(cd lean && lake build FepSketches)
python3 -I -B specs/gnn-factor-order/replay.py
```

The [replay](replay.py) verifies the imported source hash against W2 and
the Lake projection. It checks the manifest and all nine pinned dependency
revisions. It reuses built transitive dependencies, excludes the cached
factorized module and freshly compiles that module, [the proof](FactorAxes.lean)
and [the audit](Audit.lean) with warnings treated as errors. The audit checks
five decisions, five consumer examples and 27 theorem dependency reports.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Scope

This proof concerns label coverage and mathematical reindexing. It cannot
infer a file author's intended order from dimensions, check numeric parameter
strings against the payload, or certify a renderer. The module is a
supplement to the existing predicate. The catalog and payload constructors
stay unchanged. The remaining design choices in [#283](https://github.com/ActiveInferenceInstitute/fep_formal/issues/283)
concern ontology conventions, absent habits, log preferences and primitive
partial likelihoods.
