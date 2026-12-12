# Factor axes, partial likelihoods and finite preferences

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

## Which factors does a likelihood need?

[Representations.lean](Representations.lean) works one modality at a time. Let
$D$ be a subset of factor labels and $r_D$ the restriction of a joint state
to those labels. Give one joint state as a witness that the product is
inhabited. The theorem `unique_restriction` proves the equivalence

$$
A\text{ lawful}\ \land\ \big[\forall s,t,\ r_D(s)=r_D(t)\Rightarrow A(\cdot,s)=A(\cdot,t)\big]
\quad\Longleftrightarrow\quad
\exists!\,B\text{ lawful with } \forall o,s,\ A(o,s)=B(o,r_D(s)).
$$

The implication on the left applies to every pair of states. Lawfulness
requires a nonnegative column summing to one at every state. To construct
$B$, fill the omitted factors from the witness and apply $A$. Agreement on
each fiber makes the result independent of that fill. Every smaller tuple
has a completion, so two candidate tables must agree on every entry.
Without a joint state, an empty omitted carrier can make the equality
vacuous while the reduced table still has multiple choices.

The sensor in the [audit](Audit.lean) reports the second bit with certainty.
The last two rows illustrate why the first bit alone cannot suffice.

| First bit | Second bit | Probability of reporting true |
|---|---|---|
| 0 | 0 | 0 |
| 0 | 1 | 1 |
| 1 | 0 | 0 |
| 1 | 1 | 1 |

## Conventions at the payload boundary

| Input | Representation | Rejection example |
|---|---|---|
| Partial likelihood | Select labels per modality, expand to the full state product, then use the declared axis order. | Keeping only the first bit cannot represent this sensor. |
| No control | Use `Unit` for the action. Its unique normalized habit assigns mass one. | A zero habit on the singleton fails normalization. |
| Log preferences | Convert finite scores on a nonempty outcome type with $p_i=\exp(c_i)/\sum_j\exp(c_j)$. Adding a common constant preserves the law. | Raw scores of $-1$ fail the payload law. |
| Ontology | Supply an explicit list of required variable and term pairs. `Matches` checks presence of each pair, allowing project-specific names and additional annotations. | The exemplar binds `A_m0` to `LikelihoodMatrix`. Requiring `TransitionMatrix` there fails. |

These choices describe the mathematical payload. A file adapter must still
supply required declarations, including the singleton habit, and specify
whether scores require conversion. The ontology check tests membership only.
It does not enforce uniqueness or infer terms from naming conventions.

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
factorized module and freshly compiles that module, [the axis proof](FactorAxes.lean),
[the representation proof](Representations.lean)
and [the audit](Audit.lean) with warnings treated as errors. The audit checks
five decisions, 13 consumer examples and 36 theorem dependency reports.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Scope

This proof concerns label coverage and mathematical reindexing. It cannot
infer a file author's intended order from dimensions, check numeric parameter
strings against the payload, or certify a renderer. The module is a
supplement to the existing predicate. The catalog and payload constructors
stay unchanged.
