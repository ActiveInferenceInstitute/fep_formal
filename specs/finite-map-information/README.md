# How much does an observation improve a decision?

Suppose a classifier guesses a hidden class and incurs a loss of one for a
wrong guess and zero for a correct one. Each row of the table below gives the
joint counts of one observation and the two possible classes.

| Observation | Class A | Class B |
| --- | ---: | ---: |
| Red | 4 | 1 |
| Blue | 1 | 4 |

Without the color, either fixed guess classifies 5 of 10 cases correctly.
Observing the color lets the classifier choose A for red and B for blue,
classifying 8 correctly. Its gain in success probability is exactly 3/10.

## The equality criterion

Write `w(o,c)` for the joint count of observation `o` and class `c`.
Maximizing the joint count within a positive-mass row gives a maximum a
posteriori (MAP) decision because every class shares the same row normalizer.
A zero-mass row contributes zero for every decision.

- **Observation erased.** The best fixed class succeeds on
  `max_c Σ_o w(o,c)` cases.
- **Observation available.** Choosing a MAP class in each row succeeds on
  `Σ_o max_c w(o,c)` cases.
- **Equality.** The two counts agree exactly when some single class maximizes
  every row. If a fixed class misses even one row maximum, it loses at least
  one count there and cannot recover that count anywhere else.

For example, the rows `(2,2)`, `(1,3)`, and `(0,0)` all admit B as a
maximizer. A first-column tie-breaker chooses A, B, and A, respectively, yet
using B everywhere also scores 5. Equality depends on the intersection of the
sets of maximizing classes. Checking that the tie-broken labels agree would
miss this case.

When only a group of observations is revealed, apply the same criterion within
each group. Grouping observations preserves optimal accuracy exactly when every
group has its own common maximizing class. This permits a different class in
each group.

## Decisions with unequal losses

Let `L(c,a)` be the nonnegative integer cost of taking action `a` when the
true class is `c`. For each observation, form the unnormalized loss of each
action, `R(o,a) = Σ_c w(o,c) L(c,a)`. Comparing these values within a row
requires no posterior division, including when the row has zero mass.

| Information available | Smallest total loss |
| --- | --- |
| No observation | `min_a Σ_o R(o,a)` |
| The observation | `Σ_o min_a R(o,a)` |

Take the best fixed action. In each row its loss is at least the row
minimum. The count-weighted total losses agree exactly when some action
minimizes every row. Dividing their difference by the total count gives the
reduction in expected loss. Under zero-one classification loss, each row's
loss for predicting a class is its mass minus that class's count. Hence the
reduction equals the increase in MAP accuracy.

The [loss-matrix example](../../docs/reference/python/methods.md#value-of-information-under-a-loss-matrix)
uses two classes and three actions. The optimal action in one row is to
defer even though one class has a strict majority.

## Lean and Python

The [Lean source](FiniteMAP.lean) computes the winning class from a nonempty
enumeration and uses natural-number joint counts. The proof covers any finite
number of rows or classes. Empty blocks, repeated rows and zero totals are
valid in the count identities. Dividing by the total to obtain probabilities
requires positive total mass.

| Lean theorem in `FEP.FiniteMAP` | What it establishes |
| --- | --- |
| `policy_le_observed` | Any rule that reports a candidate for each observation has at most the MAP success count. |
| `erased_le_observed` | Observing a row weakly improves the best fixed decision. |
| `erased_eq_observed_iff` | Erasure preserves the count exactly when there is a common maximizer. |
| `coarsened_le_fine` | Replacing an observation with its block cannot increase the best attainable count. |
| `coarsened_eq_fine_iff` | Equality holds exactly when every block admits a common maximizer. |

The same namespace defines `rowLoss` for a count table and loss function.
`observedLoss_le_policy` bounds loss against every admissible decision rule.
`observedLoss_eq_erasedLoss_iff` characterizes equality when the observation is erased, and
`fineLoss_eq_coarsenedLoss_iff` gives the per-group condition. These laws allow
different types for true classes and possible actions.

The Python API computes exact fractional gains for positive-total tables with
`finite_map_value` and `finite_decision_value`.
[API conventions and worked examples](../../docs/reference/python/methods.md#value-of-observation-for-classification)

The repository's
[decision-risk foundation](../../src/fep_formal/formal/decision_risk.lean)
separately treats randomized garbling for measure-theoretic kernels and general
losses. A formal translation between the count table and that kernel is open.

From the repository root, compile the proof and the worked examples with the
pinned Lean toolchain. The proof imports only the Lean standard library.

```sh
(cd lean && lean -DwarningAsError=true ../specs/finite-map-information/FiniteMAP.lean)
uv run pytest tests/test_finite_map_proof.py -q --no-cov
```

The pytest probe also audits the dependencies of the policy, equality and
coarsening proofs. Their permitted logical axioms are `propext` and
`Quot.sound`.
