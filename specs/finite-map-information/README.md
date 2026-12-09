# How much does an observation improve a decision?

Suppose a classifier guesses a hidden class and incurs a loss of one for a
wrong guess. Each row gives the joint counts of one observation and the two
possible classes.

| Observation | Class A | Class B |
| --- | ---: | ---: |
| Red | 4 | 1 |
| Blue | 1 | 4 |

Without the color, either fixed guess classifies 5 of 10 cases correctly.
Seeing the color lets the classifier choose A for red and B for blue,
classifying 8 correctly. Its gain in accuracy is exactly 3/10. How much of
that gain survives if we pool observations or sometimes report the wrong color?

## Fine observations and erasure

Write `w(o,c)` for the joint count of observation `o` and true class `c`.
The best fixed class scores `max_c Σ_o w(o,c)` correct decisions. Seeing the
row raises this to `Σ_o max_c w(o,c)`. A maximum joint count in a row of
positive mass also maximizes the posterior probability of the class, since
each posterior shares the same denominator. A zero row contributes zero.

The two success counts agree exactly when some class maximizes every row.
For example, B maximizes all three rows `(2,2)`, `(1,3)`, and `(0,0)`.
A first-column tie-breaker chooses A, B, and A, yet choosing B everywhere
scores the same 5 correct decisions. The equality test must include all
maximizers at a tie. The Python API returns exact fractional gains for
positive-total tables. [Classification API](../../docs/reference/python/methods.md#value-of-observation-for-classification)

For a general decision, let `L(c,a)` be the nonnegative integer cost of
action `a` at truth `c`. Compute one vector of losses per row using
`R(o,a) = Σ_c w(o,c) L(c,a)`. Predicting a class under zero–one loss assigns
each action the row mass minus that class's count. More general loss tables
can have different numbers of classes and actions, including the option to
defer. [Loss-matrix API and example](../../docs/reference/python/methods.md#value-of-information-under-a-loss-matrix)

## Deterministic pooling

A group label reveals which block contains the observation. Within a block,
sum the count rows column by column and choose the least costly action for
the resulting row. This pooling preserves total mass and every fixed action's
total loss. The table gives **unnormalized** optimal losses. Divide each by
the positive total joint mass to obtain expected loss.

| Information available | Optimal loss | When it matches the next finer level |
| --- | --- | --- |
| No label | `min_a Σ_o R(o,a)` | One action minimizes all pooled rows. |
| Group label | `Σ_g min_a Σ_{o∈g} R(o,a)` | Each group admits one action minimizing every row in that group. |
| Exact row | `Σ_o min_a R(o,a)` | The rowwise rule attains the optimum. |

For example, consider the rows `(5,0)`, `(0,3)`, and `(1,5)`. A correct
prediction costs zero. Predicting B for A costs 4, predicting A for B costs
6, and deferring costs 1 for either truth. Group the first two rows and give
the third its own label. On the pooled `(5,3)` row, predicting A costs 18,
predicting B costs 20, and deferring costs 8. On the third row, predicting B
costs 4. The total losses for no label, group label, and exact row are
therefore 14, 12, and 4. The group saves `2/14` units per case and disclosing
the exact row saves a further `8/14`. The gains add to `10/14`.
[Reproduce the calculation in Python](../../docs/reference/python/methods.md#observing-a-group-before-the-full-row)

The chart shows all five partitions of these three rows. Download the HTML
explorer and open it in a browser to change group membership or the cost of
predicting B for A. It displays the minimizing actions and exact gains
offline. [Partition chart](grouped-decision.svg) · [Offline explorer](grouped-decision.html)

## Randomized observations

Let `k(o,y)` count the tickets that map input row `o` to reported output
`y`. Every input has the same positive total number of tickets `d`, giving
a rational channel `P(y|o) = k(o,y)/d`. The channel reads only the input
row. Its output law is the same for every hidden truth and every action at
that row. The Lean sums count each list entry. When two output slots share
a label, add their ticket weights to recover the probability of that label.

The joint loss after receiving output `y` is `Σ_o k(o,y) R(o,a)` in
ticket-weighted units. Sum its minimum over outputs and divide by `d` to
compare with the original count-scale loss. Divide once more by the original
positive total mass to obtain expected loss. This risk is at least the
fine-observation risk. **Equality holds exactly when each output admits one
action that minimizes every input row sending it positive weight.** An output
that can never be reported imposes no constraint.

In the color example, take `keep` tickets that report the input and `flip`
that report its opposite, with `d = keep + flip > 0`. The output table has
mass `10d`. Its smallest mistake count is `2(d + 3 min(keep, flip))`.
Hence for crossover probability `p = flip/d`, the optimal error is
`(1 + 3 min(p, 1−p))/5`. It rises from 20% at faithful transmission to
35% at one-quarter crossover and 50% at a fair coin. Above one-half
crossover the optimal classifier reverses the labels, reaching 20% again at
a certain flip. [Crossover error chart](crossover-error.svg)

Two successive quarter-flip channels disagree with the original label when
exactly one channel flips it. Six of the sixteen ticket pairs do this. The
error after one relay is 14/40 and after two it is 68/160, or 17/40.
For arbitrary rational channels, the composed ticket counts sum the products
along all intermediate outputs. Computing the loss through either representation
gives the same result for every final output and action.

## Proofs and executable checks

| Lean module | Results to inspect |
| --- | --- |
| [FiniteMAP.lean](FiniteMAP.lean) | `FEP.FiniteMAP` defines row losses and proves policy optimality, the common-action erasure criterion, and the identity between zero–one loss reduction and MAP success gain. |
| [GroupedDecision.lean](GroupedDecision.lean) | `FEP.GroupedDecision` proves pooling preserves mass and fixed losses, orders fine, grouped and erased risks, and characterizes both equalities. `gains_telescope` proves the two gains add. |
| [RandomizedDecision.lean](RandomizedDecision.lean) | `FEP.FiniteMAP.channelCost_rowLoss` relates weighted risks to the output count table. `fineLoss_eq_channelLoss_iff` gives the equality criterion, and `BinaryFourToOne.optimalLoss` proves the crossover formula. |
| [ChannelComposition.lean](ChannelComposition.lean) | `FiniteChannel.compose_row_sum` proves the product denominator, `channelCost_compose` identifies the final losses, and `sequential_loss_bounds` orders the risks before and after each relay. |

The count identities allow empty or zero-mass blocks; probability and expected
loss use positive total mass. The two-class example and pooling rules also
appear in the manuscript. Translating these count proofs to the repository's
measure-theoretic decision kernels is a separate proof obligation.
[Manuscript](../../docs/manuscript/04g_finite_active_inference_kernel.md) · [Decision-risk foundation](../../src/fep_formal/formal/decision_risk.lean)

From the repository root, use the pinned Python development environment with
the pinned Lean and Lake on your path. This native test compiles all four
modules against the Lean standard library and checks their audited theorems
against the allowed axioms `propext` and `Quot.sound`. The Python tests
exercise `finite_map_value`, `finite_decision_value`, and
`finite_grouped_decision_value`. [Getting started](../../docs/guides/getting-started.md)

```sh
uv run --locked pytest -q -n 0 --no-cov tests/test_finite_map_proof.py \
  tests/test_finite_map_value.py tests/test_finite_decision_value.py \
  tests/test_finite_grouped_decision_value.py
```

To reproduce both charts and the explorer in `output/finite-map-information`
and check the tracked versions for drift, run the following commands from the
repository root. Omitting `--output-dir` on a render regenerates the tracked
files beside the scripts.

```sh
proofs=specs/finite-map-information
figures=output/finite-map-information
uv run --locked python "$proofs/render_grouped_decision.py" --output-dir "$figures"
uv run --locked python "$proofs/render_crossover_error.py" --output-dir "$figures"
uv run --locked python "$proofs/render_grouped_decision.py" --check
uv run --locked python "$proofs/render_crossover_error.py" --check
```

The [figure and browser tests](test_grouped_decision_figure.py) check the
partition values, byte-for-byte regeneration and keyboard operation across the
five partitions. The browser test uses a local Chromium executable, selectable
with `CHROME_BIN`.
