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

## Regret from a noisy report

For each output, choose its best action. On an input that can produce this
output, subtract the input's optimal loss from the loss of the chosen action.
Weight this difference by the number of tickets from that input to the
output. The sum over all input/output pairs is exactly the extra loss caused
by observing the channel output instead of its input. Every summand is
nonnegative. The same calculation gives the excess loss of any admissible
output-based decision rule.

For the quarter-flip channel, the output joint rows are `(13,7)` and
`(7,13)`. Each output's best action incurs 3 excess mistakes on the input
that prefers the opposite action. Together these account for the gap of
`6/40` between fine error `8/40` and noisy error `14/40`. Ignoring the
signal costs `20/40`. Thus revealing the noisy signal saves `3/20` per
case and revealing its input saves a further `3/20`. Run the command from
the repository root to inspect the minimizing actions and exact fractions.

```sh
uv run --locked fep-formal methods decision-value --counts '[[4,1],[1,4]]' \
  --losses '[[0,1],[1,0]]' --channel '[[3,1],[1,3]]'
```

The Python function accepts the same three matrices. Their rows index
observations, true classes, and observations, respectively. Columns index
true classes, available actions, and reported outputs.
[Channel result fields and a second relay](../../docs/reference/python/methods.md#observing-a-noisy-signal)

```python
from fractions import Fraction
from fep_formal.methods import finite_channel_decision_value

result = finite_channel_decision_value(
    [[4, 1], [1, 4]], [[0, 1], [1, 0]], [[3, 1], [1, 3]]
)
assert result.output_counts == ((13, 7), (7, 13))
assert result.channel_risk == Fraction(7, 20)
assert result.channel_gain == result.refinement_gain == Fraction(3, 20)
```

## When can we recover the input?

A fair coin can preserve one decision perfectly well. Suppose the two input
rows have action losses `(1,4)` and `(2,4)`. Taking the first action already
minimizes both rows. Revealing an independent coin leaves the minimum total
loss at 3 for the two original rows. Yet either input could have produced
either output, so a decoder cannot infer which input occurred.

Now let the decision problem range over **all costs on the input labels
themselves**, including unit loss for guessing the wrong input. On a
nonempty finite list of input labels with decidable equality, a channel
preserves every such optimum exactly when each reachable output comes from
at most one distinct input label. The decoder returns its unique supported
input. Unreachable outputs can be assigned the first listed input. If two
distinct inputs can produce the same output, guessing the input label already
witnesses strict loss. Equality for one fixed hidden-class task only requires
a shared minimizing action on each output's support.

## Repeated relays

For an identical chain of independent binary relays, let `a` count the keep
tickets and `b` the flip tickets on each hop. Start at depth zero with
`K = 1` preserving sequence and `F = 0` inverting sequences. One additional
hop produces `K′ = Ka + Fb` and `F′ = Kb + Fa`. Two inversions restore the
original label. After `n` hops these counts sum to `(a+b)^n` and their
signed difference is `(a−b)^n`.

Two successive quarter-flip channels disagree with the original label when
exactly one channel flips it. Six of the sixteen ticket pairs do this. The
error after one relay is 14/40 and after two it is 68/160, or 17/40.
The third relay raises the error to `37/80`. For any rational single-hop
flip probability `p`, the four-to-one example's optimal error at depth `n`
is `1/2 − (3/10)|1−2p|^n`. This includes the identity experiment at depth
zero. If every hop certainly flips, the optimal action reverses the reported
label at odd depths and follows it at even depths.

Download the relay explorer and open it locally to inspect the effective
crossover, optimal error, and cost of always following the last label for
flip rates from zero to one in eighths and depths from zero to six. The
chart compares the curves directly.
[Relay chart](relay-risk.svg) · [Offline relay explorer](relay-risk.html)

## From counts to an empirical distribution

Index each observation and each true class by a separate finite slot. Let
`N > 0` be the total count. Give slot pair `(o,c)` the rational weight
`w(o,c)/N`. These weights are nonnegative and sum to one, including when
some entries or whole rows have zero count. For a policy choosing `a(o)`,
its expected loss under this empirical distribution is the sum of
`w(o,c) L(c,a(o))/N` over all pairs. Consequently the policy that minimizes
each row's count loss also minimizes rational expected loss over the same
admissible actions. Passing the table through a rational channel multiplies
its mass by the ticket denominator. Renormalizing the output table preserves
every fixed action's expected loss, and its best output-dependent action
has expected loss at least as large as the fine optimum. These statements
use the supplied counts. A population-risk guarantee would require additional
sampling assumptions.

## Choosing between two sensors

Suppose two independent fair bits describe the truth. One sensor reports the
first bit and the other reports the second. The decision maker guesses both,
paying a cost of `a` for an incorrect first bit and `b` for an incorrect
second bit. The optimal four-case loss totals are `2b` and `2a`. For
weights summing to one the risks cross at ¼ when the two bits have equal
cost. Giving all the weight to either bit reverses the ranking. Even allowing
randomization, neither sensor's output can reproduce the other sensor's
conditional law for all four input pairs. [Sensor comparison](sensor-tradeoff.svg)

## Proofs and executable checks

| Lean module | Results to inspect |
| --- | --- |
| [FiniteMAP.lean](FiniteMAP.lean) | `FEP.FiniteMAP` defines row losses and proves policy optimality, the common-action erasure criterion, and the identity between zero–one loss reduction and MAP success gain. |
| [GroupedDecision.lean](GroupedDecision.lean) | `FEP.GroupedDecision` proves pooling preserves mass and fixed losses, orders fine, grouped and erased risks, and characterizes both equalities. `gains_telescope` proves the two gains add. |
| [RandomizedDecision.lean](RandomizedDecision.lean) | `FEP.FiniteMAP.channelCost_rowLoss` relates weighted risks to the output count table. `fineLoss_eq_channelLoss_iff` gives the equality criterion, and `BinaryFourToOne.optimalLoss` proves the crossover formula. |
| [ChannelComposition.lean](ChannelComposition.lean) | `FiniteChannel.compose_row_sum` proves the product denominator, `channelCost_compose` identifies the final losses, and `sequential_loss_bounds` orders the risks before and after each relay. |
| [ChannelRegret.lean](ChannelRegret.lean) | `policyLoss_eq_fine_add_regret` decomposes the loss of any output rule into the scaled fine optimum and weighted regret. `optimalLossGap_eq_totalRegret` specializes this to the best rule. |
| [RecoverableChannel.lean](RecoverableChannel.lean) | `separates_iff_decode` constructs the decoder and `preserves_all_iff_separates` characterizes risk preservation for all input-label decision problems. |
| [RepeatedChannel.lean](RepeatedChannel.lean) | `RepeatedChannel.iterate_eq_symmetric` identifies the effective channel at every depth. `ticketContrast` tracks parity and `advantageOverChance` gives the exact risk curve. |
| [EmpiricalRisk.lean](EmpiricalRisk.lean) | `atomWeights_sum_one` normalizes the joint table. `expectedRisk_eq_countRisk` identifies rational expectation with count loss divided by total mass, and `optimal_expectedRisk_le_policy` proves rowwise optimality on that distribution. |
| [ComplementarySensors.lean](ComplementarySensors.lean) | `optimalLosses` gives both sensor risks at all integer weights, `ranking_reverses` supplies the opposite loss rankings, and `noPostprocessing` rules out a rational channel between these sensors in either direction. |

The count identities allow empty or zero-mass blocks; probability and expected
loss use positive total mass. The two-class example and pooling rules also
appear in the manuscript. Translating these count proofs to the repository's
measure-theoretic decision kernels is a separate proof obligation.
[Finite decision manuscript](../../docs/manuscript/04g_finite_active_inference_kernel.md) · [Mathematical positioning supplement](../../docs/manuscript/08b_mathematical_positioning_supplement.md) · [Decision-risk foundation](../../src/fep_formal/formal/decision_risk.lean)

From the repository root, use the pinned Python development environment with
the pinned Lean and Lake on your path. The native test compiles the modules
in import order with warnings treated as errors and checks each listed
theorem's reported axioms. The integer proofs use at most `propext` and
`Quot.sound`. Nine rational-arithmetic results in `EmpiricalRisk` also permit
`Classical.choice` through Lean's standard rational-number library. The Python tests
exercise classification and loss-matrix risk with exact, grouped, and noisy
observations. [Getting started](../../docs/guides/getting-started.md)

```sh
uv run --locked pytest -q -n 0 --no-cov tests/test_finite_map_proof.py \
  tests/test_finite_map_value.py tests/test_finite_decision_value.py \
  tests/test_finite_grouped_decision_value.py tests/test_finite_channel_decision_value.py
```

To reproduce the four charts and both explorers in `output/finite-map-information`
and check the tracked versions for drift, run the following commands from the
repository root. Omitting `--output-dir` on a render regenerates the tracked
files beside the scripts.

```sh
proofs=specs/finite-map-information
figures=output/finite-map-information
uv run --locked python "$proofs/render_grouped_decision.py" --output-dir "$figures"
uv run --locked python "$proofs/render_crossover_error.py" --output-dir "$figures"
uv run --locked python "$proofs/render_relay_risk.py" --output-dir "$figures"
uv run --locked python "$proofs/render_sensor_tradeoff.py" --output-dir "$figures"
uv run --locked python "$proofs/render_grouped_decision.py" --check
uv run --locked python "$proofs/render_crossover_error.py" --check
uv run --locked python "$proofs/render_relay_risk.py" --check
uv run --locked python "$proofs/render_sensor_tradeoff.py" --check
```

The figure tests compare regenerated files byte for byte and exercise keyboard
operation in a local Chromium executable selected with `CHROME_BIN`. The
relay tests also enumerate independent flip sequences to check every displayed
risk. [Grouped explorer tests](test_grouped_decision_figure.py) · [Relay explorer tests](test_relay_risk.py)
