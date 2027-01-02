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

### The empirical prior in Mathlib

The parameter is the pair of observation and truth slots. A weighted sum of
Dirac measures assigns it mass `w(o,c)/N`. The observation kernel reveals
the first coordinate. A deterministic decision kernel then applies the
chosen rule. This construction only divides by the positive total count,
so it assigns the right weight to every empty row and truth column.

The finite-law module constructs the normalized real mass on these slots
and identifies its expected loss with the rational count calculation.
Its compilation requires only the finite probability foundation.
[Empirical law and finite expectation](MathlibEmpiricalLaw.lean)

`MathlibDecisionRisk.lean` identifies Mathlib's `avgRisk` for such a rule
with the empirical rational expectation embedded in the extended
nonnegative reals. The rowwise rule minimizes that risk among deterministic
rules taking values in the supplied nonempty list of actions. The file also
specializes the foundation's Bayes-risk inequality to further Markov
postprocessing of the observation.

For example, let the input rows have class counts `(3,1,0)`, `(1,3,0)`,
`(1,1,0)`, and `(0,0,0)` for truths A, B, and C. Actions A and B cost one
when they miss the truth. Always reporting A gives row losses 1, 3, 1, 0.
Reporting A, B, A, A gives 1, 1, 1, 0. The average risks are **5/10**
and **3/10**. Changing either of the last two actions preserves the total.
One row incurs a single error under either action. The empty row incurs
zero under both. [Loss of each rule on all ten cases](empirical-risk.svg)

`MathlibBayesRisk.lean` asks what happens when the decision kernel can
randomize. Here the action type is finite with measurable singletons
and the nonempty action list contains every action. Each randomized
decision averages the available losses at a row. Its average is bounded
below by the minimum, which a deterministic decision attains. The
declarations identify Mathlib's `bayesRisk` with the optimal row loss
divided by `N`. When the experiment always reports the single unit value,
they identify it with the best fixed loss divided by `N`. For the table
above, `FourByThree.worked_bayesRisks` gives 3/10 with the row and 1/2
after erasure.
[Deterministic risks](MathlibDecisionRisk.lean) · [Bayes risks](MathlibBayesRisk.lean)

Alternatively, draw the truth first. Its prior is the vector of column
totals divided by ten, or `(1/2, 1/2, 0)`. Given A, the four observation
probabilities are `(3,1,1,0)/5`. Given B, they are `(1,3,1,0)/5`.
For C one can choose any probability vector, even one concentrated on the
empty fourth row. Multiplication by C's zero prior makes its contribution
to every joint atom zero. Summing over observations and truths recovers
the same expected loss for any randomized rule and hence the same Bayes
risk. The Lean theorem allows extended nonnegative losses measurable in the
action at each truth. [Class-conditional proof](MathlibClassConditional.lean) · [Two completions of the empty column](class-conditional.svg)

## Two readings of the same truth

A fair hidden bit produces two readings. Each either reveals the bit or
goes blank. Both have marginal blank probability `e`, and the joint law
of the blank indicators is the same at both truths. Seeing any unblanked
bit suffices for a correct decision. If both go blank the observations
leave the prior unchanged, so the optimal pair error is `b/2`, where
`b` is their joint blank probability.

| Pattern of blanks with `e = 1/2` | Both blank | Pair error |
| --- | ---: | ---: |
| Exactly one reading goes blank | 0 | 0 |
| Independent given the truth | 1/4 | 1/8 |
| The second reading copies the first | 1/2 | 1/4 |

The four mask probabilities are `b, e−b, e−b, 1−2e+b`. These are
nonnegative exactly when `max(0,2e−1) ≤ b ≤ e`. Thus marginal performance
alone permits an interval of pair errors. The Lean ticket theorem
constructs every feasible integer table and computes the optimal error
from all nine ordered report pairs. Open the explorer locally to vary
the overlap, inspect the four probabilities and compare with the independent
case. [Offline coupling explorer](erasure-coupling.html) · [Coupling proof](ErasureCoupling.lean) · [Independent and copied readings](repeated-erasure.svg)

For general Markov observations, take a product kernel conditional on the
same truth. Projecting onto one reading recovers its original kernel, so
a decision maker with both readings can attain at least the performance
of one. A second copy of the realized reading preserves Bayes risk exactly.
The native half-erasure example also allows any observation law at a
third truth with zero prior probability. [Mathlib repeated-observation proof](MathlibRepeatedObservation.lean)

### When blanks carry evidence

Begin with prior probabilities 4/5 for bit 0 and 1/5 for bit 1. A sensor
goes blank with probability 1/4 at bit 0 and 3/4 at bit 1. At each
measurement a nonblank reading reveals the truth. After `n` conditionally independent
readings that all went blank, the two posterior weights are proportional to
`4 × 1ⁿ` and `3ⁿ`. With unit mistake costs the best report switches to 1
on the second blank. The final column averages over **all** possible
histories, including those in which the truth was revealed.

| Number of readings | Probability of bit 1 given all blanks | Best report given all blanks | Minimum expected loss |
| ---: | ---: | ---: | ---: |
| 0 | 1/5 | 0 | 1/5 |
| 1 | 3/7 | 0 | 3/20 |
| 2 | 9/13 | 1 | 1/20 |
| 3 | 27/31 | 1 | 1/80 |

More generally, let πₜ be the prior weight of truth `t`, let `cₜ` be the loss
for misreporting it, and let `eᵢₜ` be its conditional erasure probability on
reading `i`. For a probability prior, the minimum expected loss is
`min(π₀ c₀ ∏ᵢ eᵢ₀, π₁ c₁ ∏ᵢ eᵢ₁)`. This includes different instruments at
different times. For a fair bit, unit costs and a shared erasure rate `e`,
the result is `eⁿ/2`. With zero readings the empty product is one. Retaining
any positive number of copies of a single reading gives error `e/2`.
The explorer varies the prior, loss, conditional erasure rates and horizon.
[Offline blank-reading explorer](blank-readings.html) · [Ordered-history count proof](ReadingSchedule.lean) · [Native finite-horizon theorem](MathlibReadingHorizon.lean) · [Fresh and copied histories](erasure-horizon.svg)

### When is another reading worth buying?

Keep the same prior and conditionally independent sensor. Charge 1/12 per
purchase, with at most two purchases and unit cost for a mistake. A reveal
permits an immediate correct report. After a blank the decision maker can
stop or buy the next offer. Only a blank at the first purchase can trigger
a second one, an event of probability `(4/5)(1/4) + (1/5)(3/4) = 7/20`.

| Policy | Expected purchases | Mistake risk | Total expected loss |
| --- | ---: | ---: | ---: |
| Report immediately | 0 | 1/5 | 1/5 |
| Buy once, then report | 1 | 3/20 | 7/30 |
| Buy again only after a blank | 27/20 | 1/20 | **13/80** |
| Pay for two readings on every path | 2 | 1/20 | 13/60 |

With one opportunity the price exceeds the error saving of 1/20. With two
opportunities the error saving is 3/20, and the expected fee is
`(27/20)(1/12) = 9/80`. Buying the first reading is strictly optimal.
At price 1/9 that two-purchase rule ties the immediate report.

For the general recursion let `w₀,w₁` be the unnormalized truth weights
after the blanks so far. A wrong report at truth `t` costs `cₜ`. Stopping
costs `min(w₀c₀,w₁c₁)`. An offer with price `p` and conditional blank
rates `e₀,e₁` costs `p(w₀+w₁) + V(next, w₀e₀, w₁e₁)`. Both reveal
branches can stop at zero additional loss. At each step take the smaller
of these two amounts. At the horizon only the stop value is available.
The Lean proof allows the prices and sensor to change at each step,
bounds the cost of every deterministic branching policy, and constructs
one attaining the bound. Nonnegative fees justify stopping after a reveal.

For a fair bit, a common blank probability of 1/2, mistake cost `u` and
price `k`, buying after a blank is strictly better when an offer remains
and `4k < u`.
At `4k = u` buying and reporting tie. At higher prices the optimal policy
reports immediately. In the cheaper regime the expected total loss with a
cap of `n` is `2k(1−2⁻ⁿ) + u/2ⁿ⁺¹`. The first term prices the expected
purchases and the second pays for the remaining mistakes. At price 1/8,
unit mistake cost and cap three, these terms sum to `7/32 + 1/16 = 9/32`.

For a fixed price and one repeated sensor, each possible blank cutoff
has a cost of the form `mistake risk + price × expected purchases`. The
explorer plots these lines and their lower envelope, including ties,
unreachable blanks, and horizon zero. [Offline price explorer](paid-readings.html) · [Paid-reading proof](PaidReading.lean) · [Worked stopping figure](paid-observation-stopping.svg)

## Choosing between two sensors

Suppose two independent fair bits describe the truth. One sensor reports the
first bit and the other reports the second. The decision maker guesses both,
paying a cost of `a` for an incorrect first bit and `b` for an incorrect
second bit. The optimal four-case loss totals are `2b` and `2a`. For
weights summing to one the risks cross at ¼ when the two bits have equal
cost. Giving all the weight to either bit reverses the ranking. Even allowing
randomization, neither sensor's output can reproduce the other sensor's
conditional law for all four input pairs. [Sensor comparison](sensor-tradeoff.svg)

### Can a source sensor simulate a target?

A postprocessor draws a target output using only the reported source
output. If its composition with the source reproduces the target's
conditional law at every input, any decision available after the target can
also be made after the source. Thus every finite decision problem with
nonnegative integer costs has optimal normalized loss at the source at
most its loss at the target. Composing witnesses gives a witness for the
whole chain. Witnesses in both directions give equal optimal losses.

For an asymmetric example, the following ticket tables each have one
denominator common to their own rows. The source's three outputs index the
three rows of the postprocessor. The target's two rows refer to the same
inputs as the source.

```sh
uv run --locked fep-formal methods check-garbling \
  --source '[[3,1,0],[0,2,2]]' --target '[[14,10],[4,20]]' \
  --postprocessor '[[2,1],[1,2],[0,3]]'
```

Each simulated input row has 4 × 3 = 12 ticket pairs. The result is
`[[7,5],[2,10]]/12`, exactly the target `[[14,10],[4,20]]/24`, so
`matches` is true. Changing the first postprocessor row to `[1,2]` gives
`[[4,8],[2,10]]/12`. The returned `first_mismatch` identifies input 0,
output 0, with target probability 7/12 and simulated probability 1/3.
This failure rules out the modified candidate. The original candidate
still witnesses the same source-to-target simulation.
[Witness chart](channel-witness.svg) · [Offline ticket explorer](channel-witness.html) ·
[Python checker](../../docs/reference/python/methods.md#checking-a-proposed-channel-postprocessor)

The same witness has a measure-theoretic interpretation. Number all inputs
and outputs consecutively, and divide each ticket count by its matrix's row
sum. These probabilities define a native Markov kernel on the finite slots.
Normalizing the composed counts gives the same kernel as composing the
normalized source and postprocessor. In the example this is precisely the
equality between the denominator-12 and denominator-24 matrices. The native
comparison declaration applies Mathlib's Bayes-risk inequality for every
prior measure on the inputs and every extended nonnegative loss on a
measurable action space. The action space may be infinite.
[Ticket experiments in Mathlib](MathlibChannelComparison.lean)

### Finding a simulator or proving it impossible

With only a source and a target, use `find-garbling` to search over all
stochastic postprocessors. For the rectangular example above, the returned
matrix can be replayed with `check-garbling`. Multiple postprocessors can
induce the same target. In the opposite extreme, let the source output a
fair coin for either hidden bit and let the target reveal the bit exactly.

```sh
uv run --locked fep-formal methods find-garbling \
  --source '[[1,1],[1,1]]' --target '[[1,0],[0,1]]'
```

The returned payoff table awards one point for a correct report and zero
for an error. Give the two hidden bits equal prior probability. The target
earns 1 by reporting its output. After either source output the hidden bit
is still fair, so even its best reporting rule earns only 1/2. If the source
could simulate this target, it could also earn 1. This strict payoff gap
therefore rules out every postprocessor. The Python checker can replay the
payoff certificate directly on the original matrices. Reaching a configured
pivot limit leaves the question undecided.
[Search API, payoff formulas and limits](../../docs/reference/python/methods.md#finding-a-postprocessor-or-a-separating-decision-problem)

### When does a binary symmetric witness exist?

A binary symmetric sensor with crossover probability `p` flips either
input with the same probability. Reversing both output labels changes
`p` to `1−p` without changing the information. Define its effective
crossover to be `min(p,1−p)`. For rational crossovers with positive ticket
denominators, a source can simulate a target **exactly when the source's
effective crossover is at most the target's**. The necessity holds for any
binary rational postprocessor. For crossovers already in `[0,1/2]`, a
symmetric postprocessor supplies a witness whenever the inequality holds.

In particular a quarter-flip source followed by another quarter-flip
gives three-eighths crossover. The criterion rules out every reverse
witness. A fair source produces precisely the fair target within this
family, while a perfectly inverted source can recover the input with a
deterministic label swap. [Binary comparison theorem and witnesses](BinaryChannelOrder.lean)

To see every target that the three-eighths-flip source can simulate, plot
the probability of reporting 1 at each of the two inputs as a point
`(u,v)`. A randomized postprocessor chooses its reporting probabilities
`q₀,q₁` in the unit square. The resulting pair is
`((5q₀+3q₁)/8, (3q₀+5q₁)/8)`, so the four deterministic rules form the
corners of a parallelogram containing all simulations. Its largest
`v−u` is 1/4. The quarter-flip target has `v−u = 1/2`, outside that
region. Under a fair prior the accuracy of reporting the output bit is
`(1−u+v)/2`, giving the target's 3/4 and the source bound of 5/8.
[Achievable binary channels and the separating line](channel-region.svg)

### How close can an imperfect simulation get?

For each hidden input, measure the total variation distance between the
simulated output law and the target law. The **directed deficiency** is
the smallest achievable worst-input distance. The Python solver returns
both a postprocessor attaining an upper bound and a payoff table certifying
a lower bound. When they coincide, the optimum follows from arithmetic on
the input matrices. The verifier can replay these bounds separately.

```sh
uv run --locked fep-formal methods channel-deficiency \
  --source '[[5,3],[3,5]]' --target '[[3,1],[1,3]]'
```

Keeping the source report gives row distances of 1/8. For the fair-bit
correct-guess payoff, the target scores 3/4 and the best source scores
5/8, so 1/8 is also a lower bound. In the reverse direction a quarter-flip
relay simulates the target exactly. In general, if a simulator has worst
row distance at most ε, the source Bayes risk is at most the target Bayes
risk plus ε for any probability prior and loss in [0,1] measurable in the
action. The native theorem also gives the sharper bound obtained by
averaging the simulator's row distances under the chosen prior.
[Deficiency curve](directed-deficiency.svg) · [Risk bound and sharp example](MathlibApproximateSimulation.lean) · [Certificate API](../../docs/reference/python/methods.md#how-closely-can-one-channel-simulate-another)

### Replay a serialized certificate in Lean

Take a blind source with two equiprobable outputs at either truth. The
target instead has conditional report probabilities `(3,1,0)/4` and
`(0,1,3)/4`. The supplied postprocessor produces their midpoint
`(3,2,3)/8` at both inputs, at total variation distance 3/8 from each
target row. For a fair truth, the supplied payoff matrix rewards reports
0 and 1 at truth 0 and report 2 at truth 1. The target earns 7/8, while
the blind source can earn at most 1/2. The resulting lower bound of 3/8
equals the simulator's upper bound. [Certificate JSON](rectangular-deficiency.json) · [Certificate diagram](rectangular-certificate.svg)

From the repository root with the pinned native workspace prepared, run:

```sh
proofs=specs/finite-map-information
uv run --locked python "$proofs/replay_deficiency.py" "$proofs/rectangular-deficiency.json"
```

The versioned JSON document carries both channels, the postprocessor,
payoffs and reduced fraction. The Python loader validates it and rechecks
both bounds. During compilation, Lean's JSON parser separately reads the
original UTF-8 bytes and checks that the document describes the typed
matrices, payoff and fraction. The Lean kernel then checks row sums and
rational arithmetic. `FEP.SerializedDeficiency.attained` proves that the
supplied postprocessor attains 3/8. `FEP.SerializedDeficiency.verified`
proves **3/8 is the least worst-input error over all real stochastic
postprocessors** for those two channels. Add `--emit-lean PATH.lean` to
retain the checked source, including the embedded document. Use the
following command to produce a new certificate in the same format.

```sh
uv run --locked fep-formal methods channel-deficiency --source '[[1,1],[1,1]]' \
  --target '[[3,1,0],[0,1,3]]' --certificate > /tmp/rectangular-deficiency.json
uv run --locked python specs/finite-map-information/replay_deficiency.py /tmp/rectangular-deficiency.json
```

Two distinct simulators may certify the same optimum. For example, making
both postprocessor rows `[3,2,3]` produces exactly the same simulated
channel for this blind source. A scaled ticket encoding of any channel is
also valid. The certificate proves a statement about the matrices
contained in the document. [Lean verifier](MathlibDeficiencyCertificate.lean) · [Replay command](replay_deficiency.py)

### What can a stopped search certify?

Three truths produce source rows `[1,1]`, `[0,2]`, and `[2,0]`. The
three-report target reveals the truth. After 12 simplex pivots the solver
returns the ticket simulator `[[2,0,1],[0,1,2]]`. Each simulated row puts
1/3 on the correct target outcome, giving worst-row error 2/3. The payoff
`[[2,0,0],[0,0,0],[0,1,1]]` has unnormalized target score 3, best
source score 2 and total row range 3. Its lower bound is `(3−2)/3 = 1/3`.
An interval replay checks the two witnesses separately. A strict gap
leaves room for a better simulator and a stronger payoff.

| Pivot budget | Certified lower bound | Attained upper bound |
| ---: | ---: | ---: |
| 0 | 0 | 1 |
| 12 | 1/3 | 2/3 |
| 15 | 1/2 | 1/2 |

The exact answer also has a short derivation. If worst-row error is at most
`d`, the source's two output rules must each assign at least `1−d` to the
distinct target labels forced by the two pure source rows. Each rule can
then assign at most `d` to the remaining label. The mixed source row needs
at least `1−d` on that label, so `d ≥ 1/2`. Rules `[1,0,1]/2` and
`[1,1,0]/2` attain equality. More generally, real stochastic matrices form a compact
set, and worst-row error is continuous. An optimal postprocessor exists
for every pair of these channels, even when the search stops with separate
bounds. The 12-pivot archive certifies the wider
interval on its own. [Existence proof](MathlibDeficiencyMinimum.lean) · [Saved interval](rectangular-deficiency-interval.json) · [Interval figure](partial-deficiency.svg) · [CLI export and replay](../../docs/reference/cli-reference.md#save-bounds-under-a-pivot-budget)

### How do approximation errors compose?

A simulator from P to Q with worst-row total variation at most u followed
by one from Q to R with bound v gives a simulator from P to R with bound
min(1, u + v). Postprocessing contracts each first-stage error. The triangle
inequality then adds the second-stage error. The intermediate ticket tables
may use different denominators when they define the same normalized kernel.
The [real-kernel proofs](MathlibDeficiencyMinimum.lean) also establish the
triangle inequality for optimal deficiency and its symmetric maximum. Zero
symmetric distance means that both experiments can simulate one another.

The lower endpoints of two interval certificates do not compose. Consider
a hidden pair of bits. Let P and R reveal the first bit and Q the second.
Each adjacent deficiency is 1/2. The experiments at the endpoints agree
exactly, so their deficiency is zero. Use a separate endpoint payoff witness
for a positive lower bound.

### Is there always a sharp payoff?

Yes, for real finite experiments. The [duality proof](MathlibDeficiencyDuality.lean)
pairs the simulator with a probability prior and a nonnegative payoff table
bounded by that prior in each row. Sion’s theorem gives a saddle point for
the resulting compact affine game. Against a fixed simulator the tester
can select a worst truth and the event on which the target exceeds the
simulation. This gives exactly the worst-row total variation. Optimizing
the simulator against a fixed test selects the best report at each source
signal. The maximum of the normalized payoff gap therefore equals directed
deficiency and is attained. A row-constant table has zero total range and
certifies zero.

This result quantifies over real matrices. A particular rational certificate
still needs both witnesses checked, and a stopped search can leave an open
interval.

### Which decision problem witnesses the full disadvantage?

The [finite randomization theorem](MathlibRandomization.lean) identifies
the directed deficiency of P relative to Q with the greatest excess
Bayes risk of P over Q, allowing every prior and losses in [0,1]. Mathlib's
infimum over randomized decision rules equals the sum of the minimum
prior-weighted costs at each signal. The real risks are finite before
subtraction. A maximizing decision problem can always use Q's report
alphabet as its actions. Universal risk dominance is therefore equivalent
to exact stochastic simulation.

For a blind source and a perfect bit sensor, fair-prior classification
attains the full gap of 1/2. A prior concentrated on one truth makes the
risks identical for every loss. In the three-report example, the middle
signal ties and the respective risks are 1/2 and 1/8, realizing 3/8.

### Choosing sensors after observing the group

In a finite menu, a legal policy either reports immediately or buys an
available reading and chooses a new policy for each possible signal. Each
purchase costs its price times the current total weight. Continuing with
signal y multiplies each truth weight by that signal's conditional
probability. This calculation also works on zero-probability branches.

The Bellman minimum is attained by a deterministic legal tree. The cost of
a fixed tree is linear in the starting weights, so the minimum is a finite
lower envelope, concave and positively homogeneous. For a prescribed
schedule of truthful bit-erasure readings, every real-valued tree score
times the product of the remaining ticket counts equals the corresponding
integer score. Every integer policy has such a tree. Dividing by that
product recovers the minimum in unnormalized mass units.

For two independent fair bits, a free read reveals the group. Sensor A
reveals the target in group zero for 1/8, while B reveals it in group one
for 1/4. A sensor outside its group returns a blank. With one paid read
left, choosing the matching sensor after learning the group costs 3/16.
Precommitting to A costs 5/16 and precommitting to B costs 3/8, even with
the option to stop after the free read. Raising B's price to 1/2 gives
a tie between stopping and buying in group one.

The proofs are in `FEP.ReadingHorizon.Menu`,
`FEP.ReadingHorizon.TicketMenu` and `FEP.ReadingHorizon.GroupTarget`
in `MathlibReadingHorizon.lean`.

### Can a single prior decide the order?

Yes, if the prior charges every truth and we compare every convex test of
the posterior. The [posterior-order theorem](MathlibPosteriorOrder.lean)
shows that P simulates Q exactly when the average of each convex test for
P is at least that for Q. Equivalently, a coupling of the signals makes
the coarse posterior the conditional mean of the fine posterior. The proof
uses finite Jensen in one direction and a reweighted decision problem in
the other. Unseen signals contribute zero for every fallback belief.

Splitting each bit report into two equiprobable labels preserves the whole
posterior law. By contrast, revealing different coordinates of two fair
independent bits gives equal mutual information, but neither experiment can
simulate the other. The absolute deviation of each posterior bit probability
from one half separates the two directions. Without a full-support prior,
even a blind and a perfect sensor can have identical posterior laws.

## Worked examples in companion projects

Can one reading simulate two fresh readings of the same truth? In the GNN
example, the two hidden classes have likelihood rows `(6,2,0)/8` and
`(1,3,4)/8`. Conditional independence gives nine ordered-pair
probabilities per class by multiplying entries within its own row.
The best simulator from one reading has worst-class error **19/160**.
Projection from the pair back to one reading is exact. A copied pair can
also be simulated exactly in either direction. The classification error
for the fresh pair is a different quantity, **11/128** under the supplied
fair prior.

Replay the GNN single-to-pair result from its saved nine-report certificate.
The input rows use the GNN likelihood; within each target row, entries
are ordered pairs in lexicographic order. Lean checks the simulator's
attained value as well as global optimality at 19/160.
[GNN certificate](gnn-one-to-two-deficiency.json)

```sh
uv run --locked python specs/finite-map-information/replay_deficiency.py \
  specs/finite-map-information/gnn-one-to-two-deficiency.json
```

```python
from fractions import Fraction
from fep_formal.methods import channel_deficiency, check_channel_deficiency

single = [[6, 2, 0], [1, 3, 4]]
fresh = [[a * b for a in row for b in row] for row in single]
result = channel_deficiency(single, fresh)
bounds = check_channel_deficiency(single, fresh, result.postprocessor, result.payoffs)
assert bounds.lower_bound == bounds.upper_bound == Fraction(19, 160)
assert channel_deficiency(fresh, single).distance == 0
```

On the two positive-prior truths of the ontology example the same calculation
gives a directed distance of **3/50**, while classification error falls from
3/10 to 13/50. A worst-input comparison including the impossible third
truth would require an explicit likelihood for it. Bayes risk under the
given prior is invariant to that choice.

| Question | What to reproduce |
| --- | --- |
| How does a GNN reporting channel change prediction error? | A three-outcome sensor makes 3 errors in 16 cases. Merging two outcomes raises the count to 4. A constant report gives 8. At eight fresh readings, 45 count vectors suffice to score all 6,561 ordered histories. Copying the first reading still gives error 3/16. At price 1/8 and horizon two, buy a second reading only after outcome 1. Expected purchases are 21/16 and total loss is 9/32. [GNN model, checker and policy diagram](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/tree/48fb6319df3cd3de1bb939e6bbd0865f110d0f30/examples/finite_decisions) |
| What does pooling geographic observations cost? | Four fictional gauge cells share 40 cases. With a missed flood costing four times a false alarm, expected loss rises from 13/40 with cell and reading to 22/40 with zone and reading. The GEO-specific policy certificate reproduces both losses by checking the groups and recommended actions. At a lookup price of 1/3, requesting cell identity only in Upper/high gives total expected loss 61/120. [GEO-INFER-WATER worked map](https://github.com/ActiveInferenceInstitute/GEO_INFER/blob/1899ea21978a2e7cc314c1847100878878d53d5d/docs/guides/flood-warning-zones.md) · [Policy certificate](https://github.com/ActiveInferenceInstitute/GEO_INFER/blob/1899ea21978a2e7cc314c1847100878878d53d5d/docs/guides/flood-warning-zones-certificate.json) |
| Which parts of a decision table have ontology IDs? | Join hidden truth, sensor observation, prior, likelihood, and action to the published vocabulary. The same reading label can occur in two fresh trials or in a duplicated record. With five fresh readings, 243 possible histories reduce to eleven posterior odds. The optimal error is 903/6250 for fresh readings and 3/10 for copies. With the first reading free and a second priced at 1/25, buying only after the tied first reading gives total loss 67/250. [Ontology annotation example](https://github.com/ActiveInferenceInstitute/Active_Inference_Ontology/blob/160a57d4c64cd662fcda73e7480fa6fe080cb2b1/docs/integration/finite-decision-annotations.md) |

The [public replay records](evidence/README.md) give the exact input
revisions and risk tables used for these comparisons.

## Proofs and executable checks

| Lean module | Results to inspect |
| --- | --- |
| [FiniteMAP.lean](FiniteMAP.lean) | `FEP.FiniteMAP` defines row losses and proves policy optimality, the common-action erasure criterion, and the identity between zero–one loss reduction and MAP success gain. |
| [ErasureCoupling.lean](ErasureCoupling.lean) | `attainable_iff` characterizes all joint blank counts for a fixed denominator and marginal. `pair_mistakes` and `single_mistakes` compute the minimizing losses from the joint table. |
| [PaidReading.lean](PaidReading.lean) | `value_le_score` bounds every finite branching policy. `optimal_attains` constructs a minimizing policy. `both_attain_at_tie` verifies both root choices at equal cost. |
| [ReadingSchedule.lean](ReadingSchedule.lean) | `count_total` normalizes the full ordered-history table. `report_false_after_blanks_iff` identifies when 0 is optimal after only blanks. `optimal_loss` allows different per-truth and per-reading rates and mistake costs. |
| [GroupedDecision.lean](GroupedDecision.lean) | `FEP.GroupedDecision` proves pooling preserves mass and fixed losses, orders fine, grouped and erased risks, and characterizes both equalities. `gains_telescope` proves the two gains add. |
| [RandomizedDecision.lean](RandomizedDecision.lean) | `FEP.FiniteMAP.channelCost_rowLoss` relates weighted risks to the output count table. `fineLoss_eq_channelLoss_iff` gives the equality criterion, and `BinaryFourToOne.optimalLoss` proves the crossover formula. |
| [ChannelComposition.lean](ChannelComposition.lean) | `FiniteChannel.compose_row_sum` proves the product denominator, `channelCost_compose` identifies the final losses, and `sequential_loss_bounds` orders the risks before and after each relay. |
| [ChannelRegret.lean](ChannelRegret.lean) | `policyLoss_eq_fine_add_regret` decomposes the loss of any output rule into the scaled fine optimum and weighted regret. `optimalLossGap_eq_totalRegret` specializes this to the best rule. |
| [RecoverableChannel.lean](RecoverableChannel.lean) | `separates_iff_decode` constructs the decoder and `preserves_all_iff_separates` characterizes risk preservation for all input-label decision problems. |
| [RepeatedChannel.lean](RepeatedChannel.lean) | `RepeatedChannel.iterate_eq_symmetric` identifies the effective channel at every depth. `ticketContrast` tracks parity and `advantageOverChance` gives the exact risk curve. |
| [EmpiricalRisk.lean](EmpiricalRisk.lean) | `atomWeights_sum_one` normalizes the joint table. `expectedRisk_eq_countRisk` identifies rational expectation with count loss divided by total mass, and `optimal_expectedRisk_le_policy` proves rowwise optimality on that distribution. |
| [ComplementarySensors.lean](ComplementarySensors.lean) | `optimalLosses` gives both sensor risks at all integer weights, `ranking_reverses` supplies the opposite loss rankings, and `noPostprocessing` rules out a rational channel between these sensors in either direction. |
| [ChannelComparison.lean](ChannelComparison.lean) | `postprocessing_loss_le` and `mutual_postprocessing_loss_eq` compare optimal losses after clearing the denominators. `postprocessing_trans` composes witnesses. |
| [ChannelSeparation.lean](ChannelSeparation.lean) | `postprocessing_identityPayoff_le` bounds the payoff of any simulated target by the best source reporting rule. `not_postprocessing_of_payoff_separation` proves that a strict gap certifies infeasibility. |
| [BinaryChannelOrder.lean](BinaryChannelOrder.lean) | `symmetric_witness` constructs the extra relay for an informative source after orienting its labels. `postprocessing_iff_min_crossover` decides the order for all positive binary symmetric ticket totals. |
| [MathlibEmpiricalLaw.lean](MathlibEmpiricalLaw.lean) | `jointLaw_apply` gives the real weight of an observation–truth pair. `real_expectedRisk` identifies the finite real sum with the rational expected loss. |
| [MathlibTicketKernel.lean](MathlibTicketKernel.lean) | `equivalent_finiteKernel` identifies normalized ticket representations. `finiteKernel_compose` gives exact agreement with the project's finite real kernel composition. |
| [MathlibDecisionRisk.lean](MathlibDecisionRisk.lean) | `prior_singleton` identifies each atom's mass. `avgRisk_eq_expectedRisk` compares the native integral with the rational expectation of the same rule. `FourByThree.worked_avgRisks` specializes both decisions above. |
| [MathlibBayesRisk.lean](MathlibBayesRisk.lean) | `bayesRisk_eq_rowOptimal` identifies an attained optimum over all Markov decision kernels. `bayesRisk_eq_countRisk` and `bayesRisk_erased_eq_countRisk` give the observed and erased values. |
| [MathlibClassConditional.lean](MathlibClassConditional.lean) | `classConditional_compProd` reconstructs the whole joint measure in truth-first order. `classConditional_avgRisk` and `classConditional_bayesRisk` identify the risks for every choice of law on a null column. |
| [MathlibRepeatedObservation.lean](MathlibRepeatedObservation.lean) | `forget_pair` recovers the first marginal of a conditionally independent experiment. `bayesRisk_copy_eq` treats copying one realized reading. `HalfErasure.one_risk` and `HalfErasure.two_risk` give the two native optima. |
| [MathlibReadingHorizon.lean](MathlibReadingHorizon.lean) | `Menu.optimal_attains` and `GroupTarget.adaptivity_gap` cover history-dependent purchases. `forget_last` recovers the prefix of an independent observation schedule. `fresh_common_rate` and `copied_common_rate` give the exact fair-bit risks for fresh readings at every depth and copies at positive depths. |
| [MathlibDeficiencyDuality.lean](MathlibDeficiencyDuality.lean) | `payoff_duality` gives an attained sharp lower certificate, with examples at 1/2 and 3/8. |
| [MathlibRandomization.lean](MathlibRandomization.lean) | `native_randomization_value` identifies deficiency with maximal Bayes risk disadvantage. |
| [MathlibPosteriorOrder.lean](MathlibPosteriorOrder.lean) | `posterior_comparison` relates exact simulation, the posterior coupling and convex order at one positive prior. |
| [MathlibDeficiencyMinimum.lean](MathlibDeficiencyMinimum.lean) | `deficiency_triangle` bounds simulation through an intermediate experiment. `exists_optimal_postprocessor` proves that an actual stochastic matrix attains the minimum. `interval_contains_attained_minimum` locates such an optimizer in the certified interval. |
| [MathlibDeficiencyCertificate.lean](MathlibDeficiencyCertificate.lean) | `checked_post_attains` verifies the supplied postprocessor's attained error. `optimal_of_certificate` proves an exact global minimum. `interval_post_attains` checks the upper witness and `interval_lower_le` bounds all real stochastic simulators. |
| [MathlibApproximateSimulation.lean](MathlibApproximateSimulation.lean) | `ticket_bayesRisk_le_of_rowTV` bounds native Bayes risk from a supplied simulator. `FairBit.sharp_half` proves that simulating a perfect bit with an uninformative coin has minimum worst-row distance 1/2. |
| [MathlibChannelComparison.lean](MathlibChannelComparison.lean) | `nativeKernel_compose` relates matrix multiplication to native kernel composition. `bayesRisk_le_of_postprocessing` applies a supplied ticket witness to Mathlib's decision problem. |

The count identities allow empty or zero-mass blocks. Probability and
expected loss require positive total mass.
[Finite decision manuscript](../../docs/manuscript/04g_finite_active_inference_kernel.md) · [Mathematical positioning supplement](../../docs/manuscript/08b_mathematical_positioning_supplement.md) · [Decision-risk foundation](../../src/fep_formal/formal/decision_risk.lean)

From the repository root, use the pinned Python environment and put the
pinned Lean and Lake on your path. The standard-library test builds the
finite modules into temporary storage, treats warnings as errors, and
checks their named axiom reports. Of 104 results on Lean 4.37.1, 43 avoid
`Classical.choice`, 49 integer results inherit it through well-founded
recursion, and 12 rational results have additional paths to it. The only
other permitted axioms are `propext` and `Quot.sound`.

The difference matters when comparing releases. In Lean 4.36 only the
nine rational results in `EmpiricalRisk` and three numerical results in
`PaidReading.Examples` required choice. Lean 4.37 changed the implementation
of well-founded recursion in [Init/WF.lean](https://github.com/leanprover/lean4/blob/v4.37.0/src/lean/Init/WF.lean).
For example, the arithmetic tactic `omega` can reach this implementation
through natural-number division.

The [test](../../tests/test_finite_map_proof.py) checks the full kernel
report for each result. A second [dependency check](../../tests/_support/finite_map_choice.lean.in)
traces types and bodies, excluding only the implementations of
`WellFounded.fixF` and `WellFounded.fixGraph_fixF`. Only the 12 named
rational results may still reach choice. This extra check detects new
paths even when the full axiom set stays the same. It does not make
the 49 integer proofs choice-free.

Direct natural-number cancellation and monotonicity arguments in the
common score and loss lemmas removed choice from 31 of these results.
For example, equality of two ordered sums forces equality of their
head terms by cancellation. The same reasoning then applies to the tails.
The [theorem inventory](../../docs/development/theorem-foundations.md)
also covers helper proofs and checks a two-decision controller built from
the same finite minimizer. The [stability proof](../theorem-foundations/PlanStability.lean)
uses `total_le_add_error` to sum asymmetric report errors and bound the
cost of deploying a policy selected under another cost table.

The Python tests include exact policy enumeration,
witness direction, independently scaled denominator representations, and
the first disagreement in row-major order. [Getting started](../../docs/guides/getting-started.md)

```sh
uv run --locked pytest -q -n 0 --no-cov tests/test_finite_map_proof.py \
  tests/test_finite_map_value.py tests/test_finite_decision_value.py \
  tests/test_finite_grouped_decision_value.py tests/test_finite_channel_decision_value.py \
  tests/test_channel_comparison.py tests/test_channel_feasibility.py tests/test_channel_deficiency.py \
  tests/test_channel_deficiency_certificate.py tests/test_channel_deficiency_interval.py
```

The native modules combine finite probability laws, measure-theoretic
decision risk, and compact optimization. The full checker compiles them
in temporary storage and audits their named declarations. The native acceptance suite runs the same
check. Pass `--finite` to check just the finite laws and kernels, including
five named results on normalization, expectation, equivalence and
composition. The checker accepts a matching prebuilt workspace at
`FEP_FORMAL_DIR`. [Bridge check](check_mathlib_bridge.py)

```sh
uv run --locked fep-formal setup
(cd lean && lake build +FepSketches.finite_probability:olean +Mathlib.Data.Rat.Cast.Order:olean)
uv run --locked python specs/finite-map-information/check_mathlib_bridge.py --finite
(cd lean && lake build +FepSketches.decision_risk:olean +FepSketches.finite_markov_dynamics:olean +Mathlib.MeasureTheory.MeasurableSpace.Instances:olean +Mathlib.Data.Fin.VecNotation:olean +Mathlib.Topology.Order.Compact:olean)
uv run --locked python specs/finite-map-information/check_mathlib_bridge.py
```

The chart generators also reproduce the partition, relay and witness
explorers. The erasure coupling, finite-horizon and paid-reading explorers
are standalone HTML files.
Render into an output directory, then check each tracked asset for drift.
Omitting `--output-dir` on a render writes the assets beside the script.

```sh
proofs=specs/finite-map-information
figures=output/finite-map-information
for chart in grouped_decision crossover_error relay_risk sensor_tradeoff channel_witness empirical_risk class_conditional sensor_experiments decision_certificates budgeted_decisions
do
  uv run --locked python "$proofs/render_${chart}.py" --output-dir "$figures"
  uv run --locked python "$proofs/render_${chart}.py" --check
done
```

The explorer tests reproduce the assets, check exact probabilities against
independent counts, and operate their keyboard controls in a local Chromium
browser. Set `CHROME_BIN` to the browser executable if needed.

```sh
uv run --locked pytest -q specs/finite-map-information/test_grouped_decision_figure.py \
  specs/finite-map-information/test_relay_risk.py \
  specs/finite-map-information/test_channel_witness_figure.py \
  specs/finite-map-information/test_class_conditional_figure.py \
  specs/finite-map-information/test_sensor_experiment_figures.py \
  specs/finite-map-information/test_decision_certificate_figures.py \
  specs/finite-map-information/test_budgeted_decision_figures.py \
  specs/finite-map-information/test_erasure_coupling.py
```

### Build the illustrated manuscript excerpt

[Read the illustrated excerpt (PDF)](decision-risk-excerpt.pdf). To rebuild
it from the authored chapters, run the command below from the repository
root. The builder selects the worked passages from the two chapters, renders
the figures from their tracked SVGs, and writes
`output/finite-map-information/decision-risk-excerpt.pdf`. Install the project's Pandoc and
pandoc-crossref versions, XeLaTeX with Pandoc's standard template packages
and `titlesec`, and `rsvg-convert`. Use `--output PATH.pdf` for another
destination. [Excerpt builder](render_decision_excerpt.py)

```sh
uv run --locked python specs/finite-map-information/render_decision_excerpt.py
```

With the same manuscript and figures, rendering tools, fonts, and
`SOURCE_DATE_EPOCH`, independent builds produce identical PDF bytes. The
builder defaults `SOURCE_DATE_EPOCH` to zero for the creation timestamp
and derives the PDF trailer ID from the selected text and rendered images.
Run `sha256sum` on the two output files to compare them.
