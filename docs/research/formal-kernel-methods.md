# Formal-kernel methods and validation

The maintained formal kernel turns recurring finite probability structures into
shared Lean objects instead of re-encoding them independently in topic rows.
Its purpose is not to make every formulation of the Free Energy Principle
(FEP) definitionally identical. It provides a checked common language in which
specific variational-free-energy, expected-free-energy, Bayesian-inversion,
control, temporal, causal, predictive-coding, path-thermodynamic,
information-geometric, collective, and learning claims can meet under visible
hypotheses.

The authoritative module set and dependency order live in
[`src/fep_formal/formal/manifest.py`](../../src/fep_formal/formal/manifest.py). The
files under [`src/fep_formal/formal/`](../../src/fep_formal/formal/) are canonical;
their copies under `lean/FepSketches/` are generated Lake inputs. The
[formalism coverage report](../formalism-coverage.md) is the generated declaration
inventory, not an authoring surface.

## Changing state under a feedback policy

The [two-observer derivation](../../specs/mathematical-foundations/feedback.md)
compares models with different transition and sensing errors on the same
ordered reports. The sixth [offline experiment](../../specs/mathematical-foundations/README.md#six-experiments)
shows which part of the discrepancy is still visible after filtering.
A second calculation demonstrates how a support restriction reverses a
policy ranking when an outcome is forbidden.

## Reproduce a result

Use the [theorem guide](mathematical-methods.md#find-a-mathematical-result)
to find the hypotheses. Then choose a calculation you can repeat
independently of the [interactive lab](../../specs/mathematical-foundations/README.md).
The lab rounds displayed values. The checks below use exact probabilities
or algebraic expressions. Lean uses natural logarithms, so one bit of
information equals `log 2` nats.

| Lab | Set the controls | Independent check |
| --- | --- | --- |
| Information | Blank probability 1/2, three fresh readings | Only three blanks leave the bit unknown. Their probability is 1/8. The mean information is 7/8 bit and guess error is 1/16. [Transcript argument](#information-from-an-adaptive-sequence-of-readings) |
| Decisions | Prices 1/8 and 1/4 | Each group has probability 1/2. The adaptive cost is 3/16. The better fixed menu costs 5/16. [Decision tree](#when-the-sensor-itself-is-a-decision) |
| Geometry | First mass 1/3, equal split | The Fisher sum changes from `3 + 3/2` to `3 + 3/4 + 3/4`. [Tangent calculation](#multidimensional-information-geometry) |
| Bridges | Positive reference, one row correction | The resulting entries in row order are `(10,5,8,16)/39`. The first column is short by 2/13. [Exact limiting table](support-aware-variational-methods.md#reconstruct-a-bridge-by-hand) |
| Currents | Clockwise probability 1/2, four steps | The current per edge is `(1/2 − 1/4)/3 = 1/12`. The same-rule reverse costs `log 2` nats over four steps. [Path calculation](#relaxation-and-persistent-currents) |

To reproduce a discrepancy, record the revision, controls, quantity and
units. Check the support assumptions before comparing rounded values.
For instance, a directed edge with zero reverse probability requires
extended KL for the discrete path comparison. An infinite small-time
rate in a strongly connected continuous-time chain has a different
[limiting argument](#what-finer-sampling-reveals-about-irreversibility).

## Two theorem planes

The project intentionally has two related theorem planes:

- A **topic plane** gives every stable catalog row a reviewed theorem proxy,
  a primary declaration, assumptions, non-vacuity evidence, and a semantic
  disposition. Topic bodies remain independently inspectable and compile as
  one generated aggregate.
- A **shared-kernel plane** supplies normalized carriers and laws that several
  topics can reuse. Manifested leaf composition modules are the only places
  where one stable topic namespace may establish a formal scientific relation
  with another; `composed.lean` only imports those leaves.

An import between modules is an implementation dependency, not a scientific
claim. A cross-topic relation becomes formal only when
[`config/formalism_relations.yaml`](../../config/formalism_relations.yaml) names a
qualified Lean declaration as its witness. The atlas therefore renders module
imports in a separate dependency layer rather than silently treating them as
theorem edges.

## Layered mathematical contracts

### Normalized finite probability

The probability foundation starts with a finite law whose masses are
nonnegative and sum to one. A finite kernel has the same contract in every
input row. Products, marginals, deterministic maps, joints, prediction,
posterior construction, and kernel composition preserve that normalization.

The algebra includes identity and associativity laws for kernel composition,
compatibility of prediction with composition, product-marginal recovery, and a
Bayes reconstruction equation. Posterior construction requires the observed
outcome to have positive predictive mass; the condition is a theorem argument,
not an implicit fallback for zero evidence.

This layer is deliberately finite and real-valued. It complements Mathlib's
measure-and-kernel results in the topic plane without claiming that the two
representations are interchangeable without a proved bridge.

### Finite information theory

Entropy uses the continuous zero-mass convention, while finite Kullback--Leibler
(KL) divergence uses Mathlib's nonnegative `klFun` integrand. This supports
unconditional nonnegativity and self-divergence, including laws with zero-mass
atoms. Normalization is strong enough to make zero KL separate arbitrary finite
laws, including reference laws with zero-mass atoms. Conditional KL separates
kernel rows when the input law has positive mass on every row; no positivity of
the reference rows is needed for that conclusion.

The layer relates entropy, cross-entropy, KL divergence, conditional entropy,
conditional KL divergence, and mutual information. It proves chain rules for
finite prior-kernel joints and additive laws for independent products. These
are normalized finite identities; they do not erase the distinction between a
real-valued totalization and Mathlib's extended-valued measure KL. A
logarithmic expansion needs reference support on the occupied atoms.
For disjoint Boolean point masses the totalized cross-entropy is zero,
the totalized KL is one and the native extended KL is infinite.

### When a finite channel preserves information

Suppose every occupied atom of p has positive mass under q. For a channel K,
let R be its Bayesian reverse under q. The
[decision-risk proofs](../../src/fep_formal/formal/decision_risk.lean)
identify the exact loss caused by observing only the channel output.

```text
D(p ‖ q) − D(pK ‖ qK) = Σ_y (pK)(y) D(p(·|y) ‖ q(·|y))
                      ≥ D(p ‖ (pK)R).
```

The gap is zero exactly when a single stochastic reverse recovers both laws.
Then the reference reverse itself works. Its choices on unused outputs have
no effect. For q = (1/4, 1/4, 1/2), merge the first two inputs and leave the
third distinct. The reverse splits the merged mass equally. It recovers
(1/8, 1/8, 3/4) but loses (log 2)/4 nats for (1/4, 0, 3/4), even though
both inputs give the same observations.

Drop relative support and take disjoint point masses. For the channel
with rows `(1,0)` and `(1/4,3/4)` the output KL is `log 4`, larger
than the totalized input value 1. [Evaluate both conventions](../reference/python/methods.md#compare-two-kl-conventions)
to see why the native data-processing inequality remains valid.

### Affine information projection

`FEP.VariationalDuality.constrainedKL_projection` takes a positive reference
and a feasible list of moments. It produces a unique minimizing law with
support exactly the union of feasible supports, finite multipliers on that
face and the KL Pythagorean identity for every feasible competitor.

The proof averages feasible witnesses and masks the statistics off their
combined support. It minimizes the exponential partition sum in the linear
span of centered statistics. An upper bound on the sum bounds each
coordinate above. Zero mean under the averaged law then bounds each active
coordinate below. These compact sublevels give a minimizer even for
redundant statistics. Stationarity along each row supplies its moment.

For two bits with means `1/3` and `1/4`, the uniform-reference projection is
`(1/2, 1/6, 1/4, 1/12)` in order `00, 01, 10, 11`. Repeating the first
constraint permits different multipliers for that same law. With means
`0` and `1/4`, feasibility forces `(3/4, 1/4, 0, 0)`. The original
full-support Gibbs certificate then cannot apply.

### Measure-level variational characterization of KL

`FEP.VariationalDuality.klDiv_eq_iSup_boundedTest` takes arbitrary probability
measures on a common measurable space. The supremum of the bounded-test
objectives, clipped into the nonnegative extended reals, is their native KL
divergence. Under absolute continuity, clip the log likelihood ratio to
`[−n,n]`, using `−n` at zero density. For density `r` these tests maximize
`r t + 1 − exp(t)` over the interval. The nonnegative maxima increase to the
KL integrand, so monotone convergence also covers infinite KL. When absolute
continuity fails, a test supported on a reference-null set gives arbitrarily
large values.

For finite KL, equality in the real objective means that the test tilts
the reference into the actual law. A bounded maximizer exists exactly
when the likelihood ratio is essentially bounded above and away from zero.
A point mass against a fair bit has finite value `log 2` and no bounded
maximizer. Clipping a negative objective can give a tie at zero.

### Model-derived active inference

One finite generative-model carrier owns the initial state law,
policy-conditioned transition kernels, observation likelihood, outcome
preferences, and policy prior. From that carrier, the formalization derives
state predictions, state-outcome joints, outcome predictions, positive-evidence
posteriors, and chronological open-loop rollouts.

Posterior-form variational free energy is defined from finite KL divergence and
outcome surprisal. The checked laws show that it upper-bounds surprisal, that
the exact posterior attains the bound, and that attainment uniquely identifies
that posterior even when some posterior states have zero mass. The equivalent
evidence lower bound is therefore a theorem about this explicit finite model,
not a slogan imported from prose.

Expected free energy is derived from the same predictive joint and preference
law. Its pragmatic-minus-epistemic definition and its risk-plus-ambiguity
decomposition agree for the full-support model. The one-policy result
below weakens the support hypothesis. Policy weights combine the prior with
precision-scaled expected free energy. Normalization produces a posterior
policy law, finite minimizers and maximum-a-posteriori policies exist, and a
policy-to-action map pushes that law forward to actions. An `ActionInterface`
additionally requires the action-indexed transition to recover the selected
policy transition. The resulting infer--select--act joint is normalized, has
the policy posterior as its policy marginal, factors pointwise, and has exactly
the advertised action law as its action marginal.

For one policy, let \(p\) be its predicted state law, \(L\) its likelihood,
\(q=pL\) its outcome law and \(c\) the preferences. The
[policy-selection proofs](../../src/fep_formal/formal/efe_policy_selection.lean)
only require \(c(y)>0\) when \(q(y)>0\). Under that condition,

\[
G=H(q,c)-I(X;Y)=D(q\Vert c)+\sum_x p(x)H(L_x)\ge 0.
\]

Equality holds precisely when \(q=c\) and every occupied state has a
deterministic likelihood. For a fair bit revealed on two of three outputs,
matching preferences give zero even with a noisy row on an unused state.
Making every row a fair coin raises the score to \(\log 2\).

The extended score adds ambiguity to Mathlib's outcome KL. It agrees with
the real score under the support condition. It is infinite exactly when a
predicted outcome has positive probability and zero preference. In the
revealing example, changing the preferences to \((1,0,0)\) illustrates why
the distinction matters. Lean assigns zero to the real logarithm at zero,
so the existing pragmatic cost becomes zero and the real score becomes
\(-\log 2\). The extended score supplies a separate diagnostic. The policy
weights continue to use the existing real score.

A two-policy, two-state, two-observation Boolean model makes these contracts
non-vacuous. It has uniform predictions, zero preference risk, ambiguity and
EFE equal to the uniform Boolean entropy, and a policy posterior equal to its
prior. Replacing a three-quarters prior on `true` with a one-quarter prior
changes the posterior mass of `true` from `3/4` to `1/4` at every precision,
pinning the prior factor that a normalization-only test could miss.

The original rollout theory is open-loop: it composes a chronological list of
policy-indexed transitions and predicts the terminal state and outcome laws.
A second recursion updates the predicted state law at every stage, accumulates
stage-dependent expected free energy, proves exact prefix--suffix
decomposition, and derives nonnegativity from a recursive full-support
contract. The controlled-Markov foundation first added a finite two-stage
feedback policy and a strict witness against its open-loop alternatives. The
later `FEP.PolicyTrees` foundation generalizes that seam to arbitrary finite
depth on finite belief/action/observation carriers: it defines
observation-contingent trees, proves finite Bellman minima and optimizer
existence, embeds open-loop plans, proves closed-loop weak dominance, and lifts
the maintained EFE decomposition treewise. This still does not establish
online optimality on an unrestricted belief simplex, infinite horizon, or
learning a distribution over trees.

### Decision risk at three levels of observation

For a joint table of observations and true classes, compare decisions under
one loss matrix while varying which row labels the decision maker sees.
With the exact label, minimize loss separately in each row. With a group
label, sum the class counts within each group before minimizing. With no
label, minimize once on the column totals. The gain from learning the row
is the sum of the gain from seeing its group and the gain from seeing the
row within that group.

In the [worked manuscript example](../manuscript/04g_finite_active_inference_kernel.md),
the most costly error loses six units, and deferring always costs one. Reporting A is optimal in the first row.
The second and third rows both favor reporting B. Try merging those two rows in
the [offline decision explorer](../../specs/finite-map-information/grouped-decision.html).
The decision maker can still attain the fine-label optimum. More generally,
any group whose rows admit a common minimizing action can be merged without
increasing loss, even when the rows have different counts or tied optima.

For a noisy signal, a single fine row can reach multiple outputs. To
attribute lost accuracy or increased cost, first choose a minimum-loss
action at each output. For each fine row, subtract its minimum loss from
the loss of that assigned action. Multiply by the probability of the output
given that row, sum the terms, and divide by the total count. Each term
measures the cost of acting on the signal in that row. For deterministic
grouping, the merged first and second rows of the example contribute five
and three units. The third contributes zero, accounting for the entire
eight-unit difference between grouped and fine decisions. With ties, keep
the chosen minimizing action fixed when comparing individual contributions.

In the finite [rational-channel formalism](../../specs/finite-map-information/RandomizedDecision.lean),
the channel reads the fine observation and uses the same output distribution
for every true class in that row. The fine and signal risks agree when every
output's positive-weight rows share a minimizing action. An impossible output
adds no loss.

To test whether the same channel preserves *all* finite decision problems
with costs on input labels, use the input itself as the prediction target.
With zero-one loss the fine optimum is zero. Each reachable output must come
from a single input for the output optimum to remain zero. Its decoder then
recovers the input for any other choice of costs. A fair coin independent of
the input can preserve a particular task whose rows share a best action,
even though it loses this guessing game on two equally frequent inputs.
[Finite recoverability proof](../../specs/finite-map-information/RecoverableChannel.lean)

The [crossover error figure](../../specs/finite-map-information/crossover-error.svg)
shows the minimum error obtainable with either direct or inverted decoding
for a single symmetric binary channel.
For a quarter-flip channel acting on two equally frequent rows with class
counts `(4,1)` and `(1,4)`, the optimal error is `7/20`. Relay the result
through a second independent copy of the channel, keeping only the last
output, and the error rises to `17/40`. In the [relay explorer](../../specs/finite-map-information/relay-risk.html),
compare flip probabilities of one quarter and three quarters at three relays.
Both produce error `37/80`, but only the three-quarter channel requires
inverting the final label. The [mathematical supplement](../manuscript/08b_mathematical_positioning_supplement.md)
derives the error from the probabilities of an even or odd number of flips.

### From counts to average risk for a rule

Use the empirical joint distribution of the observation and hidden class as
the prior. The experiment reports only the observation. Under a deterministic
rule, the decision kernel returns the action assigned to that observation.
The expected loss sums each observation/class atom's probability times the
loss of that action in the corresponding class. There is no need to divide
by individual row or column totals, which may be zero.

For the zero-one classification table with rows `(3,1,0)`, `(1,3,0)`,
`(1,1,0)` and `(0,0,0)`, allow reports A or B. Both constant rules incur
five errors in ten cases. Predicting A on the first row and B on the
second incurs three errors in ten. Changing the third-row decision moves
one error from one class to the other. Changing the fourth-row decision
moves no errors because the row has zero probability. These two changes
leave the same expected loss for different reasons.
[Errors by observation and decision rule](../../specs/finite-map-information/empirical-risk.svg) ·
[Worked prior and decision rules](../manuscript/04g_finite_active_inference_kernel.md)

The bridge equates Mathlib's `avgRisk` of a specified deterministic rule
with its exact rational expectation embedded in the nonnegative extended
reals. The rowwise rule minimizes this risk over deterministic policies
using the listed actions. For the separate `bayesRisk` statement, the
action type is finite, all singletons are measurable, and the nonempty
action list exhausts that type. A randomized rule takes an average of the
row's action losses, bounded below by its minimum. After complete erasure
the same argument uses the whole table. Dividing the respective minimum
loss counts by total mass gives the two Mathlib Bayes risks. On the table
above, the row-minimizing deterministic policy attains `3/10` even when
competing policies may randomize. Complete erasure raises the optimum to
`1/2`.
[Empirical joint law](../../specs/finite-map-information/MathlibEmpiricalLaw.lean) ·
[Deterministic average risk](../../specs/finite-map-information/MathlibDecisionRisk.lean) ·
[Bayes risk with randomized decisions](../../specs/finite-map-information/MathlibBayesRisk.lean)

The same table defines an experiment that first samples the hidden class.
Sum each column and divide by ten to get priors `(1/2, 1/2, 0)`.
Normalize A's and B's positive columns separately to obtain the
observation probabilities conditional on the class. C's column has no
counts to normalize. Give C any probability distribution over the four
rows, for example one concentrated on the first row or one concentrated
on the fourth. Multiplying either by C's prior restores the zero column
of the joint table. This choice specifies a full probability kernel while
preserving the risk of every randomized rule from observations to actions.
The native equivalence assumes nonnegative extended-real loss measurable
in the action for each class. The worked theorem allows any observation
law at C and yields Bayes risk `3/10` under this prior.
[Class-conditional decomposition of the ten cases](../../specs/finite-map-information/class-conditional.svg) ·
[Class-conditional Mathlib experiment](../../specs/finite-map-information/MathlibClassConditional.lean)

### A second reading of the same truth

Two reports can have the same individual likelihoods yet give different
decision risks together. Consider a sensor whose report is the correct
bit half the time and an erasure otherwise. A fair prior and zero–one
loss give risk 1/4 with one report. Drawing two readings independently
conditional on the same bit yields double erasure with probability
1/4, hence risk 1/8. Copying the first report gives double erasure
probability 1/2 and leaves risk at 1/4. If each reading erases with
probability 1/2 and the device always reveals exactly one of the two,
risk falls to zero. The joint erasure mechanism determines which answer
applies. [Paired report tables](../../specs/finite-map-information/repeated-erasure.svg) · [Native repeated-observation proofs](../../specs/finite-map-information/MathlibRepeatedObservation.lean)

### From two readings to a finite horizon

With a fair hidden bit and a fixed conditional erasure probability
`e`, an independent sequence of `n` readings leaves the truth unknown
exactly when all readings erase. Its minimum error is `e^n/2`.
Copying a single reading keeps error at `e/2` for every positive
horizon. Both models start at `1/2` before any reading. At `e = 1/2`,
three independent readings have risk `1/16` while three copies have risk
`1/4`. When the erasure rates depend on the hidden bit, the all-blank word
can change the posterior. The explorer also accepts different priors and
costs for a wrong report. [Horizon risk and count distributions](../../specs/finite-map-information/erasure-horizon.svg) · [Offline blank-reading explorer](../../specs/finite-map-information/blank-readings.html) · [Native horizon proofs](../../specs/finite-map-information/MathlibReadingHorizon.lean)

With a per-reading price, compare the expected loss of reporting now with
the price of one reading plus the expected remaining fees and mistake loss
under optimal continuation. The expectation uses the next reading's
conditional probabilities. A truthful reveal permits a correct report
immediately, so only the blank branch contributes further cost. The finite
policy proof permits a different sensor and price at each stage. With prior (4/5, 1/5), blank rates (1/4, 3/4) and
price 1/12, a single purchase followed by a report costs 7/30. The option
to buy again after a blank yields a smaller total of 13/80 and reverses the
initial decision. [Finite policy proof](../../specs/finite-map-information/PaidReading.lean) · [Price explorer](../../specs/finite-map-information/paid-readings.html)

### Checking a proposed simulation

Given a source experiment and a target experiment on the same inputs,
supply a candidate channel that maps source outputs to target outputs.
The product of the source and candidate must match the target on *every*
input. Comparing only the output distribution averaged under one prior
can hide a rowwise mismatch. The Python checker accepts nonnegative
integer weights with a common positive row sum within each matrix.

```python
from fractions import Fraction
from fep_formal.methods import check_channel_garbling

source = [[3, 1, 0], [0, 2, 2]]
target = [[14, 10], [4, 20]]
valid = [[2, 1], [1, 2], [0, 3]]
changed = [[1, 2], [1, 2], [0, 3]]
assert check_channel_garbling(source, target, valid).matches
mismatch = check_channel_garbling(source, target, changed).first_mismatch
assert mismatch is not None
assert (mismatch.input_index, mismatch.output_index) == (0, 0)
assert (mismatch.expected, mismatch.simulated) == (Fraction(7, 12), Fraction(1, 3))
```

The target has denominator 24 and the product denominator 12. Both
represent the same probabilities with the first candidate, certifying that
an observer of the source can simulate the target. The second candidate
falls short by one quarter on input zero, output zero. Finding such a
failed entry settles only that candidate. To establish impossibility, the
complementary sensor example instead gives two loss functions that rank
the experiments in opposite orders.
[Try the offline witness explorer](../../specs/finite-map-information/channel-witness.html)

To use that certificate in Mathlib, enumerate all input and output slots
once and divide each ticket count by its channel's denominator. Each
normalized row gives a Markov kernel's distribution on outputs. The
theorem `FEP.TicketExperiment.nativeKernel_compose` identifies ticket
matrix multiplication with applying the source kernel and then the
postprocessor. A matching target therefore has Bayes risk at least as
large for every prior measure on the finite inputs, measurable action
space and nonnegative extended-real loss. The same certificate works for
all these choices.
[Normalized finite ticket kernels](../../specs/finite-map-information/MathlibTicketKernel.lean) ·
[Postprocessing and Mathlib Bayes risk](../../specs/finite-map-information/MathlibChannelComparison.lean)

When the simulator is unknown, `find_channel_garbling` searches for it
with exact rational arithmetic. A feasible result supplies a ticket
matrix to replay. An infeasible result supplies a payoff table on inputs
and reports. Under a uniform input prior, reporting the target output
as observed must earn strictly more than the best source decision for
that table. The best source decision may choose its report separately
for each output. Randomly choosing among reports cannot increase this
maximum. Verify either result independently with the corresponding
checker. If an optional pivot budget expires, the feasibility question
remains open for that run.

```python
from fractions import Fraction
from fep_formal.methods import (
    check_channel_garbling,
    check_channel_separation,
    find_channel_garbling,
)

quarter = [[3, 1], [1, 3]]
three_eighths = [[5, 3], [3, 5]]
forward = find_channel_garbling(quarter, three_eighths)
assert forward.feasible and forward.postprocessor is not None
assert check_channel_garbling(quarter, three_eighths, forward.postprocessor).matches

reverse = find_channel_garbling(three_eighths, quarter)
assert not reverse.feasible and reverse.separation is not None
assert check_channel_separation(
    three_eighths, quarter, reverse.separation.payoffs
).separates
guess = check_channel_separation(three_eighths, quarter, [[1, 0], [0, 1]])
assert (guess.target_score, guess.source_bound) == (Fraction(3, 4), Fraction(5, 8))
```

For a three-eighths-flip source, the four deterministic reporting rules
give the corners of a parallelogram. Every randomized reporting rule lands
inside or on the boundary. The quarter-flip target lies outside it. The same
payoff gap rules out a simulator in Lean for arbitrary finite ticket tables.
[Geometric construction](../../specs/finite-map-information/channel-region.svg) · [Payoff certificate theorem](../../specs/finite-map-information/ChannelSeparation.lean)

For two oriented binary symmetric channels with rational crossovers
`p ≤ q ≤ 1/2` and `p < 1/2`, a relay of crossover
`(q − p) / (1 − 2p)` produces the target. For example, a quarter-flip
relay turns a quarter-flip source into a three-eighths-flip target.
No reverse relay can undo the increase in optimal classification error
from `7/20` to `17/40` on the four-to-one task. A fair source permits a
fair target only within this family. For crossover probabilities above
one half, first invert each affected output label.
[Exact oriented comparison](../../specs/finite-map-information/BinaryChannelOrder.lean)

### Measuring the best approximate simulation

For any candidate postprocessor, compare each simulated row with its
target row by total variation, then take the largest row discrepancy.
Minimizing this quantity over reporting rules gives the directed deficiency.
For binary crossovers oriented into `[0,1/2]`, going from `p` to `q`
costs exactly `max(p − q, 0)`. For example, at `p = 3/8` and `q = 1/4`,
passing the source report through unchanged gives a worst-row distance
of 1/8. The preceding correct-guess payoff gap is also 1/8. As the
payoff lies in the unit interval, a simulation closer than 1/8 could
not explain that gap. The upper and lower bounds agree. Reversing the
sensors gives distance zero via a quarter-flip relay. The general solver
`channel_deficiency` returns both certificates. The native risk theorem
for a supplied ticket simulator permits every probability prior and loss
in the unit interval measurable in the action. For a candidate payoff
table, `payoffLowerBound_le` also proves that the checker's normalized
payoff gap is a lower bound on every simulator's worst-row error.
[Directed distances in both orders](../../specs/finite-map-information/directed-deficiency.svg) · [Native risk bound](../../specs/finite-map-information/MathlibApproximateSimulation.lean) · [API with exact certificate replay](../reference/python/methods.md#how-closely-can-one-channel-simulate-another)

### From simulation to a decision problem

Let P and Q share their finite truth set. Write `R(P,ρ,L)` for the minimum
expected loss under prior ρ after observing P. A simulator from P to Q
with worst-row error ε lets us use any Q decision rule after observing
P. For losses in the unit interval, the extra expected loss is at most ε.
The [finite randomization theorem](../../specs/finite-map-information/MathlibRandomization.lean)
also gives the reverse bound. Some prior and loss attain the full gap,
using the reports of Q as actions.

```text
δ(P,Q) = max over ρ and 0 ≤ L ≤ 1 of R(P,ρ,L) − R(Q,ρ,L).
```

The order of subtraction matters. For a blind P and a perfect bit
sensor Q, classification with a fair prior gives 1/2. At a point prior
the same task gives zero. A single positive prior does suffice if we
compare **all convex functions** of the posterior. Exact simulation is
equivalent to each such function having at least as large a mean under P
as under Q. A simulator makes the Q posterior the conditional mean of
the P posterior, so this direction follows from Jensen's inequality.
The [posterior proof](../../specs/finite-map-information/MathlibPosteriorOrder.lean)
uses positivity of the prior in the converse.

[Two coordinate sensors](../reference/python/methods.md#compare-two-equally-informative-sensors)
illustrate the difference between a scalar information score and this
order. They reveal equal information and have directed distance 1/2
both ways. Going from one to the other and back gives endpoint distance
zero. [Upper bounds compose](../../specs/finite-map-information/MathlibDeficiencyMinimum.lean)
by the triangle inequality. Adding the two lower bounds would give the
false endpoint bound 1.

### When the sensor itself is a decision

Suppose two independent fair bits specify a group and a target. A free
reading reveals the group. Sensor A reveals the target in group A and
returns a blank elsewhere. Sensor B works in group B. A wrong guess
costs one. At most one paid reading remains. In either group, stopping
costs 1/2 and a matching sensor removes all prediction error.

| Menu available after the group report | Cost in group A | Cost in group B | Mean cost |
| --- | --- | --- | --- |
| Stop everywhere | 1/2 | 1/2 | 1/2 |
| A or stop | 1/8 | 1/2 | 5/16 |
| B or stop | 1/2 | 1/4 | 3/8 |
| A, B or stop | 1/8 | 1/4 | 3/16 |

The fixed menus still allow stopping. Choosing a sensor after learning
the group saves `5/16 − 3/16 = 1/8`. At a price of 1/2 for B, buying
and stopping tie in group B. The [finite-horizon proof](../../specs/finite-map-information/MathlibReadingHorizon.lean)
weights each purchase by the mass reaching its branch. An impossible
branch therefore contributes zero without dividing by a zero probability.

### Replaying a saved optimum

The rectangular example has two fair-coin source reports and three target
reports. The proposed postprocessor outputs probabilities `(3/8, 1/4, 3/8)`
at either input. Both target rows have total variation distance `3/8`
from that distribution. The unit-range payoff gives `7/8` from a target
and at most `1/2` from a source, independently forcing distance at least
`3/8`. The postprocessor and payoff together establish the positive
optimum. [Rectangular certificate](../../specs/finite-map-information/rectangular-deficiency.json) · [Visual derivation](../../specs/finite-map-information/rectangular-certificate.svg)

To reproduce the Lean check from the repository root, use the prepared
pinned workspace and run the command below. It reads the saved matrices,
normalizes their ticket counts and checks the claimed rational distance.
In the `FEP.SerializedDeficiency` namespace, `attained` identifies the
error of the proposed reporting matrix and `verified` proves it is the
least error over all real stochastic postprocessors.

```sh
uv run --locked python specs/finite-map-information/replay_deficiency.py \
  specs/finite-map-information/rectangular-deficiency.json
```

[Replay command](../../specs/finite-map-information/replay_deficiency.py) · [Rational check and optimality theorem](../../specs/finite-map-information/MathlibDeficiencyCertificate.lean)

A capped search may end with a strict interval. In the three-input identity
target example, twelve pivots find a simulator with worst-row error 2/3
and a payoff witnessing a lower bound of 1/3. The archived interval checks
both claims. Real stochastic postprocessors form a compact subset of a
finite-dimensional cube. Worst-row total variation is continuous there,
so some postprocessor attains the minimum. Its error lies inside every
certified interval.
With fifteen pivots the bounds meet at 1/2. [Interval replay and direct calculation](../../specs/finite-map-information/README.md#what-can-a-stopped-search-certify)


### Finite Markov blankets

The blanket foundation separates state partitioning from probabilistic
factorization. Its normalized static law has the form
`P(blanket) P(internal | blanket) P(external | blanket)`. From that carrier,
Lean proves the positive-mass conditional factorization and zero conditional
mutual information of internal and external states given the blanket.

A typed dynamics carrier additionally separates internal, sensory, active, and
external transition components and supplies a nontrivial finite witness. Every
transition row is proved equal to the static joint of a current-state-indexed
`nextStaticModel`; positive-mass rows therefore inherit exact conditional
factorization and zero conditional mutual information. This is a row-wise
dynamic seam, not a claim that arbitrary mixtures preserve blanket
factorization or that the law is stationary. The later
`FEP.NativeBlanket` foundation proves the missing finite-to-native seam: a
weighted-Dirac embedding preserves singleton masses, expectations, prediction,
and the static rectangle factorization; the embedded joint satisfies
Mathlib's native `CondIndepFun`; measurable endpoint coarsening preserves that
predicate; and every supplied factorized transition row inherits it. This does
not make all measure-theoretic conditional-independence formulations
definitionally identical or prove blanket existence for arbitrary dynamics.

### Multidimensional information geometry

For an interior categorical law p and zero-sum tangent v, lowering gives
the covector with entries `vᵢ/pᵢ`. Raising a fitness vector f gives
`pᵢ(fᵢ − Σⱼ pⱼ fⱼ)`. The maps invert one another on tangents and
mean-zero covectors. Adding a constant to f leaves the tangent unchanged.

Split the second atom of `(p,1−p)` into shares s and `1−s`, both positive.
The tangent `(1,−1)` becomes `(1,−s,−(1−s))`. Its last two Fisher terms
sum to `s/(1−p) + (1−s)/(1−p) = 1/(1−p)`. Its squared Euclidean length
drops by `2s(1−s)`. A deterministic decoder merges the labels. The
[rigidity theorem](../../src/fep_formal/formal/README.md#rigidity-under-probabilistic-refinement)
requires invariance under every such stochastic refinement across all
finite alphabets of size at least two. Together with continuity and
positivity on tangents, this fixes the metric up to one positive scale.

A finite score model carries a normalized outcome law, a score field in any
finite parameter dimension, and the centered-score identity. Its Fisher matrix
and bilinear metric are derived from the probability-weighted score Gram form.
The metric is symmetric and positive semidefinite without hidden regularity
assumptions.

Full support and score identifiability yield positive definiteness. Pullback
along a Jacobian preserves semidefiniteness, and an injective Jacobian preserves
positive definiteness. When the Fisher matrix is invertible, inverse-matrix
raising constructs the natural gradient and proves its defining matrix and
metric dualities, Fisher-energy identity, and uniqueness. Pullback through a
composite Jacobian also agrees exactly with successive pullback.

Two concrete families expose both sides of the nondegeneracy premise. An
interior one-parameter Bernoulli score model has Fisher entry
`1 / (p * (1 - p))`, an invertible one-by-one matrix, and natural-gradient
scaling by `p * (1 - p)`; at `p = 1/2` its scores are exactly `±2` and its
Fisher entry is four. A two-parameter model with duplicated scores has an
all-four Fisher matrix and an explicit nonzero tangent with zero score pairing
and zero Fisher norm, so identifiability fails. Positive definiteness and
invertibility are therefore witnessed hypotheses, not vacuous interfaces.

The geometric optimization module also treats the scalar Cramér–Rao
bound, natural-gradient equivariance under invertible chart changes,
mirror descent and affine Bregman projection. The scalar exponential
family module supplies a differentiable finite family with positive
support, log-partition gradient and Hessian, centered score,
Fisher–variance equality, KL–Bregman duality and mean-coordinate
injection on intervals of positive variance. These proofs concern finite
models and leave general connections, curvature and geodesic existence open.

### When does a channel preserve Fisher information?

`FEP.InformationGeometry.fisher_channel_gap` identifies the directional loss
with the mean squared error of predicting the input score from the output.
The channel may have zero entries. The conditional mean at an unused
output is set to zero.

For a finite scalar exponential family with positive base weights and a fixed
channel, [`ScalarExponentialFamily.fisher_sufficiency`](../../src/fep_formal/formal/exponential_family.lean) connects preservation
at a single parameter to three equivalent properties. The statistic is
constant on each output fiber, one reverse channel recovers every law in
the family, and every pairwise KL divergence is preserved.

A general smooth curve can behave differently. Merge the first two states of
`(1/3 + t + t², 1/3 + t − t², 1/3 − 2t)` for `|t| < 1/12`.
The Fisher energy at zero stays 18. Every fixed reverse map applied to the
merged law would be affine in `t`, so it cannot recover the quadratic terms.

### Strong-law consistency

The convergence foundation instantiates Mathlib's almost-sure real strong law
for Boolean observations without importing a topic namespace. It extends the
argument to every atom of a finite-valued process, intersects the finite family
of almost-sure events, and derives
whole-law convergence in finite `L¹` distance. On that same almost-sure event,
the empirical expectation and absolute expectation error converge for every
real observable on the finite state space.

The topic-specific transfer through fep-036's Laplace-smoothing identity lives
in `FEPComposed.fep036_smoothedRate_strongLaw`, preserving the rule that a
foundation supplies generic mathematics while a composition leaf owns
cross-topic bridges.

Integrability, pairwise independence, and identical distribution are explicit
premises for the indicator processes. These theorems are asymptotic and
almost-sure. The learning foundation separately supplies sub-Gaussian and
finite-alphabet concentration, PAC-Bayes, posterior-gap, mixture-regret, and
Bayes-factor laws under their own premises. The later empirical-risk foundation
uses the exact fep-036 Laplace estimator to prove finite-law squared-risk and
Brier-risk transfer and containment of the smoothed bad event in a supplied raw
event. Those results still do not turn the carrier into an empirical guarantee
for a particular data set, a posterior-contraction theorem, or a calibration
study.

### Weighted paths and fixed initial laws

Let R start at μ and use a kernel Kₜ at each step. For a path ω with
nonnegative site weights gₜ, the backward message includes the cost or
observation at its own site. At the last time it equals the terminal
weight. Earlier messages satisfy

```text
bₜ(x) = Σᵧ Kₜ(x,y) hₜ₊₁(y)
hₜ(x) = gₜ(x) bₜ(x)
Z = Σₓ μ(x) h₀(x) = E_R[∏ₜ gₜ(Xₜ)].
```

In the [temporal foundation](../../src/fep_formal/formal/temporal_inference.lean),
`WeightedPath.factor` multiplies each row by its denominator before
telescoping. A zero row can take any fallback distribution. For Z positive,
the initial law μh₀/Z and the new rows give mass R(ω)∏gₜ(ωₜ)/Z. Draw a
fair bit, copy it twice and require true at the end. Z is 1/2. The false
branch had positive probability, but its new probability is zero regardless
of the fallback. A zero terminal function instead gives Z equal to zero.

For finite state costs define gₜ = exp(−cₜ/τ) with τ positive, C the sum
of all costs, and Vₜ = −τ log hₜ. Keeping μ unchanged gives the controller
Q★ with transition probabilities Kₜ(x,y) hₜ₊₁(y)/bₜ(x). Every path law Q
with the same initial marginal and support contained in R satisfies

```text
E_Q C + τ D(Q ‖ R) − E_μ V₀ = τ D(Q ‖ Q★).
```

Thus the optimum is unique as a law. Controllers can disagree on
unreachable rows. With τ = 1 and terminal costs (0, log 3), a fair
transition becomes (3/4, 1/4) with value log(3/2). Under identity
dynamics a fair initial law stays fair and the expected value is
(log 3)/2. Globally normalizing the weighted paths would change μ.

### Endpoint constraints and iterative scaling

The finite Schrödinger problem prescribes both endpoint marginals. Read
the endpoints of a passive path to get a strictly positive joint law r.
For any proposed coupling γ, `Bridge.lift` assigns a path with endpoints
(i,j) mass R(ω) γ(i,j)/r(i,j). This keeps every occupied conditional
bridge and attains the lower bound D(γ ‖ r). Positive target marginals
provide an interior product witness for the affine projection. Its
minimizer has the form γ★(i,j) = u(i) r(i,j) v(j). Lifting it gives a
Markov law. For any supported competitor with the prescribed marginals,
the excess path KL is exactly the KL to that lift.

From a fair bit, use successive flip probabilities 1/6 and 1/4. The
endpoint table is ((2,1),(1,2))/6. For row masses (5,8)/13 and column
masses (8,5)/13 its minimizing coupling is ((4,1),(4,4))/13. Given two
false endpoints, the intermediate bit is true with probability 1/16 in
both laws. Alternating row and column updates converge on positive
tables. The lift preserves total variation, so convergence holds for
the entire path sequence. With a diagonal reference and unequal
positive marginals the updates can cycle. Every denominator can then be
positive even though there is no supported coupling.

### From generator edges to transition support

Let Q be a finite rate generator and P(t) = exp(tQ). A law π satisfies πQ = 0
exactly when πP(t) = π for every t ≥ 0. Likewise, detailed balance for the
generator is equivalent to detailed balance for the full semigroup. The proof
propagates the weighted identities through matrix powers and recovers the
generator identities by right differentiation at zero. Both arguments allow
zero masses in π.

At positive times, P(t)ᵢⱼ is positive exactly when a finite walk of positive
off-diagonal rates connects i to j. The empty walk covers i = j. For the
uniformization rate λ and B = Q + λI, each degree d in the exponential series
gives the bound P(t)ᵢⱼ ≥ exp(−λt) tᵈ (Bᵈ)ᵢⱼ / d!. In the directed unit cycle
0 → 1 → 2 → 0, the direct rate from 0 to 2 is zero, yet the probability is at
least exp(−4t) t²/2. At time zero the transition matrix is the identity.

See `FiniteRateGenerator.isStationary_iff_semigroup`,
`FiniteRateGenerator.isDetailedBalanced_iff_semigroup`,
`FiniteRateGenerator.transition_walk_lower_bound`,
`FiniteRateGenerator.transition_pos_iff_reachable` and
`threeCycle_semigroup_witness` in `FEP.ContinuousTimeMarkov`.

### Relative entropy dissipation on directed chains

For a finite rate generator Q, let μₜ = μ exp(tQ) and take a positive
stationary reference π. Whenever the current law is positive, write
rᵢ = μₜ(i)/πᵢ. Each positive edge contributes a nonnegative scalar remainder.

```text
−dD(μₜ ‖ π)/dt = Σ_{i≠j} πᵢ Qᵢⱼ [rᵢ log(rᵢ/rⱼ) − rᵢ + rⱼ].
```

The right derivative at zero uses a positive initial law. At all times
the KL curve is continuous, including at a point-mass start. On a strongly
connected graph every positive-time law has full support. The derivative is
zero precisely when every positive edge joins equal ratios. Under strong
connectivity that condition forces μₜ = π, so a nonstationary endpoint implies
strict decrease throughout the interval. With detailed balance, pairing the
two orientations gives the symmetric half-sum.

A directed cycle can sustain a current at the uniform stationary law even
when the derivative vanishes. Conversely, the zero generator keeps every
distribution fixed. Both examples distinguish the equality criterion from
reversibility.

See `FiniteRateGenerator.entropyProfile_hasDerivAt`,
`FiniteRateGenerator.entropyProfile_hasDerivWithinAt_zero`,
`FiniteRateGenerator.klDissipation_zero_iff`,
`FiniteRateGenerator.klDissipation_of_detailedBalance` and
`FiniteRateGenerator.entropyProfile_strictAntiOn` in
`FEP.ContinuousTimeMarkov`.

### Relaxation and persistent currents

Let K be a strictly positive transition matrix and π a positive invariant law.
Start the forward experiment at μ with positive mass on every state. For a
reverse experiment with transition R, start at the actual endpoint μₙ = μKⁿ
and read its trajectory backwards. Write Eₙ(R) for KL from the forward path
law to that aligned reverse law. The stationary adjoint has entries
K†ᵢⱼ = πⱼ Kⱼᵢ / πᵢ. Two finite identities distinguish the experiments.

```text
Eₙ(K†) = D(μ ‖ π) − D(μₙ ‖ π)
Eₙ(K)  = Eₙ(K†) + Σ_{t<n} Σᵢ μₜ(i) D(Kᵢ ‖ K†ᵢ)
```

Both costs are nonnegative. For a positive horizon, the first vanishes exactly
when μ = π. The additional cost vanishes exactly under detailed balance. At
horizon zero the two experiments always agree.

The three-state biased cycle stays in place or steps back with probability
1/4 each and steps forward with probability 1/2. At uniform stationarity its
relaxation cost is zero, yet the additional cost is n log(2)/4. Starting
instead at (1/2, 1/4, 1/4) gives two strictly positive costs after one step.
These are comparisons of finite path laws. Interpreting either cost as
physical heat would require further assumptions.

The proofs in `FEP.PathThermodynamics` are
`entropyProduction_markov_adjoint_KL_drop`,
`entropyProduction_markov_adjoint_split`,
`entropyProduction_markov_costs_nonneg`,
`entropyProduction_markov_adjoint_zero_iff`,
`entropyProduction_markov_eq_adjoint_iff` and
`biasedCycle_transient_costs_pos`.

### What finer sampling reveals about irreversibility

Sample an irreducible finite generator Q every h > 0. Start the chain at a
positive law μ and use the same transition matrix in reverse, initialized
at the actual endpoint. Write E(h) for the resulting one-step path KL.
When every positive jump has a positive reverse rate, the limiting rate is

```text
lim_{h↓0} E(h)/h = Σ_{Qᵢⱼ>0} μᵢ Qᵢⱼ log[(μᵢ Qᵢⱼ)/(μⱼ Qⱼᵢ)].
```

Relative to a positive stationary law π, this equals the initial KL loss
rate plus the same flux sum with π replacing μ inside the logarithm.
Pairs that have no direct jump in either direction give no limiting term.
Their transition probabilities are at most quadratic for small h. A positive
walk bounds the logarithm using a fixed power of h.

If a positive edge has no reverse rate, the normalized KL diverges to +∞.
A single nonnegative path contribution suffices to prove this even though
every positive-time sample has finite KL. For a chain starting at π, n equal
steps over a fixed interval T > 0 have limiting total T times the finite
rate or diverge in the one-way case.

A stationary reversible two-state chain gives zero. The biased cycle with
generator K − I gives log(2)/4 per time unit. The directed unit cycle diverges.
These statements concern limits of finite sampling experiments.

See `FEPComposed.sampledProduction_tendsto_fluxRate`,
`FEPComposed.fluxRate_eq_loss_add_excess`,
`FEPComposed.sampledProduction_tendsto_atTop`,
`FEPComposed.stationaryGridProduction_tendsto` and
`FEPComposed.stationaryGridProduction_tendsto_atTop`.

### Information from an adaptive sequence of readings

The [policy-tree kernel](../../src/fep_formal/formal/policy_tree.lean)
follows a fixed latent state through an observation-contingent tree.
At each node the chosen channel produces a fresh reading conditional on
that state. The child belief is the posterior for that reading. Each
stage score contributes its value times the probability of reaching its
history. Different fallback beliefs on unreachable histories give the
same sum.

The [information budget](../../src/fep_formal/formal/efe_policy_selection.lean)
identifies the sum of the conditional information gains with the mutual
information between the latent state and the complete transcript. It equals
the prior entropy minus the mean posterior entropy at the leaves. It reaches
the prior entropy exactly when every positive-probability leaf identifies
one state. Under relative preference support at reachable histories,
the cumulative expected free energy is the expected sum of the negative
log preferences along the transcript minus this information gain.

Two exact reads of a fair bit earn one bit of information in total. A second
read after either first result earns zero. With uniform preferences, updated
cumulative EFE is log 2 in nats. Reusing the unchanged belief instead credits
two bits and yields zero EFE. For an adaptive example, take two independent
fair bits. Read the first, then read the second only if the first was true.
Otherwise reread the first. The total information is 1.5 bits.

### Expansion foundations and boundaries

The expanded manifest adds mathematically distinct carriers rather than aliases
for the original finite kernel:

- measure-valued Radon--Nikodym reconstruction, posterior-kernel swapping, and
  finite Bayesian inversion with explicit positive-evidence boundaries;
- finite Gibbs variational duality, coordinate ELBO/IWAE bounds, data
  processing on a named channel carrier, and rate--distortion weak duality;
- controlled kernels, reachable finite belief models, soft Bellman and
  desirability recursions, finite feedback, filtering, smoothing, hierarchy,
  and model averaging;
- ordered finite causal factorization, intervention kernels, non-descendant
  invariance witnesses, and precision-weighted generalized prediction errors;
- normalized forward/reverse path laws, fluctuation and Jarzynski identities,
  local-current cancellation, and reversible one-step KL dissipation;
- product-agent VFE/EFE laws, unit-weight product-of-experts pooling, consensus
  contraction, coupled potential descent, concentration, a conditional
  PAC-Bayes loss-gap bound, and model-evidence updates;
- Laplace error, finite squared/Brier risk, and concentration-event transfer;
- arbitrary finite-depth observation-contingent policy trees, open-loop
  embedding, Bellman optimality, treewise EFE, and a strict feedback witness;
- finite-law and finite-kernel embedding into native measures/kernels, native
  blanket `CondIndepFun`, endpoint coarsening, and rowwise transition closure;
- a full-support finite scalar exponential family with log-partition,
  score/Fisher, KL/Bregman, and mean-coordinate laws; and
- an exact positive-rate two-state continuous-time kernel with semigroup,
  master-equation, detailed-balance, relaxation, and Lyapunov laws.

Each result retains its support, normalization, rank, independence, or
nonzero-denominator hypotheses. Composition bridges document reuse across
topic namespaces; they do not identify the carriers beyond the theorem stated.

## Authoring method

Start with a mathematical contract rather than a desired topic label:

1. State the carrier, codomain, support assumptions, and zero-mass convention.
2. State the law at the narrowest useful level and supply a nontrivial witness
   or boundary case.
3. Put reusable carrier laws in the relevant foundation module. Put a theorem
   that genuinely consumes multiple stable topic namespaces in the appropriate
   manifested composition leaf, and record the required novelty or relation
   bridge. Do not use imports alone as evidence of composition.
4. Add behavior tests that inspect declarations, projection identity, module
   dependencies, and the mathematical contract rather than only checking file
   existence.
5. Project the canonical source into Lake, compile the aggregate, and run the
   declaration/axiom audit.
6. Update authored capability evidence only after the qualified declaration
   exists. Regenerate coverage and both visual projections from their canonical
   owners.
7. Align manuscript prose with the theorem's exact assumptions and retained
   limitations.

Topic-local work follows the additional semantic-review workflow in the
[formalism authorship guide](../development/authorship-guide.md). Shared-kernel changes must
also preserve the dependency order in the manifest and must not introduce an
import cycle merely to reuse a downstream result.

Coverage generation enforces the composition rule: both a derivational
`formal` edge and a non-implicational `formal_pairing` must resolve to a theorem
in a manifested composition leaf, and that theorem's checked declaration block
must reference both endpoint topic namespaces. A merely qualified but
unrelated theorem name fails the build. Only `formal` participates in the
directed dependency acyclicity check.

## Validation ladder

No single green command answers every validation question:

| Question | Required evidence | What it does not establish |
| --- | --- | --- |
| Are generated Lean files exact copies of canonical sources? | Formal-module projection `--check` | Type correctness or theorem meaning |
| Do the maintained modules type-check together? | `lake build FepSketches` with no warnings or proof holes | Scientific adequacy or external execution |
| Do every reviewed declaration and relation witness resolve without `sorryAx`? | Formalism declaration/axiom audit receipt | Assumption realism or empirical truth |
| Do catalog rows compile from current bytes? | Validated native exact-roster receipt | Hermes/OpenGauss execution or shared-kernel audit |
| Do semantic claims match theorem scope? | Maturity records, assumption review, non-vacuity review, and human review | Provider execution |
| Are the graph and numerical views current? | Atlas and dashboard drift checks plus renderer tests | New deductive evidence |
| Did the provider-backed workflow complete? | Independently validated complete full-mode report | A broader theorem than the compiled source states |

Run the deterministic formal and visual checks from the repository root:

```bash
uv run python scripts/_maint_build_formal_modules.py --check
uv run python scripts/build_formalism_coverage.py --check
uv run fep-formal atlas --check
uv run fep-formal dashboard --check
uv run pytest \
  tests/test_formal_foundations.py \
  tests/test_formalism_coverage.py \
  tests/test_formalism_atlas.py \
  tests/test_formal_kernel_dashboard.py \
  -q --no-cov
```

Run native acceptance separately:

```bash
(cd lean && lake build FepSketches)
uv run python scripts/audit_formalisms.py \
  --receipt output/formalism-audit.json
uv run fep-formal verify --fail-on-warnings \
  --receipt output/native-verification.json
```

The first receipt covers the maintained declarations, actual compiler identity,
resolved Mathlib revision, and reported axioms under the versioned trusted
policy. The second covers the stable catalog roster, actual compiler
identity, resolved dependency revision, and current topic source digests.
Publication claims that depend on both planes must cite both evidence classes
rather than substituting one for the other.

## Validation visualizations

The [formalism atlas](../formalism-atlas.html) answers a structural question:
which topic, capability, and maintained-module relationships are authored, and
which qualified declarations witness the formal ones? Its static
[SVG projection](../formalism-atlas.svg) preserves the same graph for publication.

The [formal-kernel dashboard](../formal-kernel-dashboard.html) answers a different
question: do deterministic numerical witnesses exhibit the qualitative shape
of selected checked laws? Its seventeen panels cover one diagnostic for each
expansion family: finite posterior reconstruction, Gibbs variational duality,
soft Bellman/desirability consistency, forward--backward smoothing,
intervention invariance, generalized prediction-error descent, a finite
fluctuation identity, categorical Fisher rank, consensus contraction, a
sub-Gaussian envelope, Laplace/Brier risk transfer, policy-tree feedback,
native blanket transfer, exponential-family KL/Bregman duality, a
two-state master equation, the Boltzmann expected-free-energy floor, and
geometric-mechanics skew cancellation with its failing unconditional
solenoidal drop. The static
[dashboard SVG](../formal-kernel-dashboard.svg) is the manuscript-safe projection.

Dashboard values come from closed finite formulas and coverage-derived summary
metrics. Each witness owns typed equality, inequality, or predicate checks with
individual tolerances, and acceptance is their conjunction plus the boundary
observation. They are explanatory examples, not Monte Carlo calibration,
empirical data, or proof receipts. A plotted curve can expose a sign error or
projection drift; it cannot replace the corresponding Lean declaration or
validate a general theorem outside the sampled domain.

Regenerate and then drift-check the dashboard with either the public command or
its deterministic maintenance adapter:

```bash
uv run fep-formal dashboard
uv run fep-formal dashboard --check
uv run python scripts/build_formal_kernel_dashboard.py --check
```

Keep the evidence boundary visible in every downstream use: the atlas is a
provenance view, the dashboard is a numerical witness view, Lean receipts are
deductive evidence, and a full-mode report is execution evidence.
