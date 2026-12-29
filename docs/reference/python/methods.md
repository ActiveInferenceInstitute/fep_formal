# Mathematical methods API

Load portable contracts and use finite numerical methods.

[Python API index](README.md)

## Mathematical methods

```python
from fep_formal.methods import (
    build_mathematical_positioning,
    inspect_topic,
    inspect_ontology,
    analyze_topic,
    inspect_theorem,
    cross_corpus_embedding,
)

model = build_mathematical_positioning()
contract = inspect_topic(model, "fep-001")
analysis = analyze_topic(model, "fep-001")
statement = inspect_theorem(model, contract["primary_theorem_qualified"])
embedding = cross_corpus_embedding(model)
```

`inspect_ontology` returns a detached selection by stable term ID, topic,
qualified theorem or reviewed GNN spelling. Keep the published definition,
formal scope and exact statement together when interpreting a result.

```python
from fep_formal.methods import (
    build_mathematical_positioning,
    inspect_ontology,
    inspect_theorem,
)

model = build_mathematical_positioning()
term = "term-epistemic-value"
result = inspect_ontology(model, term)
print(result["vocabulary"][term]["definitions"])
print(result["links"][term]["scope"])
for name in result["links"][term]["declarations"]:
    proof = inspect_theorem(model, name)
    print(proof["namespace_variable_context"], proof["statement"])
```

For GNN spellings, `result["gnn_match"]` distinguishes a linked ID, a
resolved ID outside the selection, an unresolved declaration and a
reviewed absence. See the
[vocabulary checks](../../../specs/ontology-bridge/README.md#check-gnn-spelling-independently).

Pass only the keyword `example` to inspect a named finite case. The
full index includes all names under `experiments.cases`. Rational masses
are strings. `None` represents a conditional with zero conditioning mass.

```python
from fep_formal.methods import build_mathematical_positioning, inspect_ontology

model = build_mathematical_positioning()
choice = inspect_ontology(model, example="partition-mismatch")
assert choice["joint_policy"]["optimal_trial_mass"] == {"fine": "3/7", "coarse": "3/5"}
empty = inspect_ontology(model, example="null-cell")
assert empty["calculation"]["derived"]["bayes_reverse"][1] is None
```

`build_mathematical_positioning()` validates the installed metadata, semantic
contracts, authored relations, family positioning policy and packaged Lean
resources. Pass an explicit checkout path to inspect its canonical owners.
The model labels its origin; source resolution supplies no native receipt.
Family features are inherited context. Neighbor queries use explicit binary
features, and bounded probes make failed transfers visible. Export/check
interfaces produce/read exactly the same JSON, Markdown, HTML and SVG model;
checks do not repair drift. See [mathematical methods](../../research/mathematical-methods.md)
for all public commands, mathematical scope and maintenance ownership.

For an installed wheel with an independent file-integrity check, use the same
immutable query type through the narrower entry point:

```python
from fep_formal.methods import load_packaged_formalism_query, inspect_topic

query = load_packaged_formalism_query()
contract = inspect_topic(query, "fep-001")
```

This entry point checks every consumed owner/resource and package Python file
against the installed distribution's standard `RECORD` hashes and sizes, builds
the existing canonical join, and checks the binding again. Missing or malformed
RECORD members, mismatched consumed bytes and a foreign selected distribution
raise `PositioningError`. Resolved directory aliases can identify the same
installed package without changing its RECORD member names or checks.
Editable checkouts use `build_mathematical_positioning(project_root)` instead.
The query retains schema version 1, exact assumptions, qualified declarations,
relation kinds, capability states, owner digests and its installed origin.
`as_dict()` returns a detached view; no additional mathematical registry or
materialized query snapshot is shipped.

The integrity boundary is the trusted installed wheel metadata. Replacing the
whole distribution and its `RECORD` is outside that boundary. The operation
reads files without launching Lean, a provider, a subprocess or a network call.
Its source-text model contains no live proof receipt; native and full-run
acceptance retain their separate validators.

### Read a proof and its boundary case

From the checkout root, build one model and look up both a theorem and
the example showing why its support condition matters. Each record gives
you the file and location where the proof begins.

```python
from pathlib import Path

from fep_formal.methods import build_mathematical_positioning, inspect_theorem

model = build_mathematical_positioning(Path.cwd())
for name in (
    "FEP.DecisionRisk.finiteKL_eq_iff_common_reverse",
    "FEP.DecisionRisk.disjoint_contraction_fails",
):
    row = inspect_theorem(model, name)
    print(row["source_owner"], row["source_line"])
    print(row["namespace_variable_context"])
    print(row["statement"])
```

The first statement includes `hpq`. It rules out positive mass under
`p` where `q` vanishes. The second gives an increasing real KL under a
channel when that premise fails. If you archive an excerpt, retain
`row["qualified_name"]`, `row["statement_sha256"]` and the checkout
revision. The digest identifies the statement text. Proof changes can
leave the statement unchanged. See the
[theorem guide](../../research/mathematical-methods.md#find-a-mathematical-result)
for other queries and the separate finite-decision checker.

### Compare two KL conventions

The inputs below are disjoint point masses. Send them through a channel
whose first row is deterministic and whose second row assigns probability
1/4 to the first output. All these probabilities have exact binary
representations. The logarithm is evaluated numerically.

```python
from math import inf, isclose, log

from fep_formal.methods import extended_kl, finite_kl_totalized

p, q = (1.0, 0.0), (0.0, 1.0)
pk, qk = (1.0, 0.0), (0.25, 0.75)
assert finite_kl_totalized(p, q) == 1.0
assert extended_kl(p, q) == inf
assert isclose(finite_kl_totalized(pk, qk), log(4))
assert isclose(extended_kl(pk, qk), log(4))
```

The output has relative support. The two conventions agree there.
The real value increased from 1 to `log(4)` while the extended value
decreased from infinity. Inspect the input supports before using a
data-processing bound on a real score.

### Measure information in a finite channel

Pass an input prior and a channel whose rows are conditional report
probabilities in matching input order. Each row has the same report columns.
`finite_channel_information` validates every row and the prior as nonnegative
laws with a normalization tolerance of `1e-12`, then normalizes accepted laws.

Let $p_x$ be the input prior, $K_x$ the conditional report law, and
$q=\sum_x p_x K_x$ the induced report law. The function returns
$\sum_{x:p_x>0}p_x D_{\mathrm{KL}}(K_x\Vert q)$ in nats, which equals
$H(q)-\sum_x p_x H(K_x)$. A positive-prior row supplies positive marginal
mass wherever it can report. Columns that no active row can produce, and
validated rows with zero prior, contribute zero.

```python
from math import isclose, log

from fep_formal.methods import finite_channel_information

prior = (0.25, 0.75, 0.0)
deterministic = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0))
expected_entropy = -0.25 * log(0.25) - 0.75 * log(0.75)
assert isclose(finite_channel_information(prior, deterministic), expected_entropy)

constant = ((0.3, 0.7), (0.3, 0.7))
assert finite_channel_information((0.25, 0.75), constant) == 0
```

The result is a floating-point diagnostic for the supplied prior. For a
cost-sensitive comparison use the
[finite-channel decision value](#observing-a-noisy-signal).

### Evaluate Gibbs diagnostics

Four related helpers evaluate expectations, tilts and the gap to optimality.

```python
from fep_formal.methods import (
    finite_expectation,
    log_partition,
    exponential_tilt,
    gibbs_duality_diagnostics,
)

q, potential = (0.5, 0.5), (0.0, -1000.0)
mean = finite_expectation(q, potential)
log_z = log_partition(q, potential)
optimizer = exponential_tilt(q, potential)
diagnostic = gibbs_duality_diagnostics(q, q, potential)
```

These functions operate on numerical inputs without building a positioning
model. The [numerical contract](../../research/mathematical-methods.md#reusable-finite-variational-methods)
defines literal versus normalized masses, exact weighted accumulation,
supported log-domain scaling, true support failure and optimizer underflow.

## Value of observation for classification

Use `finite_map_value` when the decision is a class prediction, all mistakes
have unit cost, and a finite joint distribution is given as integer counts.
Rows are possible observations and columns are the true classes in a fixed
order. The counts may be frequencies or unnormalized integer weights.

```python
from fractions import Fraction

from fep_formal.methods import finite_map_value

#              class A, class B
result = finite_map_value([[8, 2], [1, 9]])
assert result.fixed_success_count == 11  # always predict B
assert result.observed_success_count == 17  # predict A in row 0, B in row 1
assert result.gain == Fraction(3, 10)  # six extra successes in twenty
assert result.common_optimal_classes == ()
```

A fixed decision scores the sum of its column. After observing the row, the
best decision scores the largest entry in that row. Adding the row maxima
therefore gives the best achievable success count. Dividing the improvement
by the total count gives the exact reduction in expected zero-one loss.
Multiplying the entire table by a positive integer leaves this fraction
unchanged.

The gain is zero exactly when one class maximizes every row. For example,
`finite_map_value([[4, 4], [1, 3], [0, 0]]).common_optimal_classes` is
`(1,)`. The first row admits a tie and the last observation has zero mass.
The observations can change the posterior even when the optimal decision
stays the same. A table with zero total mass has no success probability and
raises `BoundaryProbeError`, as do ragged rows and negative or noninteger
counts.

The [Lean proof and worked examples](../../../specs/finite-map-information/README.md)
derive the equality criterion and extend it to observations merged into
groups. The [CLI reference](../cli-reference.md#portable-mathematical-methods)
shows how to run the calculation on a JSON table.

## Value of information under a loss matrix

Use `finite_decision_value(counts, losses)` when errors have different costs
or when the decision maker can take actions such as deferring a prediction.
The columns of `counts` and the rows of `losses` must represent the same classes
in the same order. Each column of `losses` is an available action. Both
tables must be nonempty and rectangular with nonnegative integer entries.
The counts must have positive total mass. Individual observation rows can
have zero mass.

For example, the actions below are predict A, predict B and defer. Predicting A
when the truth is B costs five units. Deferring costs one unit in either class.

```python
from fractions import Fraction

from fep_formal.methods import finite_decision_value

counts = [[3, 2], [5, 0]]  # observations by true classes A and B
losses = [[0, 2, 1], [5, 0, 1]]  # true classes by actions
result = finite_decision_value(counts, losses)
assert result.total_count == 10
assert result.fixed_loss_sum == 10
assert result.observed_loss_sum == 5
assert result.common_optimal_actions == ()
assert result.gain == Fraction(1, 2)
```

In the first row, A is the most frequent class. The three actions incur total
losses of 10, 6 and 5, so deferring minimizes loss. In the second row,
predicting A costs zero. Without the observation, the best fixed action costs
10 over the whole table. With the observation, the two row minima sum to 5.
The gain of `(10 - 5) / 10` is the reduction in expected loss per decision,
in the units of the loss matrix.

`common_optimal_actions` contains the zero-based indices of all actions that
minimize loss in every observation row. When this set is nonempty, one fixed
action attains the observed optimum and the gain is zero. With one prediction
action per class and loss zero on the diagonal and one elsewhere, the gain
equals `finite_map_value(counts).gain`.

The CLI accepts both matrices as JSON arrays.

```bash
fep-formal methods decision-value --counts '[[3,2],[5,0]]' --losses '[[0,2,1],[5,0,1]]'
```

Its `result.gain` object stores the reduced fraction as integer `numerator`
and `denominator` fields.

### Observing a group before the full row

`finite_grouped_decision_value(counts, losses, groups)` also evaluates a policy
that can choose a different action for each group. Rows with the same label
share an action. The function sums those rows' losses for each action before
choosing the cheapest action in the group.

```python
from fractions import Fraction

from fep_formal.methods import finite_grouped_decision_value

counts = [[5, 0], [0, 3], [1, 5]]
losses = [[0, 4, 1], [6, 0, 1]]  # predict A, predict B, defer
value = finite_grouped_decision_value(counts, losses, [2, 2, 7])
assert value.group_labels == (2, 7)
assert value.total_count == 14
assert (value.fixed_loss_sum, value.grouped_loss_sum, value.observed_loss_sum) == (
    14,
    12,
    4,
)
assert value.group_gain == Fraction(1, 7)
assert value.refinement_gain == Fraction(4, 7)
assert value.gain == Fraction(5, 7)
```

A fixed policy defers on all 14 cases. Seeing the group lets it defer in
group 2 for a cost of 8 and predict B in group 7 for a cost of 4. Seeing
the full row saves another 8 units in group 2. The immutable
`FiniteGroupedDecisionValue` divides each loss reduction by the same
`total_count` to give exact loss units saved per case.

Supply one nonnegative integer label per observation row. Labels can repeat
and can have gaps. The result lists distinct labels in first-appearance
order, including groups with zero count. A wrong number of labels, booleans,
negative values or nonintegers raise `BoundaryProbeError`.

### Observing a noisy signal

`finite_channel_decision_value(counts, losses, channel)` evaluates a policy
that sees a random output generated from the observation row. Give each input
row one channel row, with a nonnegative integer weight for each possible
output. All rows, including zero-count inputs, must have the same positive
sum `D`. Dividing a weight by `D` gives the probability of that output
conditional on the input row, shared by all true classes in the row.

```python
from fractions import Fraction

from fep_formal.methods import finite_channel_decision_value

counts = [[4, 1], [1, 4]]
losses = [[0, 1], [1, 0]]
channel = [[3, 1], [1, 3]]  # preserve the input 3/4 of the time, flip it 1/4
signal = finite_channel_decision_value(counts, losses, channel)
assert (signal.total_count, signal.channel_denominator) == (10, 4)
assert signal.output_counts == ((13, 7), (7, 13))  # output by true class
assert (signal.fixed_loss_sum, signal.observed_loss_sum) == (5, 2)
assert signal.scaled_channel_loss_sum == 14
assert signal.channel_risk == Fraction(7, 20)  # 14 / (10 * 4)
assert signal.channel_gain == signal.refinement_gain == Fraction(3, 20)
assert signal.gain == Fraction(3, 10)
assert signal.optimal_actions_by_output == ((0,), (1,))
assert signal.common_optimal_actions_by_output == ((), ())
```

The immutable `FiniteChannelDecisionValue` records fixed and fully observed
loss sums over the original cases. The output counts and channel loss sum are
scaled by `D`. All risks and gains above are in loss units per case. Here the
signal reduces risk from 5/10 to 7/20, and revealing the input reduces it
further to 2/10.

`optimal_actions_by_output` lists all action indices minimizing the loss
after pooling the inputs that can produce each output.
`common_optimal_actions_by_output` lists the actions that minimize loss on
every contributing input individually. In the example each output favors a
different action, but either input can produce either output, so neither
output has a common minimizer. An unreachable output has zero counts and
lists every action in both tuples.

For a second channel, give it one row per **first-stage output** and pass
`output_counts` directly as its input counts. The class columns and loss
matrix retain their order. A second independent quarter-flip raises the risk
to 17/40.

```python
relay = finite_channel_decision_value(signal.output_counts, losses, channel)
assert relay.total_count == 40
assert relay.output_counts == ((46, 34), (34, 46))
assert relay.channel_risk == Fraction(17, 40)
assert relay.refinement_gain == Fraction(3, 40)
assert relay.channel_risk - signal.channel_risk == relay.refinement_gain
```

### Checking a proposed channel postprocessor

Use `check_channel_garbling(source, target, postprocessor)` to check whether
one channel reproduces another. The source and target take the same inputs.
Each row of the postprocessor describes what to do after seeing one source
output, in source-column order. Its columns follow the target output order.
Each matrix has nonnegative integer entries and its own common positive row
sum. Invalid entries or incompatible dimensions raise `BoundaryProbeError`.

Two independent quarter-flips produce a total flip probability of
`(3/4)(1/4) + (1/4)(3/4) = 3/8`. The product and target below use different
ticket counts to represent those same probabilities.

```python
from fractions import Fraction

from fep_formal.methods import check_channel_garbling

source = [[3, 1], [1, 3]]
target = [[5, 3], [3, 5]]
check = check_channel_garbling(source, target, postprocessor=source)
assert check.matches and check.first_mismatch is None
assert check.simulated_counts == ((10, 6), (6, 10))
assert (check.simulated_denominator, check.target_denominator) == (16, 8)

identity = [[1, 0], [0, 1]]
failed = check_channel_garbling(source, target, postprocessor=identity)
assert not failed.matches
difference = failed.first_mismatch
assert difference is not None
assert (difference.input_index, difference.output_index) == (0, 0)
assert difference.expected == Fraction(5, 8)
assert difference.simulated == Fraction(3, 4)
```

`ChannelGarblingCheck` retains the full product and the first mismatch in
input-row, then output-column order. A match supplies an explicit way to
simulate the target from the source for every input. A mismatch rules out
that particular postprocessor. In this example the identity fails while the
quarter-flip succeeds.

### Finding a postprocessor or a separating decision problem

`find_channel_garbling(source, target)` decides whether *any* stochastic
postprocessor sends one finite channel to the other. Supply the two ticket
matrices in the same input order. The numbers of source and target output
columns may differ.

```python
from fractions import Fraction

from fep_formal.methods import (
    check_channel_garbling,
    check_channel_separation,
    find_channel_garbling,
)

source = [[3, 1], [1, 3]]
target = [[5, 3], [3, 5]]
forward = find_channel_garbling(source, target)
assert forward.feasible and forward.postprocessor is not None
assert check_channel_garbling(source, target, forward.postprocessor).matches

reverse = find_channel_garbling(target, source)
assert not reverse.feasible and reverse.separation is not None
verified = check_channel_separation(target, source, reverse.separation.payoffs)
assert verified.separates and verified.target_score > verified.source_bound

# This simpler certificate independently establishes the same reverse impossibility.
guess_bit = check_channel_separation(target, source, [[1, 0], [0, 1]])
assert (guess_bit.target_score, guess_bit.source_bound) == (
    Fraction(3, 4),
    Fraction(5, 8),
)
```

`ChannelGarblingSearch` contains exactly one of `postprocessor` and
`separation`. A feasible witness has one row per source output and one
column per target output. An infeasible result supplies a nonnegative
integer payoff table with one row per input and one column per target
report. Witnesses and payoff tables need not be unique.

To verify a payoff table $H$, normalize the source and target ticket rows
to probabilities $S$ and $T$. With $n$ equally likely inputs, the score
for directly reporting the target output is
$\sum_{i,k} T_{ik} H_{ik}/n$. The best score available from the source is
$\sum_j \max_k \sum_i S_{ij} H_{ik}/n$. A randomized report after observing
$j$ averages the available actions’ scores, so it cannot improve this bound.
A strict target advantage rules out every stochastic postprocessor.
`check_channel_separation` returns both exact fractions and the comparison
for any nonnegative integer payoff matrix of the required shape.

The search uses standard-library rational arithmetic. For $s$ source
outputs and $t$ target outputs it imposes $s+n(t-1)$ equalities on $st$
nonnegative probabilities. The omitted marginal follows from row normalization.
Phase I simplex starts with artificial variables and minimizes their sum.
Any feasible real postprocessor makes this optimum zero. Exact rational
pivots then yield a rational witness. At a positive optimum the dual assigns
weights $a_j$ to stochastic row sums and $H_{ik}$ to target marginals, with
zero weight for the omitted report. Dual feasibility gives
$a_j+\sum_i S_{ij}H_{ik}\leq 0$ for every source-output and report pair.
Positive dual value gives $\sum_{i,k}T_{ik}H_{ik}>-\sum_j a_j$. Together
the inequalities place the direct target payoff strictly above the best
source payoff. Subtracting each input row’s minimum and scaling to integers
preserves that strict inequality. The function checks each witness or
payoff table against the original channels before returning it.

Bland’s pivot rule terminates in exact arithmetic. Large tables can require
many pivots and large integers. `pivots` records the work performed.
Set `max_pivots` to a nonnegative integer to bound pivot steps. If more are
needed, the search raises `ChannelSearchLimit`, leaving feasibility
undetermined. The default has no pivot limit. Invalid matrices and budgets
raise `BoundaryProbeError`.

### How closely can one channel simulate another?

`channel_deficiency(source, target)` minimizes the largest input-wise total
variation distance between the target and the simulated channel. Write
$S$ and $T$ for the normalized source and target and $G$ for a stochastic
reporting matrix. The directed distance is

$$
\delta(S,T)=\min_G\max_i\frac12\sum_k |(SG)_{ik}-T_{ik}|.
$$

The returned `ChannelDeficiency` exposes `distance` as a reduced
`Fraction`, the minimizing `postprocessor`, the lower-bound `payoffs`
and the integer `pivots` count. The
source and target share their input rows and may have different numbers of
outputs. A zero distance gives an exact simulation in the specified direction.

```python
from fractions import Fraction
from fep_formal.methods import channel_deficiency, check_channel_deficiency

source = [[5, 3], [3, 5]]
target = [[3, 1], [1, 3]]
opt = channel_deficiency(source, target)
assert opt.distance == Fraction(1, 8)
check = check_channel_deficiency(source, target, opt.postprocessor, opt.payoffs)
assert check.is_optimal and check.lower_bound == check.upper_bound == opt.distance
assert channel_deficiency(target, source).distance == 0
```

For a hand check, use the identity postprocessor and award one point for
guessing the input bit correctly. The difference in each simulated row is
1/8 in total variation. The target earns 3/4 on a fair bit and the source
can earn at most 5/8. This gives a matching lower bound of 1/8.

**Checking other certificates.** For any proposed $G$, `row_distances`
are its actual row errors and `upper_bound` is their maximum. For a
nonnegative integer payoff table $H$ let $r_i=\max_k H_{ik}-\min_k H_{ik}$.
The change in its expected payoff at input $i$ is bounded by $r_i$ times
the row's total variation distance. Maximizing the source payoff over its
reporting rules and applying this estimate to a minimum-error simulator gives

$$
\sum_{i,k} T_{ik}H_{ik} -
\sum_j \max_k \sum_i S_{ij}H_{ik}
\;\le\; \delta(S,T)\sum_i r_i.
$$

The second term already permits the best reporting decision at each
source output. `lower_bound` divides the payoff advantage by the sum of
the ranges and takes the maximum with zero. A table constant within each
row gives lower bound zero. Matching bounds certify an optimum through
finite sums. The checker can also return a strict interval for supplied
witnesses that do not meet.

**Computing the certificates.** The solver maximizes a common overlap
$g$ subject to $0\le u_{ik}\le (SG)_{ik}$, $u_{ik}\le T_{ik}$ and
$\sum_k u_{ik}\ge g$ for every input. The optimum is $1-\delta$ because
the sum of coordinatewise minima of two probability vectors is one minus
their total variation distance. Allowing $\sum_k G_{jk}\le 1$ gives a
feasible zero starting point. Any unused row mass can be assigned to a
report without decreasing overlap.

To recover a lower certificate, let $a_j$ price each row capacity,
$b_{ik}$ and $c_{ik}$ the two upper bounds on $u_{ik}$, and $d_i$ the
guaranteed overlap in row $i$. These dual prices are nonnegative.
The dual constraints give $a_j\ge\sum_i S_{ij}b_{ik}$ and
$b_{ik}+c_{ik}\ge d_i$. A uniform simulator attains positive overlap,
so complementary slackness gives $\sum_i d_i=1$. Set
$H_{ik}=\min(b_{ik},d_i)$. Then $H_{ik}\le b_{ik}$,
$c_{ik}\ge d_i-H_{ik}$, and $\sum_i r_i\le 1$.
The optimal dual value $\sum_j a_j+\sum_{i,k}T_{ik}c_{ik}=1-\delta$
therefore places the target's payoff at least $\delta$ above the best
source payoff. Clearing the denominators preserves the ratio of this gap
to the sum of the ranges. Every returned pair of certificates is checked
against the original tickets. Set `max_pivots` to
bound simplex steps. If more are needed, `ChannelSearchLimit` reports
that the optimum is undetermined.

### Compare two equally informative sensors

Order the four equally probable states as `00, 01, 10, 11`. Sensor A
reveals the first bit and sensor B the second. Each reveals one bit
exactly. To see which is useful, change the decision loss while keeping
the states, sensors and prior fixed.

```python
from fractions import Fraction
from itertools import product

from fep_formal.methods import channel_deficiency, finite_channel_decision_value

states = list(product((0, 1), repeat=2))
counts = [[int(x == y) for y in states] for x in states]
A = [[1, 0], [1, 0], [0, 1], [0, 1]]
B = [[1, 0], [0, 1], [1, 0], [0, 1]]


def risk(channel, bit):
    losses = [[int(x[bit] != guess) for guess in (0, 1)] for x in states]
    return finite_channel_decision_value(counts, losses, channel).channel_risk


half = Fraction(1, 2)
assert (risk(A, 0), risk(B, 0)) == (0, half)
assert (risk(A, 1), risk(B, 1)) == (half, 0)
assert channel_deficiency(A, B).distance == half
assert channel_deficiency(B, A).distance == half
```

The identity count table puts one case on each matching input and class.
Guessing the hidden coordinate costs 1/2 because both guesses tie after
either signal. That risk gap forces simulation error at least 1/2. A
simulator that always flips a fair coin attains the bound. Both directions
fail exact simulation despite equal mutual information. If the prior
concentrates on `00`, even a blind observer guesses both bits correctly.
This is why the [posterior comparison](../../../specs/finite-map-information/README.md#can-a-single-prior-decide-the-order)
uses a prior with positive mass on every state.

[Repeat the second-bit calculation with JSON inputs](../cli-reference.md#connect-simulation-error-to-decision-risk).

### Serializing a channel deficiency certificate

`ChannelDeficiencyCertificate.from_json` accepts a JSON string or UTF-8 bytes.
Pass `Path(...).read_bytes()` to read a file. The class verifies the two
bounds from the tickets and payoff entries without running the simplex. Its result
stores the four matrices as tuples and `distance` as a `Fraction`.
`to_json()` serializes the complete experiment, proposed simulator and bound.

```python
from fractions import Fraction
from pathlib import Path
from fep_formal.methods import ChannelDeficiencyCertificate

path = Path("specs/finite-map-information/rectangular-deficiency.json")
certificate = ChannelDeficiencyCertificate.from_json(path.read_bytes())
assert certificate.distance == Fraction(3, 8)
assert ChannelDeficiencyCertificate.from_json(certificate.to_json()) == certificate
```

The v1 document has exactly six keys. Each matrix is a nonempty rectangular
array of nonnegative integers. Within a channel the row sums must be equal
and positive. Each channel has its own denominator, obtained from its row
sum. The format permits independently rescaled ticket matrices.

| Field | Value |
| --- | --- |
| `schema` | The string `fep-formal.channel-deficiency/v1`. |
| `source`, `target` | Input-by-output ticket matrices with the same number of inputs. |
| `postprocessor` | One row per source output and one column per target output. |
| `payoffs` | An input-by-target-output integer payoff matrix. |
| `distance` | An object with integer `numerator` and positive integer `denominator` in lowest terms, between zero and one inclusive. |

In the example, a blind source must give both inputs the same simulated
distribution. The midpoint `(3,2,3)/8` has distance 3/8 from each target
row. On a uniform input prior, the supplied payoff earns 7/8 from the
target and at most 1/2 from the source. Its range is one at each input.
This proves a matching lower bound of 3/8. The two source outputs can be
postprocessed differently as in the fixture or can both return that midpoint.

The decoder rejects duplicate or unexpected JSON keys, malformed or
unequally normalized rows, and certificates whose two bounds and claimed
value do not match. The standalone Lean replay further proves that the
submitted distance is the least error among all normalized real
postprocessors. The generated Lean source embeds the original UTF-8 document
as decimal byte literals. During compilation Lean’s JSON evaluator checks
that its decoded object equals the source, target, witness, payoff, and bound
used in the theorem. The kernel then evaluates the finite rational
certificate and applies the generic theorem. [CLI replay](../cli-reference.md#save-a-certificate-and-replay-it-in-lean) · [Generic Lean verifier](../../../specs/finite-map-information/MathlibDeficiencyCertificate.lean)

### Checking an interval certificate

`channel_deficiency_bounds(source, target, max_pivots=N)` exports an actual
postprocessor and payoff at the current simplex basis. It recomputes the row
distances, the attainable `upper_bound`, and the payoff’s `lower_bound`
from the original tickets. At an intermediate basis the price estimates may
have negative entries. Clipping them at zero gives an admissible payoff
table whose measured advantage supplies the lower bound. Completing each
postprocessor row to probability one gives the upper witness.

The returned `ChannelDeficiencyBounds` contains `row_distances` in input
order and both endpoints as exact `Fraction` values. Its `postprocessor`
and `payoffs` can be passed directly to `check_channel_deficiency`.
`stopped_at_limit` records whether another pivot was available.
`is_optimal` records whether the two checked bounds coincide. These can
both be true. With no pivot budget the returned interval closes at the
exact optimum. Individual bounds from successive bases can change in
either direction. Across runs on the same channels, the payoff giving
the highest lower bound and the simulator giving the lowest upper bound
can be replayed together.

```python
from fractions import Fraction
from fep_formal.methods import (
    ChannelDeficiencyIntervalCertificate,
    channel_deficiency_bounds,
    read_deficiency_certificate,
)

source = ((1, 1), (0, 2), (2, 0))
target = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
run = channel_deficiency_bounds(source, target, max_pivots=12)
assert run.stopped_at_limit and not run.is_optimal
assert (run.lower_bound, run.upper_bound) == (Fraction(1, 3), Fraction(2, 3))
certificate = ChannelDeficiencyIntervalCertificate(
    source, target, run.postprocessor, run.payoffs, run.lower_bound, run.upper_bound
)
assert read_deficiency_certificate(certificate.to_json()) == certificate
```

The interval wire format has the schema tag
`fep-formal.channel-deficiency-interval/v1`. It carries `source`, `target`,
`postprocessor`, `payoffs`, `lower_bound`, and `upper_bound`. The rational
endpoints use the same reduced nonnegative fraction encoding as an exact
certificate’s `distance`. Both endpoints must equal the values supported
by the archived witnesses, even when a looser interval would contain the
optimum. The decoder checks endpoint order and accepts a singleton interval.
`read_deficiency_certificate` chooses the class from the schema, so a
singleton interval still returns a `ChannelDeficiencyIntervalCertificate`.
Use `ValueError` to catch invalid archives, including malformed JSON and
witnesses that fail replay. In either search API an invalid channel or
budget raises `BoundaryProbeError`. Only the exact search raises its
subclass `ChannelSearchLimit` when another pivot would exceed the limit.

On the example above, the source can produce two reports and the target
reveals one of three inputs. At 12 pivots the returned simulator gives a
row error of 2/3 for every input. The payoff scores 3 for the target and
at most 2 for the source when summing over all three inputs. The sum of
the payoff ranges is 3, giving a lower bound of 1/3. At 15 pivots the
witnesses agree at 1/2. The saved interval certifies that an optimal real
postprocessor exists with error between 1/3 and 2/3. [Export and replay](../cli-reference.md#save-bounds-under-a-pivot-budget) · [Worked bounds](../../../specs/finite-map-information/README.md#what-can-a-stopped-search-certify)
