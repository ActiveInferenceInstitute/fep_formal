# From ontology terms to finite proofs

How much can a model forget about hidden states before it chooses a
different policy? The [state-resolution proofs](../../src/fep_formal/formal/state_resolution.lean)
give a sufficient margin. The [imported examples](Controls.lean) also
exhibit a strict reversal. Both calculations keep the predicted report
distribution fixed for each policy. What changes is how much the report
tells us about the state.

## Start with a term

Open the [offline mathematical map](../../docs/mathematical-positioning/mathematical-map.html#ontology)
or use the installed package. An exact lookup returns the published text
next to a separate formal interpretation, related topic IDs and the full
qualified declaration names. A topic ID gives reading context. Only the
listed declarations supply mathematical statements.

For a lookup on another machine, download the exchange and trace together
from the map. The [offline reader](portable.md) needs a separately trusted
trace digest and Python 3.11 or newer. It returns the exact source statement,
enclosing variables and provenance without importing the project.

```sh
fep-formal methods ontology term-epistemic-value
fep-formal methods ontology fep-041
fep-formal methods ontology FEP.StateResolution.policy_regret_le
fep-formal methods ontology FEP.GeneralizedInference.total_gap
fep-formal methods ontology --example overlap-asymmetric
fep-formal methods theorem FEPComposed.FinitePolicyAction.fep041_expectedInformationGain_eq_epistemicValue
```

Read `statement` together with `namespace_variable_context`. Follow
`source_owner` and `source_line` to see the proof. The [link policy](links.yaml)
selects 27 stable IDs and 95 distinct Lean declarations. Each link has one role.

| Role | Reading | Example |
| --- | --- | --- |
| `specialization` | The finite law under the stated hypotheses | Epistemic value for one policy |
| `component` | A mathematical ingredient | The likelihood as a row-stochastic sensor |
| `convention` | A choice that needs to be named | Ambiguity as report entropy conditional on state |
| `boundary` | A distinction a shared word could obscure | Surprisal versus posterior-to-prior KL |

The expanded selection adds eight published terms not mapped by a GNN label:
`term-action-planning`, `term-belief-updating`, `term-free-energy`,
`term-outcome`, `term-policy-posterior`, `term-policy-prior`,
`term-policy-selection` and `term-prediction`. They bind existing finite
policy, belief, prediction and free-energy declarations from the same
source review; the eight examples and GNN statuses are unchanged.

An observation can have probability $1/2$ independently of the state.
Its surprisal is $\log 2$, and the Bayesian update leaves the prior unchanged.
Its information gain is zero. In particular, empty v5 definition fields for
`term-bayesian-surprise` remain null. The formal interpretation lives in
FEP_Formal. No term creates a scientific dependency or changes a topic's
review status.

### Check GNN spelling independently

| Exact query | Result for the selected vocabulary |
| --- | --- |
| `ExpectedFreeEnergy` | `term-expected-free-energy` |
| `ExpectedFreeEnergyPerPolicy` | Declared, unresolved |
| `GeneralizedFreeEnergy` | Absent from the declarations |
| `Action` | Resolves to `term-action` outside the 27 linked terms |
| `term-generalized-free-energy` | Published v5 term, available by ID |
| `LikelihoodMapping` and `LikelihoodMatrix` | Both resolve to `term-likelihood` |

The lookup reads all 64 declared spellings from the
[exchange](fixtures/formal-exchange.json) plus the explicitly checked absence
of `GeneralizedFreeEnergy`. Other unknown spellings fail. For an exact
GNN query, `gnn_match.status` distinguishes `linked`, `outside-selection`,
`unresolved` and `absent`. Nine spellings reach the selected terms.
Eight resolve to other published IDs and return no Lean links.

The exchange records the declarations
from the ontology's GNN revision `fe5f9cc0d717e71e3855e0029843da4cc98ef3d4`.
Its 17 resolutions and 47 nulls come from an exact, unique normalized
term-or-alias match. The live check reconstructs that rule over the complete
export. FEP_Formal's separate [GNN reader](../../.github/GNN.md) has its own
pin and conformance checks. A vocabulary match alone says nothing about the
orientation, normalization or time index of a GNN matrix.

## Follow the three costs

Use row vectors, natural logs and minimization. The eight experiments
condition on one policy of unit mass and one future step. An observed
joint slice $j$ has positive evidence $e=\sum_i j_i$ and posterior
$p=j/e$. The recognition law is $q$. The future prediction $r$ can differ
from $p$. Sensor row $A_i$ is the report law given state $i$, and $c$ is
the preference law on reports. For future candidate $u$, write

$$
V(q)=D(q\Vert p)-\log e,\qquad
G(u)=D(uA\Vert c)+\sum_i u_i H(A_i),\qquad
F(u)=V(q)+D(u\Vert r)+G(u).
$$

Here $D$ is KL and $H$ is Shannon entropy. VFE is $V(q)$, EFE is $G(r)$,
and conditional GFE is $F(u)$. Substituting $u=r$ gives VFE plus EFE.
For another candidate the state complexity and the sensor mixture can
both change. The [joint objective](#infer-the-policy-law) adds the policy
term and allows a different future state law for each policy.

Require $q\ll p$, $u\ll r$ and $rA\ll c$. The exact exchange uses
strictly positive preferences. The Lean equalities for EFE only need
positive preferences on reachable reports. Keep $e$ when normalizing
$j$. Dropping it shifts both absolute observed scores by the same amount
and leaves their difference unchanged.

The [finite-to-measure proof](../../src/fep_formal/formal/decision_risk.lean)
identifies mean Bayesian posterior-to-prior KL with mutual information.
A null report has no canonical posterior. Its fallback can have infinite
pointwise divergence and still contribute zero to the integral. By contrast,
a recognition law charging a posterior zero really does have infinite
native divergence. The [topic bridge](../../src/fep_formal/formal/compositions/finite_policy_action.lean)
checks the support condition in both directions for `fep-002` and connects
`fep-041` to the policy's epistemic value.

### Change the resolution of the state

Let $C$ send states to cells and let $t=rC$. Expand each occupied cell
using $R_{zi}=r_iC_{iz}/t_z$. On a null cell choose any law. Require a
candidate $b\ll t$ and compare it with $u=bR$. Then $tR=r$ and the pooled
sensor $RA$ gives the same report law as the corresponding fine experiment.
Set

$$
L(x,y,K)=D(x\Vert y)-D(xK\Vert yK),\qquad
W(w)=\sum_z w_z I_{R_z,A}(S;Y).
$$

$L$ is the distinguishability lost under a channel. $W$ is the information
about the fine state still available in the report after learning the cell.
Both are nonnegative. The signs below are **coarse minus fine**.

| Quantity | Change | Theorem under `FEP.StateResolution` |
| --- | --- | --- |
| VFE | $-L(q,p,C)$ | `observed_gap` |
| EFE | $W(t)$ | `predictive_gap` |
| Conditional GFE | $W(b)+L(b,t,R)-L(q,p,C)$ | `generalized_gap` |

In a partition the cell can be read back after expansion, so the middle
term $L(b,t,R)$ vanishes. Overlapping cells need this correction.
In `overlap-blind` both expansion rows are identical. A point candidate
against a fair cell prediction loses $\log 2$ of state KL, while both
information gain and observed KL loss are zero.

The `partition-posterior` and `partition-mismatch` examples differ only in
$q$. EFE increases by $\tfrac12\log 2$ in each. GFE changes by
$+\tfrac14\log 2$ and $-\tfrac34\log 2$ respectively. There is no universal
sign for the last row.

### Protect a policy choice

For policy $a$ let $\bar G_a$ be its pooled score and
$B_a=H(S_a)-I(S_a;Z_a)$ its remaining state uncertainty after grouping.
The theorem `pooled_bounds` gives $0\le\bar G_a-G_a\le B_a$.
A perfect state sensor attains the upper bound. Therefore

$$
G_a-G_b\le \bar G_a-\bar G_b+B_b.
$$

The **competitor's** uncertainty controls the error. If
$\bar G_a+B_b\le\bar G_b$ for every other policy $b$, then $a$ minimizes
fine EFE. See `policy_regret_le` and `optimal_of_pooled_margin`.
Failure of the test leaves the ordering undetermined.

For a strict reversal, let one policy reset a bit to false and the other
preserve a fair bit. Report the state exactly, prefer false and true with
probabilities $(2/3,1/3)$, and pool both states into one occupied cell.
The fair policy wins by $\tfrac12\log 2$ before pooling and loses by the
same amount afterward. Only that policy loses a bit of epistemic value.

### Check an optimum without running an optimizer

Fix a proposed report mixture $v$. With cross-entropy denoted by
$\operatorname{CE}$, set
$\ell_i=H(A_i)+\operatorname{CE}(A_i,c)-\operatorname{CE}(A_i,v)$.
For conventional cross-entropy, require $rA\ll v$ and compute these row
costs only on states with $r_i>0$. Set $\tau_i=r_i\exp(-\ell_i)/Z$ on
that support and zero elsewhere, with $Z$ the normalizing sum.
The Lean real-log version uses $\log 0=0$ and needs only $uA\ll v$.
For a row reaching a zero of $v$, this totalized score can change the
tilt and $Z$. It has no conventional infinite-cost interpretation.
With the respective hypotheses, `generalized_certificate` gives

$$
F(u)=V(q)-\log Z+D(u\Vert\tau)+D(uA\Vert v).
$$

At $v=aA$ and $\tau=a$, the last two divergences give the exact excess
over $F(a)$ for every supported competitor. This proves uniqueness.
Without a fixed point, `generalized_sub_le_residual` bounds the possible
improvement by $D(a\Vert\tau)$ for competitors with reports supported on
$aA$. Neither statement assumes that iterating a tilt converges.

For a perfect sensor, fair prediction and preferences $(1/5,4/5)$,
$a_i$ is proportional to $\sqrt{r_i c_i}$. Thus $a=(1/3,2/3)$.
The [Lean control](Controls.lean) proves strict optimality. The rational
replay verifies $F(r)-F(a)=\log(9/8)$ exactly.

### Find the optimum and check the answer

For the same perfect sensor, substituting the last report law into the
tilt sends the fair prediction to the preferences and back again. The
two-cycle and the exact optimum coexist. The [imported proofs](Controls.lean)
also check that a geometric half step reaches the optimum in one step.

The [general result](../../src/fep_formal/formal/generalized_inference.lean)
fixes a finite observed cost $V$ and applies to any finite sensor with
$rA\ll c$. The minimum exists on the
closed face $b\ll r$. A minimizer $a$ cannot omit a state charged by $r$.
For $b_t=(1-t)a+tr$ and $0<t<1$, optimality implies
$D(r\Vert b_t)\le F(r)-F(a)$. An omitted state would make the left side
unbounded as $t$ decreases to zero. The minimizer satisfies the state
tilt equation, and the exact excess formula gives uniqueness.

Start at $x_0=r$. For an occupied state set

$$
L_i(x)=\log(x_i/r_i)+\sum_{y:A_{iy}>0} A_{iy}
  \log\frac{(xA)_y}{A_{iy}c_y},
\qquad d_i\ \propto\ x_i\exp(-L_i(x)/2).
$$

Keep every impossible state at zero. Set $x_{n+1}=d$ at $x=x_n$.
The same loss of distinguishability used in the resolution calculation
controls each step. Write $\Delta_A(b,x)=D(b\Vert x)-D(bA\Vert xA)$.
The theorem `damped_identity` gives

$$
F(d)-F(b)+2D(b\Vert d)+\Delta_A(d,x)=\Delta_A(b,x).
$$

Taking $b=x$ proves descent. Weighting the successive inequalities by
$2^k$ gives `damped_rate`. For every $b\ll r$,

$$
(2^n-1)(F(x_n)-F(b))+2^n D(b\Vert x_n)\le D(b\Vert r).
$$

In particular, for the optimum $a$, the divergence $D(a\Vert x_n)$ is
at most $2^{-n}D(a\Vert r)$. This statement refers to the exact half step.
The [executable example](optimize.py) rounds its proposals to a finite
grid. The following command checks a separate bound on what it actually
returns, for the fine and coarse problems independently.

```sh
uv run --locked python -m specs.ontology-bridge.optimize
```

Take rational $r,A,c$ and a rational candidate $x$ with the same support
as $r$. Choose a positive common denominator $D$ of the sensor entries.
For each state with $r_i>0$, form

$$
P_i=(x_i/r_i)^D\prod_{y:A_{iy}>0}
  \left(\frac{(xA)_y}{A_{iy}c_y}\right)^{D A_{iy}}.
$$

The products use integer powers of positive rationals. Lean proves
$\log P_i=D L_i(x)$. If $\max_i P_i\le (1+D\varepsilon)\min_i P_i$ over
occupied states, then $F(x)-F(b)\le\varepsilon$ for **every** $b\ll r$.
This follows from the two nonnegative KL remainders in `generalized_expansion`
and $\log t\le t-1$. Equal products certify zero excess. The other returned
laws are certified to within $10^{-12}$ nats. Neither the numerical path
nor a floating-point stopping test is needed to verify that claim.

### Does the change survive separate optimization?

There are two different experiments. The exchange scores the given cell
law and its predictive Bayes lift. Now hold the recognition law, evidence,
prediction, grouping, sensor and preferences fixed. Minimize conditional
GFE over **all supported future state laws at each resolution**. The best
fine law need not be the lift of the best cell law.

Run the [comparison](minima.py) to see the exact endpoints. Both columns
below use coarse minus fine, in nats. Decimals are rounded for display.

```sh
uv run --locked python -m specs.ontology-bridge.minima
```

| Exchange experiment | Given cell law and its lift | Separately minimized |
| --- | ---: | ---: |
| `null-cell` | 0 | 0 |
| `overlap-asymmetric` | −0.124759 | −0.122430 |
| `overlap-blind` | $\log 2$ | 0 |
| `overlap-revealing` | $2\log 2$ | $\log 2$ |
| `partition-mismatch` | $-\tfrac34\log 2$ | −0.263742 |
| `partition-posterior` | $\tfrac14\log 2$ | +0.429406 |
| `partition-predictive` | $\tfrac12\log 2$ | +0.429406 |
| `revealing-optimum` | 0 | 0 |

With a blind sensor the point candidate pays a cell KL cost of $\log 2$.
Choosing the predicted cell law removes that cost. In the revealing case
the same choice removes the cell KL cost, but grouping still loses one
bit of information. The last two partition rows have the same optimized
gap because they differ only in the supplied candidate.

**A strict sign change.** Start with `partition-posterior` and move a
quarter of the recognition mass from state 1 to state 0, using zero-based
indices. This FEP_Formal control is separate from the eight exchange
experiments. The new law $(1/2,0,1/2)$ still projects to $(1/2,1/2)$.
Its fine observed score increases by $\tfrac12\log 2$. The coarse score
and both future problems stay fixed. At the given trial the gap becomes
$-\tfrac14\log 2$. At the two minima it is **positive**, about
$+0.082832$ nats. In particular, if $\delta$ is the optimized difference,
the lower certificate gives
$\exp(2\delta)\ge 1800000000000000/1525195821191969>1$.
The generated Lean theorem `OntologyReplay.RecognitionControl.reversal`
checks both signs at the same inputs.

#### What determines the sign?

Run the [threshold comparison](thresholds.py) to see both penalties,
the observed loss and a witness for each supported state whose sensor
row differs from the pooled row of its cell.

```sh
uv run --locked python -m specs.ontology-bridge.thresholds
```

Write $d=L(q,p,C)$ for the observed KL lost by grouping and
$x=W(b)+L(b,t,R)$ for the future penalty at the supplied cell law.
Let $y$ be the grouped minimum **future** cost minus the fine minimum
future cost, with the observed term set to zero at both resolutions.
Then the given trial changes GFE by $x-d$, and separate minimization
changes it by $y-d$. A strict reversal occurs exactly when $d$ lies
strictly between $x$ and $y$. Equality at either endpoint gives a tie.
The output compares $\exp(Dd)$, $\exp(Dx)$ and an interval for
$\exp(Dy)$ on a common positive scale $D$ per experiment.

The [proofs](Minimum.lean) allow arbitrary finite stochastic groupings.
Take $b_*$ and $a_*$ to be the respective optimal cell and fine laws.
Theorem `futureLoss_decomposition` gives

$$
y = W(b_*) + L(b_*,t,R)
    + D(b_*R\Vert a_*) + D(b_*RA\Vert a_* A).
$$

Each term is nonnegative. The last two measure the excess from using
the expanded cell optimum in place of the best fine law. Successive
groupings add their optimized future penalties when the intermediate
forecast and sensor agree (`futureLoss_cascade`).

**When is the penalty zero?** In each cell, consider only states with
$r_i C_{iz}>0$. All their sensor rows must be identical. This condition
is also sufficient. If it holds, sending any supported fine law through
the Bayes reverse of $R$ preserves the report law and mean row entropy
while contracting KL. If it fails, the optimal cell law assigns positive mass
to every occupied cell, so $W(b_*)>0$. This argument covers
overlapping cells and null rows. It works for every preference law
positive on the possible reports. The JSON lists the first unequal
report and the two masses for each discrepant cell and state, with
zero-based indices. See `futureLoss_eq_zero_iff` and `futureLoss_pos_iff`.

#### Can a change of recognition reverse the result?

For each supported state, concentrate recognition there and compute
the observed loss. If the largest is $M$, every loss in $[0,M]$ is
attainable. Reversal is possible precisely when $x$ and $y$ differ
and the smaller penalty is strictly below $M$. The [recognition guide](recognition.md)
gives rational witnesses in five of the eight experiments, identifies
the exact endpoint ties and derives a two-part test for perfect reports.

To locate each switch, move from the posterior toward a maximizing
state. The [crossing intervals](recognition.md#locate-both-ties-along-one-segment)
separate the trial tie from the optimum tie, even in the narrow
asymmetric example. The [algebraic solutions](optima.md) give unique
minimizing laws for the partition and asymmetric models and bound the
corresponding positive factors to 27 decimal places.

#### Two reversals that persist for all positive preferences

In the partition control above, every occupied cell predicts a fair bit.
The fair cell law minimizes the grouped score. The uniform fine competitor
$u=(1/3,1/3,1/3)$ predicts that same bit. Their report KL terms cancel,
leaving

$$
\delta\ \ge\ -\tfrac12\log 2 + \log 2 - \tfrac13\log 2
   - D(u\Vert r) = \tfrac12\log(9/8) > 0.
$$

The [partition proof](RecognitionControl.lean.in) applies
`matched_report_bound` and proves that equality holds exactly at fair
preferences. The fixed trial always has gap $-\tfrac14\log 2$.
On scale eight the factors therefore satisfy $4<16<\exp(8y)$.

For the opposite direction, start with `overlap-blind` and change only
recognition to $(3/4,1/4)$. At the point trial the gap is
$\tfrac14\log(256/27)>0$. At the separate optima it is
$\tfrac14\log(16/27)<0$. Both sensors are blind. Optimizing eliminates
the cell complexity cost, leaving only the observed KL loss.
The [blind-sensor proof](BlindControl.lean.in) gives these identities
for every positive preference law. Here the factors satisfy
$1<729/256<256$, with the optimized penalty on the left.

Both controls are generated locally from the eight pinned experiments.
The first [comparison command](minima.py) retains its original nine
cases. The threshold command includes both recognition changes. These
are one-step conditional scores with fixed recognition and unit policy
mass. They do not select a recognition law or imply a general preference
for fine or coarse models.

#### An exact tie with irrational minimizers

With singleton cells, a perfect bit sensor and a fair forecast, change
preferences to $(1/3,2/3)$. The optimal odds are $1:\sqrt{2}$. Rational
witnesses leave small intervals around both minima. Dividing their
endpoints gives an interval that straddles one, even though the two
representations are identical.

`Comparison.independent_gap()` keeps that outer interval. When the
occupied sensor rows agree, `Comparison.gap()` checks that it contains
the exact ratio of the observed factors and then uses that ratio.
The Lean theorem `penalty_band` proves the sharper result without any
assumption that the minimizing laws are rational. A [separate native
test](../../tests/test_state_resolution.py) checks the 13 claims for
this changed preference law and rejects a contradictory bound in Python.

The same shortcut can certify a nonzero change. In the partition
control, replace the first two sensor rows with the same deterministic
report and the third with the other report. The future loss vanishes,
but grouping still discards $\log(2)/2$ of observed KL. The
[arithmetic test](../../tests/test_ontology_bridge.py) recovers the
exact factor $1/2$ on scale two from the rounded outer interval.

#### A tie can also hide a positive future penalty

A second equality mechanism needs more than a check for identical rows.
Take two cells with $k$ states each, $k\ge2$. Both the posterior and the
forecast are uniform. Recognition puts half its mass on the first state of
each cell. Evidence is $1/2$, the trial is fair over cells and the fine
sensor reports the state perfectly. Give each state in the first cell
preference mass $1/(3k)$, and each in the second $2/(3k)$.

The pooled sensor reports uniformly within a cell. Grouping loses
$\log k$ of observed KL. At the trial and at the separate optima, the
future penalty is also $\log k$. Both GFE differences are **exactly zero**,
although the optimal cell odds are $1:\sqrt{2}$.

Now **swap the first and last preference masses**. The six trial scores
do not change because the trial and forecast reports are uniform. This
time the optimized gap is strictly positive. In the threshold output,
`balanced_controls` gives the original and swapped results for every
width from 2 to 8, up to the 16-state limit of the exchange reader.

| Cell width | Observed loss | Trial gap, both orders | Original optimum gap | Swapped optimum gap |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 0.693147 | 0 | 0 | +0.029879 |
| 3 | 1.098612 | 0 | 0 | +0.026545 |
| 4 | 1.386294 | 0 | 0 | +0.022382 |
| 5 | 1.609438 | 0 | 0 | +0.019088 |
| 6 | 1.791759 | 0 | 0 | +0.016563 |
| 7 | 1.945910 | 0 | 0 | +0.014598 |
| 8 | 2.079442 | 0 | 0 | +0.013036 |

Values are in nats. To check the last column, let $t=2^{1/(2k)}$.
For perfect reports the fine future cost is a sum of
$a_i\log(a_i^2/(r_i c_i))$. Completing the KL gives its minimum
$-2\log\sum_i\sqrt{r_i c_i}$. The same calculation on cells uses
their forecast masses and the geometric mean of the preference masses
in each cell. The row entropy cancels the factor $1/k$ in the expanded
report masses. Subtracting the observed loss leaves

$$
2\log\frac{1+t^k}{t+t^{k-1}}>0.
$$

The numerator exceeds the denominator by $(t-1)(t^{k-1}-1)$.
The [four-state proof](lean_probe.py) also derives the strict future
inequality directly from the equality condition, without using roots
or rounded minimizers.

**The general equality condition.** With perfect fine reports, positive
forecast, cell and preference masses and common reverse-row entropy $d$,
the optimized future loss is at least $d$. Equality holds exactly when
$c_i/r_i$ is constant on the support of each reverse row. The grouping
may be stochastic. See `perfect_loss_iff` in [Minimum.lean](Minimum.lean).
At equality the expanded cell optimizer must coincide with the fine
optimizer, and expansion must preserve the cell KL. This makes the
optimized-to-forecast mass ratio constant within each row.
`perfect_optimum_ratio` transfers the condition to preferences.

For the converse, pooling a report and expanding it preserves those
preferences. The more general `minimumCost_map_le` compares two models
when a state channel and a preference-preserving report channel give
the same output law. Both KL terms contract. Applying the bound in each
direction gives the exact entropy shift (`futureLoss_eq_rowShift`).
The [arithmetic reader](minima.py) checks this special case for perfect
reports with uniform occupied reverse rows of a common width. It builds
the report channel by decoding each report to its state, grouping and
then emitting a pooled report. Renumbering the reports, preferences and
posterior rows together preserves both results. The tests check all 24
orderings on each side of the four-state swap. The
`penalty_band` certificate includes the exact future factor as well as
the observed ratio. Outside the structural cases, an interval that
straddles one still gives no sign.

#### Decide a strict sign without either optimizer

In a three-state control the middle state enters either of two cells with
equal probability. A fixed trial ties under every positive preference.
After separate optimization the minima tie only when preferences match
the forecast. One rational reference law on reports certifies a strict
gap after exchanging two preferences. The [worked derivation](reference.md)
gives a short independent sign check and a more general bound for sparse
and overlapping models.

```sh
uv run --locked python -m specs.ontology-bridge.reference
```

#### Read the certificate

Use a common positive integer $D$ that clears the sensor probabilities and
both observed-score denominators. Set $v=\exp(DV)$ from the corresponding
observed certificate. For a proposed law $x$ with the prediction's support,
take rational bounds $0<l\le vP_i\le u$ on every occupied state. Then

$$
\frac{\log l}{D}\le \min_{b\ll r} F(b)\le \frac{\log u}{D}.
$$

Indeed, `generalized_expansion` expresses $F(b)$ as the $b$-average of
$V+L_i(x)$ plus two nonnegative divergences. This proves the lower bound.
Taking $b=x$ makes both divergences zero, giving the upper bound. The
minimum is attained, including on a sparse support. The
[Lean proof](Minimum.lean) uses the actual infimum over supported laws.

For the difference divide the coarse lower endpoint by the fine upper
endpoint and the coarse upper by the fine lower. Take logs and divide by
$D$ only after that step. Unequal products are rounded **outward** on a
rational grid before division. The checker proves the inequalities again
on the exact products. An interval touching one is inconclusive unless
both endpoints are one. The eight exchange cases and both recognition
controls have decisive gap intervals of width at most $2\times10^{-12}$ nats by
$\log(u/l)\le u/l-1$ applied to its endpoints.

### Infer the policy law

Suppose we can choose a future state law $x_i$ independently for each
policy $i$. Write $F_i(x_i)$ for the conditional cost above, with its own
finite observed cost and prediction $r_i$. Fix a habit law $h$ and common
sensor and preferences. Require $r_i A\ll c$ when $h_i>0$. With unit
precision, minimize

$$
J(w,x)=D(w\Vert h)+\sum_{i:w_i>0} w_i F_i(x_i)
$$

over $w\ll h$ and $x_i\ll r_i$ on policies charged by $w$. For each
$h_i>0$, take the unique conditional minimizer $a_i$ and set
$v_i\propto h_i\exp[-F_i(a_i)]$. Set $v_i=0$ for $h_i=0$.
The theorem `FEP.GeneralizedInference.total_gap` gives

$$
J(w,x)-J(v,a)=D(w\Vert v)+
\sum_{i:w_i>0} w_i [D(x_i\Vert a_i)+D(x_i A\Vert a_i A)].
$$

The first term forces any minimizing policy law to equal $v$. Since
$v_i>0$ exactly when $h_i>0$, the second term forces $x_i=a_i$ on that
support. A policy with zero habit mass can have arbitrary future beliefs.
The [imported controls](Controls.lean) check this even with a forbidden
report under the excluded policy. This argument does not allow a forbidden
report on a policy charged by the habit.

With equal past costs, using the forecasts gives the unit-precision EFE
tilt. Optimizing the state laws can change which policy is most probable.
Use the perfect sensor and preferences $(1/5,4/5)$ from `revealing-optimum`.
Give a reset-to-zero policy and a fair-bit preservation policy habit odds
of 17 to 4. Suppress the common past in the table.

| Policy | Forecast | Optimum | $\exp(-F)$ at forecast | $\exp(-F)$ at optimum |
| --- | --- | --- | --- | --- |
| Reset | $(1,0)$ | $(1,0)$ | $1/5$ | $1/5$ |
| Preserve | $(1/2,1/2)$ | $(1/3,2/3)$ | $4/5$ | $9/10$ |

Multiply the last two columns by the habit masses and normalize each.
Preservation moves from $16/33$ to $18/35$, changing the posterior mode.
Lean checks both fractions and joint optimality. These two policies are
an additional FEP_Formal control. Each exchanged experiment still concerns
one policy.

Take approximate state laws $x_i\ll r_i$ for every $h_i>0$. Normalize
$v(x)_i\propto h_i\exp[-F_i(x_i)]$ over these policies and set $v(x)_i=0$
elsewhere. For any admissible competitor $(w,b)$,
`total_comparison` gives

$$
J(v(x),x)-J(w,b)+D(w\Vert v(x))=\sum_{i:w_i>0} w_i[F_i(x_i)-F_i(b_i)].
$$

For each policy with $h_i>0$, suppose $x_i$ has exactly the support of
$r_i$ and passes the rational product test with budget $\varepsilon$.
Then the left side is at most $\varepsilon$ by
`total_sub_le_product_bound`. The result uses exact policy normalization.
It does not bound error introduced by rounding the policy weights.
For $n$ exact half steps from each prediction, `total_damped_rate` bounds
$(2^n-1)$ times the same left side plus $2^n\sum_{i:w_i>0} w_iD(b_i\Vert x_i)$
by $\sum_{i:w_i>0} w_iD(b_i\Vert r_i)$. Take $(w,b)=(v,a)$ and call this
last sum $B$. For $n\ge 1$ the joint excess plus the reverse policy KL is
at most $B/(2^n-1)$. The mean reverse state KL is at most $2^{-n}B$.
Starting at a point mass instead of the prediction can exclude a state
forever. No positive reweighting can restore a missing atom.

### Compare a grouped choice with the fine optimum

Use a common grouping $C$ but reconstruct the state with each policy's own
Bayes reverse $R_i$ under $r_i$. Even a shared fine sensor can induce
different cell sensors $R_i A$. Take any admissible policy law $w$ and
cell laws $b_i\ll r_i C$ on its support. Write $J_C$ for their grouped
objective, with the same evidence offset for each observed pair.
The theorem `grouped_total_lower_bound` gives

$$
J(v,a)+D(w\Vert v)\le J_C(w,b)+\sum_{i:w_i>0} w_i L(q_i,p_i,C).
$$

The exact residual in `grouped_total_gap` is the $w$-average of four
nonnegative terms. Two come from changing resolution, $W_i(b_i)$ and
$L(b_i,r_i C,R_i)$. Two measure the deviation of the lifted trial from
the optimum, $D(b_iR_i\Vert a_i)$ and $D(b_iR_iA\Vert a_iA)$.
With exact recognition, grouping cannot beat the joint fine optimum.

For a reversal, interpret `partition-mismatch` and `partition-posterior`
as two policy-conditioned trials. Give the first habit probability $3/4$.
Both have the same evidence, forecast, sensor and preferences. At either
resolution every policy has the same future optimization problem, so its
minimum cancels from the policy odds. Only the recognition law differs.

| Resolution | First VFE | Second VFE | Optimal odds | First policy mass |
| --- | --- | --- | --- | --- |
| Fine | $\log 8$ | $\log 2$ | $3/4$ | $3/7$ |
| Grouped | $\log 4$ | $\log 2$ | $3/2$ | $3/5$ |

The mode flips even after optimizing the future laws. This is a controlled
comparison of fixed recognition laws. Allowing the two recognition laws
to vary freely would remove the difference. The two-policy interpretation
and habit are supplied by FEP_Formal. The exchanged records supply the
input laws and absolute costs. The native probe uses those exact costs,
proves both optimal policy masses, and bounds the joint excess using
the rational state candidates even against policy-dependent alternatives.

### Vary the policy prior

The [interactive comparison](../../docs/mathematical-positioning/mathematical-map.html#policy-comparison)
calls the first policy **Mismatch** and the second **Posterior**. Set the
prior of Mismatch to $h$. At unit precision, its two exact optimal masses are

$$
m_{\rm fine}=\frac{h}{h+4(1-h)},\qquad
m_{\rm grouped}=\frac{h}{h+2(1-h)}.
$$

The most probable policy changes strictly for $2/3<h<4/5$. At $2/3$
the grouped laws tie and at $4/5$ the fine laws tie. The endpoints $0$
and $1$ keep an excluded policy at zero. The slider selects one of 61
precomputed rows $h=i/60$, including both ties. Expand the table to
read the exact fractions without JavaScript.

### Inspect one calculation

The [experiment cards](../../docs/mathematical-positioning/mathematical-map.html#resolution)
show each grouped cost minus its fine value. Every bar has the same scale
in nats. Use `fep-formal methods ontology` without a selector to list
`experiments.cases`. To inspect one case from an installed wheel, run
`fep-formal methods ontology --example overlap-asymmetric` or use Python.

```python
from fep_formal.methods import build_mathematical_positioning, inspect_ontology

model = build_mathematical_positioning()
sample = inspect_ontology(model, example="overlap-asymmetric")
case = sample["calculation"]
assert case["derived"]["coarse_prediction"] == ["3/8", "5/8"]
assert case["posterior_gain"]["reports"][1]["posterior"] == ["3/13", "6/13", "4/13"]
```

`inputs` uses state-by-report and state-by-cell rows. `derived` reconstructs
the predictive reverse, sensor on cells, lifted candidate and report laws.
An unoccupied cell has no preferred reverse or sensor row. An impossible
report has no preferred posterior. Both appear as `null` in JSON. The
products in `costs` each encode $\log(\text{ratio})/\text{denominator}$.
The exact rational checker runs when building the model. Only
`partition-mismatch` and `partition-posterior` return a `joint_policy`
comparison. Neither the package query nor the map calls Lean or reads a
sibling repository.

## Reproduce the checks

From the prepared FEP_Formal checkout, run the following commands.

```sh
uv run --locked python specs/ontology-bridge/replay.py
uv run --locked python specs/ontology-bridge/replay.py --ontology-root ../Active_Inference_Ontology
uv run --locked pytest -q -n 0 --no-cov tests/test_ontology_bridge.py
(cd lean && lake --wfail build FepSketches)
uv run --locked pytest -q -n 1 --no-cov -m serial_lean tests/test_state_resolution.py
```

The first command needs no sibling or network. The [replay](replay.py)
uses the [installed checker](../../src/fep_formal/methods/probes.py) to
score the eight experiments independently of the producer using posterior KL plus
surprisal and pragmatic cost minus joint mutual information. It checks 14
logarithmic products per experiment by clearing rational exponents and
comparing exact products. It also reconstructs each positive-mass posterior
and requires null entries on impossible reports. The calculation is bounded
to this exchange format. It does not evaluate arbitrary symbolic expressions.

The second command additionally reads 13 fixed owners as data. It refuses
missing, symlinked or changed owners, checks the source, export and release
manifest, reconstructs the GNN resolutions and compares both definition
fields and aliases. It never executes code from the sibling. To verify the
other direction, run the producer in the ontology checkout using its own
[installation instructions](https://github.com/ActiveInferenceInstitute/Active_Inference_Ontology).

```sh
work="$(mktemp -d)" || exit 1
.venv/bin/python -B -X pycache_prefix="$work/cache" -m scripts.formal_exchange --check \
  ../fep_formal/specs/ontology-bridge/fixtures/formal-exchange.json
```

The fresh cache prefix excludes preexisting Python bytecode. Record the
ontology revision and keep its checkout unchanged during comparison.
For a deliberate update, emit a new file
with the ontology producer, review the source and definition changes,
then replace the fixture with those exact bytes. Review the assignments,
GNN matches and the Lean statements including their owners and enclosing
variables before changing the corresponding digests. The binding hashes
compact, sorted-key JSON containing the policy without `bindings_sha256`
and the qualified-name map to owner, statement and variable context.
Rebuild package resources and the [mathematical map](../../docs/research/mathematical-methods.md).
Retain the previous acceptance evidence.

### Compare the ontology export with the copy bundled in GNN

The ontology and FEP_Formal pin different GNN revisions. Both use the same
vocabulary. The current [W2 reader](../gnn-bridge-w2-source-custody/source-pin.json)
at `129df468984f3177376a666112bd39432541de5b` names ontology commit
`8ae7cd4bbf15c62954419ec55d04055c1d828956`. Its bundled table matches
the [ontology exchange](fixtures/formal-exchange.json) byte for byte.

| Source of resolutions | Resolved | Unresolved |
| --- | ---: | ---: |
| Ontology exchange used by the CLI and map | 17 | 47 |
| Current W2 reader | 17 | 47 |
| Both historical W2 readers listed below | 15 | 49 |

The historical readers name ontology commit
`ad808b12d51ec990227d52c528f62db36dfd54bc`. In that copy,
`LikelihoodMatrix` and `PriorOverHiddenStates` are unresolved. The current
export includes the aliases *Likelihood Matrix* and *Prior over Hidden
States*. They lead to `term-likelihood` and `term-prior`, respectively.
The other 62 declarations agree across all three readers. All 429
projected term records agree, including IDs, status, tags and primary
definitions. These counts describe lexical matches. Only the
[reviewed links](links.yaml) assign Lean evidence.

For this optional check, use the GNN revision named in the
[W2 source record](../gnn-bridge-w2-source-custody/source-pin.json).
Both sibling paths are read as data.

```sh
uv run --locked python specs/ontology-bridge/replay.py \
  --ontology-root ../Active_Inference_Ontology \
  --gnn-root ../Generalized_Notation_Notation
```

The replay checks the W2 record against the local owners on both sides.
It also checks three GNN files outside the six notation owners. The
exchange records the vocabulary digest. The [replay](replay.py) checks
the digest of the reader's ontology pin and uses that pin to check the
bundled copy. It compares every declared spelling and placeholder URI
with the ontology input. URIs never select a term.

For the current reader, the source, export and bundled table digests must
all match the exchange. The replay checks the full table directly and
leaves both `live_check.reader.resolved_only_in_current` and
`live_check.reader.reconstructed_sha256` empty. A reassignment fails even
if the totals stay unchanged.

The following historical GNN revisions have identical bytes to each
other for all nine files.

* `16188499178b1c6249eb16315900a8961108b850`
* `48914bc491a04dc345b9767a2fa93999a85e2614`

The replay pairs each W2 revision with its reviewed group of six GNN
owner digests and its ontology pin digest. Changing a file and updating W2
to match still fails. The [group digest](../../src/fep_formal/bridge/custody.py)
appears as `pipeline_owners_sha256` in both emitted models. Review all
nine files and the full mapping again before accepting another revision.

The returned `reader_revision` identifies the W2 reference. A checkout
at another commit can pass with identical owner bytes. This comparison
does not certify any other GNN files or transfer a native proof between
source pairs.

For either historical reader, `resolved_only_in_current` reports the two
additional matches. The replay removes the two aliases in memory,
serializes the source using the ontology's canonical JSON format, and
updates the source digest in the corresponding export. It requires both
SHA-256 values in `reconstructed_sha256` to match the historical reader's
pin. The earlier source, export and generated GNN table also match the
three files at [ontology revision 3e58b10](https://github.com/ActiveInferenceInstitute/Active_Inference_Ontology/tree/3e58b10a8abb5405944f0d97191ca76a965ab4d5).
That is a file comparison. The two Git commit IDs remain distinct.

The
[December 25 Q7 run](../gnn-bridge-q7-continuous-ou-proof/README.md#rewritten-history-renewal-2026-12-25)
covers its original pair. For a fresh proof of the scalar coefficient
bounds, use the [source-pair workflow](../../.github/workflows/source-pair-qualification.yml)
in a disposable checkout. It regenerates its working projections before
compilation. Neither check executes a generated model.

### Trace a term through a native declaration audit

After building `FepSketches`, run the declaration audit and supply its
receipt to the replay. Choose a fresh output path for each run.

```sh
uv run --locked python scripts/audit_formalisms.py --receipt output/ontology-audit.json
uv run --locked python specs/ontology-bridge/replay.py --formalism-audit output/ontology-audit.json
```

The second command validates the entire receipt against the current Lean
sources, module projections, toolchain, Mathlib revision and permitted
axioms. It then joins the reviewed terms to declaration evidence by exact
qualified name. For example, follow `formalism_audit.terms["term-policy"]`
to `formalism_audit.declarations["FEP.GeneralizedInference.total_gap"]`.
The record gives the owning module, source roles and axioms. A shared
theorem has one record even when several terms cite it. A missing witness
fails the replay. The output identifies both the receipt bytes and the
reviewed assignments by SHA-256.

Combine this option with `--ontology-root` and optionally `--gnn-root` to
check the sibling sources alongside the theorem links.
Receipt validation checks consistency with current sources. It cannot
authenticate who ran Lean or establish that an ontology definition is
equivalent to a formal statement. Run the audit yourself to obtain fresh
compiler evidence.

### Bind a GNN document's ontology annotations

A GNN Markdown document can name ontology labels in its
`ActInfOntologyAnnotation` section. The annotation-evidence reader joins
those variables through the reviewed exchange and trace without executing
GNN or FEP code:

```sh
python3 -B -m specs.ontology-bridge.annotations path/to/model.md \
  docs/mathematical-positioning --expect-sha256 "$TRACE_SHA256" \
  --gnn-root /path/to/Generalized_Notation_Notation
```

The parser accepts one canonical `ActInfOntologyAnnotation` heading (with
GNN's whitespace-collapsed heading rule), drops inline `#` comments,
normalizes the `pi` alias to `π`, and rejects malformed lines and duplicate
variables. Each label is classified as `linked`, `outside-selection`,
`unresolved`, `absent` or `not-declared` using the same exchange and policy
rules as `read_trace.py`. A linked record carries the ontology term, its
scope and topics, and the exact FEP declarations with source coordinates,
owner digests and statement hashes. The optional `--gnn-root` flag verifies
the checkout's `src/gnn/ontology` copy and pin and compares each annotation
label with the reviewed exchange; a stale pinned spelling is reported as
`stale-unresolved`. The JSON structure is
[gnn-annotation-evidence-v1.schema.json](gnn-annotation-evidence-v1.schema.json).
The check is read-only and does not certify the GNN renderer or prove that a
document's variable is semantically equivalent to a term.

### Check the examples in Lean

The serial tests build on the Lean workspace and import the public
theorems in a separate consumer. The [probe generator](lean_probe.py)
also turns the eight reviewed experiments into Lean terms. For each one,
Lean checks the evidence slice, Bayes reverse joint and forecast recovery.
It derives all six absolute scores directly from `observed`,
`predictiveCost` and `generalized`. Python suggests integer powers.
Lean must prove each rational product and the corresponding log identity.
Inspect the generated source with `uv run --locked python -m specs.ontology-bridge.lean_probe`.
Lean proves the 16 optimization bounds against universally quantified
competitors, then encloses each attained minimum and compares the two
resolutions. The test checks 194 axiom reports in this probe. There are
23 general lemmas, 104 claims across the eight exchange experiments,
eight results for the joint policy comparison, 16 for each of the two
recognition controls and 27 for the four-state preference swap.
The `priorThresholds` theorem derives both ties and the strict reversal
interval from the two observed costs for every real-valued binary prior.
A negative control replaces the perfect-sensor
optimum with the fair prediction and requires rejection. Another changes
both claimed blind-sensor minima by the same amount, preserving their
difference. Lean must reject both absolute bounds. A third control chooses
a report whose probabilities actually agree as evidence of a discrepancy.
The proof must fail in the designated theorem even though the rows differ
on another report. A fourth negative control swaps two preferences
without changing the proof that pooling preserves them. Lean must reject
that step. The independent arithmetic replay checks the signed component
certificates and posterior lists.

The same suite runs separate consumers for [exact minima](optima.md),
[recognition and its crossings](recognition.md) and the [common report
law](reference.md). Each has its own list of qualified declarations.
These example proofs are outside the 95 declarations selected by the
ontology link policy. They leave the catalog maturity decisions intact.

## Attribution

The fixture contains selected unmodified definitions and aliases from the
Active Inference Institute, [Active Inference Ontology v5](https://doi.org/10.5281/zenodo.7972289),
`ontology.json` ([source revision](https://github.com/ActiveInferenceInstitute/Active_Inference_Ontology/blob/8ae7cd4bbf15c62954419ec55d04055c1d828956/ontology.json)),
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The source revision identifies the vocabulary. The exchange separately binds
the producer and its inputs by digest. FEP_Formal authors the formal scopes,
theorem links and independent calculations.
