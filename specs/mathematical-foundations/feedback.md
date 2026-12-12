# Finite feedback and loss of information

[Issue #343](https://github.com/ActiveInferenceInstitute/fep_formal/issues/343)
extends the [finite programme](README.md). The question is how to distinguish
evidence in reports from information lost by changing state or restricting
a decision. The scope is a normalized finite experiment, with natural logs,
a fixed finite horizon and policies that can depend on earlier reports.

## Compare two observers

The [offline experiment](finite-lab.html#observers) asks what two observers
can learn about their disagreement from the reports alone. Both take action
0, then take the first report as their second action. Their initial
probabilities of state 1 are $2/5$ and $3/5$. Each row below gives the
probability of a 1 for inputs 0 and 1, respectively.

| Observer | Transition 0 | Transition 1 | Sensor 0 | Sensor 1 |
| --- | --- | --- | --- | --- |
| $P$ | 1/4, 4/5 | 1/2, 2/3 | 1/6, 3/4 | 2/5, 4/5 |
| $Q$ | 1/3, 3/5 | 3/4, 7/8 | 1/3, 4/5 | 1/4, 2/3 |

**Check report 10 by hand.** Under $P$, the first transition gives state
1 mass $47/100$. The first report is 1 with probability
$(47/100)(3/4)+(53/100)(1/6)=529/1200$. Bayes' rule gives the posterior
$423/529$. Action 1 then predicts state 1 with probability $335/529$.
The probability of report 0 is
$(335/529)(1/5)+(194/529)(3/5)=917/2645$.
Hence the pair has probability $917/6000$ and the final posterior is
$335/917$. Repeating the calculation under $Q$ gives $113/500$ and
$236/339$. The two filters have seen the same reports throughout.

| Where the discrepancy enters | Nats | Where it goes | Nats |
| --- | ---: | --- | ---: |
| Initial priors | 0.081093 | Ordered reports | 0.054224 |
| Transition rows | 0.128509 | Terminal posterior | 0.078011 |
| Sensor rows | 0.088236 | Earlier states lost in prediction | 0.165603 |
| **Total** | **0.297839** | **Total** | **0.297839** |

Each entry is rounded independently. Only about 18.2% of the divergence
appears in the reports. Switch to **Sparse** and compare policies
`0 → 0, 0` and `0 → 0, 1`. The actual first report is always 0. An
action chosen only after 1 has no effect on either expected sum.

## Derive the balance

### One transition and one measurement

Use $D$ for KL in nats. At a reached history let $p,q$ be the two
filters. The same action selects transitions $T,U$ and sensors $K,L$.
Write $r=pT$, $s=qU$, $b=rK$, $c=sL$. Let $B_P(x\mid z)$ be the reverse
transition proportional to $p(x)T(z\mid x)$, and define $B_Q$ likewise.
The updated state laws after report $y$ are $p_y,q_y$. Assume $p\ll q$
and domination of the actual transition and sensor rows on inputs of
positive actual mass. A shared zero entry is harmless. At an impossible
report a version of Bayes' rule may return any normalized fallback.

Factor the transition joint first by old state and then by new state.
Repeat for the joint of new state and report. With
$D_p(T\|U)=\sum_x p(x)D(T_x\|U_x)$, the two applications of
`finiteKL_kernel_balance` in [decision risk](../../src/fep_formal/formal/decision_risk.lean)
give

$$
\begin{aligned}
D(p\|q)+D_p(T\|U)&=D(r\|s)+D_r(B_P\|B_Q),\\
D(r\|s)+D_r(K\|L)&=D(b\|c)+\sum_y b(y)D(p_y\|q_y).
\end{aligned}
$$

Eliminating $D(r\|s)$ gives `step_balance`. Prediction can erase
distinctions between old states. Starting with a point mass versus a fair
bit, let both models reset to a fresh fair bit and report it exactly.
Both forecasts agree and the posteriors for the new state agree. The
reverse laws still differ by $\log 2$. The theorem `predictionLoss_of_reset`
works for any common reset distribution, including a deterministic one.

### From reports to terminal variational free energy

In [Forecast](../../src/fep_formal/formal/perception_action_loop.lean) both
observers follow the **same deterministic tree**. The chronological report
law `Observer.reports` multiplies conditional forecasts along that tree.
`reports_KL_step` factors the divergence of that law by its first report.
Weight the one-step identities by actual histories and sum. At depth zero
the empty transcript costs zero and the terminal filters are the priors.
At greater depth the intermediate posterior divergences cancel.

Let $W$ be the ordered reports, $p_W,q_W$ the final filters and
$C=\mathbb E_P\sum_t [D_p(T\|U)+D_r(K\|L)]$ the total new model mismatch.
Let $R=\mathbb E_P\sum_t D_r(B_P\|B_Q)$. All kernels and filters inside
these sums depend on the current history. The result `transcript_KL_balance`
is

$$
D(P_W\|Q_W)+\mathbb E_P D(p_W\|q_W)+R
=D(p_0\|q_0)+C.
$$

The same quantity is the divergence of the complete path laws on
the initial state and all subsequent state-report pairs. The construction
`Observer.pathKernel` multiplies the transition, the sensor and the
policy-selected continuation. `pathLaw_KL` factors that joint by the
initial state. `pathLaw_KL_balance` gives the second factorization. This
justifies both bars in the experiment at arbitrary finite depth.

The inequality obtained by dropping $R$ is sharp. `transcript_KL_eq_iff`
requires agreement of the two reverse laws at **every reached history and
every positively predicted state**. The comparison does not constrain
reverse laws at null states. If different policies can select different
actions after the same reports, this theorem does not apply as stated.

Choose the actual terminal filter as the recognition law in the reference
model. Its posterior-form variational free energy for a report $w$ is
$F_Q(w)=D(p_w\|q_w)-\log Q_W(w)$. The proof of
`mean_transcriptVFE_balance` combines the preceding identity with the
cross-entropy identity. `reports_support` and `finalBelief_support` justify
both logarithmic comparisons on occupied reports.

$$
\mathbb E_P F_Q(W)-H(P_W)
=D(P_W\|Q_W)+\mathbb E_P D(p_W\|q_W)
=D(p_0\|q_0)+C-R.
$$

There are two different equality questions. The upper bound is attained
when prediction is lossless. The lower bound $H(P_W)$ is attained when
the report laws agree and the final filters agree on occupied reports
(`mean_transcriptVFE_eq_iff`). A common reset can attain the lower bound
even when the priors differ. The recognition target here is the terminal
state. Inferring an entire latent trajectory is a different problem.

### What changes with a different recognition law?

The preceding theorem identifies recognition with the actual terminal
filter. For the next comparison, use the definition of
`Observer.transcriptVFE`. Let $a_w$ be a third recognition law dominated
by $q_w$ on actual reports. Holding the data distribution and reference
model fixed leaves the evidence $Q_W(w)$ unchanged. Thus

$$
\mathbb E_P F_Q(W;a_W)-H(P_W)
=D(P_W\|Q_W)+\mathbb E_P D(a_W\|q_W).
$$

Subtract the formula for $a_w=p_w$. The difference is the mean of
$D(a_w\|q_w)-D(p_w\|q_w)$, which can have either sign. For example,
take a single certain report and a fair reference posterior. With actual
posterior concentrated at 0, choosing the fair recognition law lowers
the score by $\log 2$. With actual posterior fair, choosing recognition
concentrated at 0 raises it by $\log 2$. Minimizing this score over
recognition alone targets the reference posterior. The complete-path
balance uses the actual posterior in its terminal term.

## What the sensor learns as the world changes

For a **single** observer write $h$ for the report history before the step.
The [policy tree](../../src/fep_formal/formal/policy_tree.lean) counts
$I(X_{t+1};Y_{t+1}\mid h)$. At each node subtract the posterior entropy
from the predicted entropy. Expand the joint entropy of consecutive states
in both orders. Averaging over histories gives `filter_information_balance`,

$$
\begin{aligned}
&\sum_t I(X_{t+1};Y_{t+1}\mid Y_{1:t})+H(X_n\mid Y_{1:n})\\
&\quad+\sum_t H(X_t\mid X_{t+1},Y_{1:t})\\
&=H(X_0)+\sum_t H(X_{t+1}\mid X_t,Y_{1:t}).
\end{aligned}
$$

A deterministic transition contributes no fresh entropy. With an identity
transition both transition terms vanish and the static bound returns.
Two examples show exactly where stronger readings fail.

* Reveal a fair bit and reset it to another fair bit only if the first
  report is true. The second reading adds half a bit on average. The
  total is $3/2$ bits despite one bit of initial entropy
  (`resetOnTrue_information`).
* Draw independent fair reports and let the second action copy the first
  report into the state. Neither sensor reveals its current state. The
  state path and the report path share one bit through the action
  (`feedback_path_information`).

## Separate lost observations from wrong decisions

For a fine signal $Y$, a garbling $Y\to Z$ and a decoder $d(x\mid z)$,
the logarithmic loss relative to optimal reporting from $Y$ is

$$
\mathbb E[-\log d(X\mid Z)]-H(X\mid Y)
=I(X;Y)-I(X;Z)+\mathbb E_Z D(P_{X\mid Z}\|d_Z).
$$

The first cost belongs to the experiment and the second to the decoder.
`extendedGarbledLogLoss_decomposition` uses native extended KL of two
joint laws for the last term, so it includes a decoder that rules out
a possible state. `extendedGarbledLogLoss_eq_iff` requires a reverse
channel recovering each fine signal distribution on supported states and
a posterior-correct decoder on occupied coarse signals. Recovery is about
distributions, without any promise to reconstruct the particular lost
sample. A perfect bit sensor with a uniform decoder loses $\log 2$ even
without garbling. Declaring a possible bit impossible incurs infinite loss.

## When hard preferences change the optimal policy

A [policy](../../src/fep_formal/formal/efe_policy_selection.lean) is allowed
when every outcome it predicts with positive probability has positive
preference mass. Let $S$ be that set, $\pi$ the original policy prior,
$\gamma>0$ the precision and $G$ the supported expected free energy.
Define $Z=\sum_{a\in S}\pi(a)e^{-\gamma G(a)}$. The finite problem is
feasible exactly when $Z>0$, equivalently $\pi(S)>0$. Then
$Q^*(a)=\mathbf 1_S(a)\pi(a)e^{-\gamma G(a)}/Z$. The theorem
`extendedControlObjective_gap` gives, for every candidate law $Q$,

$$
\mathbb E_Q G_{\rm ext}+\gamma^{-1}D(Q\|\pi)
=-\gamma^{-1}\log Z+\gamma^{-1}D(Q\|Q^*).
$$

The equality includes infinite costs. A candidate may put mass on a
forbidden policy or outside the prior. Nonnegativity and the equality
case of KL give a unique optimum. The value includes the cost of restricting
the **original** prior. Let $m=\pi(S)>0$. The theorem
`hardPolicyPosterior_masked_prior` says that tilting the conditioned
prior $\pi(\cdot\mid S)$ gives **the same optimizer**. Its partition
is $Z/m$. Subtracting the conditioned optimum value from the original
value gives $-\log(m)/\gamma$. This correction vanishes at $m=1$ and is
strictly positive for $0<m<1$.

Give reset and reveal equal prior mass and take precision one. Only false
is preferred. Reset produces false, while reveal reads an unbiased bit.
The totalized real scores are $0$ and $-\log 2$. Tilting those numbers
directly gives reveal probability $2/3$. The extended problem assigns
reveal infinite cost. Reset is certain at the optimum, with value $\log 2$.
With all prior mass on reveal, every candidate has infinite cost.

Replacing each forbidden score by the same finite penalty $t$ gives
`tendsto_hardPolicyPosterior` as $t\to+\infty$ in the feasible case.
In the infeasible case the partition tends to zero and each finite-penalty
posterior remains the original prior. A limit of normalized laws alone
cannot certify feasibility.

### How fast does a finite penalty approximate a hard preference?

The following calculation is an algebraic consequence of the finite
weights. The Lean limit theorem states convergence. The
[three-policy example](../../tests/test_feedback_policy.py) checks the
finite error formula numerically.

Suppose $m>0$. Replacing each forbidden score by $t$ adds
$u=(1-m)e^{-\gamma t}$ to the partition. On allowed policies the
finite-penalty law $Q_t$ equals $ZQ^*/(Z+u)$. On the complement it has
total mass $u/(Z+u)$. Half the sum of absolute differences therefore gives

$$
\operatorname{TV}(Q_t,Q^*)=\frac{u}{Z+u}.
$$

For $0<m<1$ and $0<\varepsilon<1$, the error is at most $\varepsilon$
exactly when

$$
t \geq \gamma^{-1}
\log\!\left(\frac{(1-m)(1-\varepsilon)}{Z\varepsilon}\right).
$$

In the reset-or-reveal example $m=Z=1/2$ and $\gamma=1$. Achieving
1% error requires $t\geq\log 99$. At $m=1$ the error is already zero.
At $m=0$ there is no normalized hard target for this distance.

## Reproduce and challenge the results

From the repository root, build the four modules, check the
[downstream examples](Feedback.lean) and run the independent enumerations.

```sh
(cd lean && lake --wfail build FepSketches.perception_action_loop FepSketches.efe_policy_selection)
(cd lean && lake env lean -DwarningAsError=true ../specs/mathematical-foundations/Feedback.lean)
uv run pytest -q --no-cov tests/test_feedback_*.py
node --test specs/mathematical-foundations/lab/test.mjs
```

The [observer tests](../../tests/test_feedback_information.py) enumerate
all 32 hidden and observed paths for each of eight binary trees under
two pairs of models. The [decision tests](../../tests/test_feedback_decision.py)
vary the sensor, garbling and decoder. The [policy tests](../../tests/test_feedback_policy.py)
check feasibility, the loss identity and the finite penalty limit. These
finite enumerations can reveal a mistaken interpretation or implementation.
The quantified results are the Lean declarations.

## Review contract

| Source owner | Prerequisite | Outcome and first proof to check | Boundary example |
| --- | --- | --- | --- |
| `policy_tree.lean` | Conditional entropy and Bayes reversal | Telescope the one-step entropy change, with both transition entropy terms. Recover the static budget. | A random reset can supply another bit. Feedback can create path dependence with zero sensing gain. |
| `decision_risk.lean` | Sparse KL chain rule and Bayes risk | Factor two normalized joint laws in both orders. Split excess log risk into garbling and decoder costs. | Unused outputs have arbitrary versions. A wrong decoder can lose even when the experiment preserves information. |
| `perception_action_loop.lean` | Two-kernel balance and dependent policy trees | Construct a normalized law on ordered reports. Establish the one-step identity before induction on depth. | A common reset can erase the entire initial discrepancy. |
| `efe_policy_selection.lean` | Finite exponential tilting and native extended KL | Restrict the partition to permitted prior support, prove optimality and take a finite-penalty limit. | An allowed action with zero prior mass cannot make the problem feasible. |

Proceed from the one-step checks to the horizon or optimality result only
when they compile with the pinned toolchain. If domination on visited rows
does not suffice, retain the one-step theorem and record the failed boundary
case before broadening a hypothesis. Convergence to a normalized hard optimum
requires positive surviving mass. No conclusion about convergence of infinite-horizon control
or the dynamics of an organism follows.

Use Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Review the public consumer, axiom output, independent finite enumerations,
generated projections and repository verification logs together. In
particular, ask which conditional variable is being reconstructed and
whether actions can reveal earlier reports in the hidden path.
