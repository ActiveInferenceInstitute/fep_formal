# What survives a change in an observation model?

[Lean source](Continuity.lean) · [Replay](verify_continuity.py) · [Free energy conventions](energy-functionals.md) · [Path descent](path-descent.md)

Adding an observation, changing a forecast and changing an estimator
ask different mathematical questions. The following statements specify
exactly which data stay fixed in each comparison. The examples use
natural logarithms.

## When can normalization be postponed?

Fix a finite state set, a unit-mass initial vector $p$ and a realized
sequence of matrices $W_t$. With a row-vector convention put
$u_0=p$, $u_{t+1}=u_tW_t$ and $Z_t=\sum_j u_t(j)$.
If $Z_t>0$ at every prefix through $N$, `Filtering.agree` proves
that normalizing after each extension gives exactly $u_N/Z_N$.

For example, take $p=(1/2,1/2)$ and repeat the diagonal matrix
with entries $1/2,1$. The first normalized vector is $(1/3,2/3)$.
Two steps yield $(1/5,4/5)$, also obtained by normalizing
$(1/8,1/2)$ once. The induction cancels the previous scalar normalizer.
At horizon zero the unit-mass assumption is the entire argument.

The weights can encode the realized action, transition and observation
likelihood. Both procedures must use the same realized weights. The
identity itself does not postulate nonnegative entries. Interpreting
its output as a posterior requires a valid probabilistic model and
supported observations.

## How do sensing and feedback split the path information?

Take positive state, report and joint prefix masses $x_t,y_t,j_t$,
with $j_0=x_0y_0$. Let $b_t$ be the positive intermediate mass after
adding the next state but before adding its report. At each time the
two log ratios satisfy

$$
\underbrace{\log\frac{j_{t+1}/b_t}{y_{t+1}/y_t}}_{\text{sensing}}
+
\underbrace{\log\frac{b_t/j_t}{x_{t+1}/x_t}}_{\text{feedback}}
= \log\frac{j_{t+1}}{x_{t+1}y_{t+1}}
- \log\frac{j_t}{x_ty_t}.
$$

The intermediate mass cancels. Summing from $0$ to $N-1$ gives
`Directed.split`, including the empty sum. The feedback term looks at
reports already observed. The sensing term includes the new state.

For conditional information densities, all these masses must come from
the corresponding prefixes of a single joint law. The theorem checks
one positive path. An expected information decomposition additionally
requires averaging over the compatible paths. The identity alone cannot
identify an interventional effect.

## What limits a change in policy ranking?

For equal-mass vectors define $D(p,q)=\tfrac12\sum_i|p_i-q_i|$.
Centering a score at the midpoint of its range yields
`Robustness.oscillation`. The absolute change of its integral is at most
the score range times $D$. Equal mass matters. For the constant score
one, changing total mass from one to two changes the integral by one
despite zero score range.

For all entries in $[m,M]$ with $m>0$, the tangent inequality for
$z\log z$ and centering give `Robustness.entropyBound`,

$$
|F(q)-F(p)|\le \log(M/m)D(p,q),\qquad F(p)=\sum_i p_i\log p_i.
$$

Here $F$ denotes negative entropy only. The bound has no finite constant
at $m=0$. It makes no infinitesimal approximation.

In the [one-step expected free energy convention](energy-functionals.md),
write $C(y,x,a,d)=F(y)+a\cdot x-d\cdot y$ for predicted outcome
law $y$, predicted state law $x$, likelihood-row entropies $a$ and
preference logits $d$. The common log partition cancels in an action
difference. Begin with uniform preferences and change both forecasts to
a shared new logit vector $d$. The two actions can have different
ambiguity vectors $a,b$, each fixed throughout. Let $A$ be the width of
a common interval containing all entries of $a,b$, and $L$ the width
of the logit interval.

Define $G_0=C(p,x,a,0)-C(u,z,b,0)$ and
$G_1=C(q,x',a,d)-C(v,z',b,d)$. Theorem `Robustness.joint` gives

$$
|G_1-G_0|\le
\log(M/m)\big(D(p,q)+D(u,v)\big)
+ A\big(D(x,x')+D(z,z')\big)+L D(q,v).
$$

All four outcome laws share the positive box. Each vector pair inside
a distance has equal mass. The last term compares the **new** forecasts,
so agreeing predictions remove the preference penalty. If the bound is
strictly smaller than $|G_0|$, the initial strict ranking persists. A
larger bound leaves the sign undecided. Changing an ambiguity vector
within one action would need an additional term.

## Exactly which action gaps can a shared preference reach?

Now keep both forecasts and both ambiguity contributions fixed. Take
any common baseline logits $d_0$ and define the signed expected cost gap
$g=C(p,x,a,d_0)-C(q,z,b,d_0)$. A shared logit increment $d$ changes
the gap to $g+\sum_i d_i(q_i-p_i)$. The normalizer cancels because
both actions use the same preference law. For equal-mass forecasts a
constant shift of every increment also cancels. Thus a range budget
$L\ge 0$ can be expressed as $0\le d_i\le L$ after recentering.

Theorem `Robustness.costRange` gives the entire attainable interval

$$
[g-LD(p,q),\ g+LD(p,q)].
$$

The upper bound alone would not establish attainability. For a desired
target $t$ in that interval with $D(p,q)>0$, put $r=(t-g)/D(p,q)$.
Use $(|r|+r)/2$ wherever $q_i\ge p_i$ and $(|r|-r)/2$ elsewhere.
The common offset contributes zero, and the resulting change equals
$rD(p,q)$ by `Robustness.attain`. Zero forecast entries are allowed.

A tie is attainable exactly when $|g|\le LD(p,q)$. For a strict
initial ranking, `Robustness.reversal` proves that reversal requires
and suffices to have $|g|<LD(p,q)$. With equal forecasts no common
preference can move the gap, even when the ambiguity costs differ.
A zero budget likewise leaves the gap fixed. If the initial gap is
zero the actions already tie, and there is no strict order to reverse.

For example, forecasts $(1/2,1/4,1/4)$ and $(1/4,1/2,1/4)$ have
distance $1/4$. From gap $1/4$ the increment $(1,0,0)$ reaches a tie.
A larger first increment reverses the ranking. Using separate increments
for the two actions breaks the cancellation. In particular, two identical
uniform forecasts have zero distance, but changing just one preference
away from uniform raises that action's risk by a positive KL divergence.

This result concerns the expected cost at fixed predictions. It leaves
the observed variational objective and the choice of future law in a
generalized objective separate. The verifier enumerates every ordered pair
of three-outcome forecasts on the quarter grid, three budgets and three
initial gaps. It compares vertex extrema with the formula and constructs
each reachable tie using exact rational arithmetic.

## Which gain minimizes covariance?

Let $P$ and $R$ be symmetric state and measurement matrices. The observation
matrix $H$ may be rectangular. Set $S=HPH^\top+R$ and

$$
J(K)=(I-KH)P(I-KH)^\top+KRK^\top.
$$

Given a solution of $KS=PH^\top$, `Observation.excess` proves for
every competing gain $L$ that

$$
J(L)-J(K)=(L-K)S(L-K)^\top.
$$

If $S$ is positive semidefinite, `Observation.minimal` orders the
covariances in the positive semidefinite order. Neither inversion nor
a Gaussian assumption is needed for this identity. The equation for
$K$ remains a premise. With $H=0$ and $R=0$, every gain satisfies it
and every gain gives $P$. A singular innovation may therefore prevent
uniqueness.

## How to replay the checks

Use the repository's pinned [Lean toolchain](../../lean/lean-toolchain)
and [Mathlib revision](../../lean/lake-manifest.json). From the repository
root with the Lean dependencies built, run

```sh
python3 -I -B specs/mathematical-foundations/verify_continuity.py
```

The standard-library Python wrapper compiles the complete file in a
temporary directory with warnings as errors. It adds dependency queries
for the remaining declarations, checks all fifteen reports and records
the source digest. The exact scalar and rational examples are regression
controls. They do not substitute for the arbitrary-dimensional proof.
The module is a research supplement outside the topic catalogue.
