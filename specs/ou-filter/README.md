# How much does the first variance matter?

Consider a sensor that measures a moving scalar state with unit noise variance.
Two observers can start with very different uncertainty. After the first
measurement, each prediction and update reduces their variance difference by
a factor of at most **1/25** in the [Q7 model](../gnn-bridge-q7-continuous-ou-proof/README.md).
After five such steps, a difference of one has fallen below $1.1\times10^{-7}$.
This statement holds for every observation sequence because the variance
recursion does not depend on the observed values.

## Try the four sequences

From the repository root, use the Python standard library to check the
[recorded values](results.json) and create an offline interactive page.
Choose a fresh output filename. Open the file in a browser, select a prior
and move the slider or use the arrow keys. The table shows the two estimates,
their variances and the excess free energy at each observation.

```sh
python3 -I -B specs/ou-filter/verify.py --html OU-Filter.html
python3 -I -B specs/ou-filter/test_filter.py
```

Start with the narrow prior at observation three. The observer that skips
prediction treats the state as constant. It has become overconfident while
the process has had time to move. Under the moving-state model the cost of
its belief is **1.4051 nats** above the optimum at that observation. The
initial update agrees in all four cases. All 20 later comparisons favor
prediction. These are four fixed, generated test sequences.

## Variance recurrence and Lean results

Write $a=e^{-1}$ and $q=1-a^2$. The initial variance $v\geq0$ first becomes
$U(v)=v/(1+v)$. Each subsequent step applies $f(v)=U(a^2v+q)$. Subtracting
two updates gives

$$
f(v)-f(w)=\frac{a^2(v-w)}{(1+q+a^2v)(1+q+a^2w)} .
$$

Both denominators are at least $1+q$. For $0<a<1$ and $q\geq0$ this yields
a strict contraction with factor $a^2/(1+q)^2$. The [proof](OUVariance.lean)
separates three statements.

| Result | Assumptions and conclusion |
| --- | --- |
| `iterate_bound`, `Q7.contraction_factor` | On nonnegative variances, raise the contraction factor to the number of transitions. The selected OU factor is at most $1/25$. |
| `Q7.decoded_variance_bound` | Replace $a,q$ by the exact dyadic values stored in Q7. Starting from the same first update, the variance changes by at most $1/(3\cdot10^{17})$ at any horizon in real arithmetic. |
| `Q7.record_bound` | If the initial error and each local residual on the decoded recurrence are at most $10^{-16}$ and earlier values lie in $[0,1]$, the final error against the ideal recurrence is at most $1.1\times10^{-16}$. |

For the second bound, the prediction error is affine in the previous variance.
The first update confines it to the unit interval, so the two endpoint
estimates control every subsequent step. For the third bound, [the checker](verify.py)
reads each binary64 variance as an exact ratio and verifies all four initial and
20 local residuals. A regression test changes 0.5 by one representable step
and checks that the stricter local budget catches it. Lean proves the
implication. The Python check supplies its numerical premises for this
record. No uniform roundoff guarantee for JAX, posterior means, or other
models follows.

Build the repository's [pinned Lean environment](../../AGENTS.md#required-checks)
first. Then compile the unchanged Q7 probe in a temporary directory, build the
new theorems with warnings treated as errors and check the [axiom list](Audit.lean).

```sh
(cd lean && lake build FepSketches && lake env python3 -I -B ../specs/ou-filter/native.py)
```

## Independent posterior and free energy calculations

The process starts with mean $m_0$ and variance $v_0$. It follows
$x_{i+1}=ax_i+\epsilon_i$ and $y_i=x_i+\eta_i$ with independent centered
Gaussian innovations of variances $q$ and one, independent of $x_0$.
At a prefix ending in $t$ the latent vector has mean $m_i=a^im_0$ and covariance

$$
C_{ij}=a^{|i-j|}+(v_0-1)a^{i+j}.
$$

The initial state contributes $v_0a^{i+j}$ and the transition noises contribute
$a^{|i-j|}-a^{i+j}$. Add the identity for measurement noise. Let $c$ denote
the last column of $C$ and solve $(C+I)w=c$. Conditional mean and variance
are $m_t+w^T(y-m)$ and $C_{tt}-w^Tc$. [The measurement script](measure.py)
uses 75-digit decimal arithmetic for this direct solve. [The replay](verify.py)
independently uses 95-digit precision and sequential updates. The largest
absolute discrepancies between JAX and the direct calculation were
$1.50\times10^{-16}$ in mean and $1.02\times10^{-16}$ in variance, rounded up.

Use the same dynamic predictive prior $p^-$ and observation to score any belief
$b$ with $F(b)=E_b[\log b(x)-\log p^-(x)-\log p(y_t|x)]$. Bayes' rule gives
$F(b)-F(p)=D_{\mathrm{KL}}(b\Vert p)$ for the exact current posterior $p$.
For $b=N(u,s)$ and $p=N(m,v)$ with variances $s,v$, the excess is

$$
\frac12\left[\log(v/s)+\frac{s+(u-m)^2}{v}-1\right].
$$

The replay independently subtracts the two variational objectives. This
comparison concerns the current marginal. Summing these gaps would double
count information across prefixes and does not give a path divergence.

## Reproduce the measurements

The [one-observation fixture](../gnn-bridge-q7-continuous-ou-proof/fixtures/continuous_ou_jax.py)
belongs to [this source pair](../../.github/GNN.md). Two direct executions
with seed 42 check the update alone. The experiment separately calls its
unchanged `kalman_step` function on each sequence. It passes `first=True`
only at initialization, or throughout for the constant-state control. This
study preserves the original [execution record](../gnn-runner-execution/README.md)
and the Q7 receipt. The [runtime inventory](environment.json) records the CPU
run with JAX 0.12.1, 64-bit arithmetic and the measured script hashes.

Set `GNN` to a checkout of the [paired revision](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/tree/aaa19769b84a40b455e90c4f8796a10da1b05242).
Use its frozen environment and a fresh output directory. The verifier checks
the fixed design and fails if the local variance budget is exceeded, even
when a platform meets the looser $10^{-12}$ diagnostic tolerance.

```sh
(cd "$GNN" && UV_PYTHON=3.14 uv sync --frozen --extra dev)
"$GNN/.venv/bin/python" -I -B specs/ou-filter/measure.py \
  specs/gnn-bridge-q7-continuous-ou-proof/fixtures/continuous_ou_jax.py ou-run
python3 -I -B specs/ou-filter/verify.py ou-run/results.json
```
