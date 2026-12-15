# When can one preference change beat two fixed actions?

[Interactive example](selector-margin.html) · [Lean proof](SelectorMargin.lean) ·
[Independent Coq development](selector-coq/README.md) ·
[Research question](https://github.com/ActiveInferenceInstitute/fep_formal/issues/401)

Two individually successful preference changes can be incompatible. For the
three-outcome sensor below, each comparison can favor the selector at logit
span 1. Even the best common change then loses at least one comparison by
about 0.152 nats. The smallest span allowing a joint tie is $\log(27/4)$.

## Which forecasts and costs stay fixed?

Start with a finite prior $\mu$ and two transition kernels $P_0,P_1$. A
selector uses action 0 with probability $w(s)$ at initial state $s$. Form
the selected transition **before** marginalizing over $s$.

$$
P_r(s,\cdot)=w(s)P_0(s,\cdot)+(1-w(s))P_1(s,\cdot),\quad
x_k=\mu P_k,\qquad p_k=x_k A,\qquad r=p_r.
$$

Here $A$ is one observation kernel and $k$ ranges over $0,1,r$. The two
fixed actions use the original prior. Conditioning on the observed choice
could change that prior. A state-dependent selector can even put $r$
outside the segment between $p_0$ and $p_1$.

With finite preference logits $u$, minimize the one-step expected free
energy in nats. Let $H$ denote entropy and use $0\log 0=0$.

$$
C_k(u)=-H(p_k)+\sum_s x_k(s)H(A_s)-\langle p_k,u\rangle
+ \log\sum_j e^{u_j}.
$$

The expected ambiguity uses the next-state law and the sensor rows. Even
identical outcome forecasts can have different ambiguities. Neither the
past variational term nor a policy-prior cost enters this comparison.
Changing preferences leaves the transition, selector and sensor fixed.

Put $b_i=C_i(u)-C_r(u)$. The common log partition cancels, so the margins
after one shared increment $d$ are

$$
m_i(d)=C_i(u+d)-C_r(u+d)=b_i+\langle r-p_i,d\rangle .
$$

Positive margins favor the selector. A common shift of every coordinate
of $d$ has zero effect because the laws have equal total mass. Subtracting
the smallest coordinate moves any increment of span at most $L$ into
$[0,L]^n$. An absolute bound $|d_j|\le B$ therefore corresponds to $L=2B$.

## A sharp certificate for the best simultaneous margin

For arbitrary real baselines, normalized finite laws and $L\ge0$,
the following maximum and minimum are attained.

$$
\begin{aligned}
\rho(L)&=\max_{d\in[0,L]^n}\min\{m_0(d),m_1(d)\}\\
&=\min_{0\le t\le 1}\left[t b_0+(1-t)b_1+
 L\,\mathrm{TV}\bigl(r,t p_0+(1-t)p_1\bigr)\right].
\end{aligned}
$$

The optimizing $t$ prices the two comparisons. It has no required
relationship to the selector probabilities $w(s)$. Total variation is
half the sum of absolute mass differences.

1. **Bound every feasible vector.** The smaller margin is at most the
   $t$-weighted mean. Write $c_j=r_j-tp_{0j}-(1-t)p_{1j}$. The weighted
   mean is largest at $d_j=L$ for $c_j>0$ and $d_j=0$ for $c_j<0$.
   Since $\sum_j c_j=0$, the sum of positive coefficients equals TV.
2. **Find a candidate weight.** Include 0, 1 and every in-range crossing
   $(r_j-p_{1j})/(p_{0j}-p_{1j})$ with a nonzero denominator. Between
   consecutive weights the signs are constant, so one corner maximizes
   the weighted margin throughout the closed interval. The dual is affine
   there. A minimizing endpoint always exists, including on flat segments.
3. **Construct the common vector.** At a minimizing interior weight, the
   maximizing corner from the left has $m_0-m_1\le0$ and the one from
   the right has $m_0-m_1\ge0$. These differences are the slopes of the
   affine pieces. Interpolating the two corners until the margins agree
   preserves feasibility and weighted optimality. A zero difference already
   suffices. At 0 the right corner has $m_0\ge m_1$ and attains the bound
   $m_1$. At 1 the left corner attains $m_0$. This proves equality.

A single change wins strictly exactly when $\rho(L)>0$. At zero, weak
improvement is attainable and at least one comparison is tight at every
optimum. To win for **every** allowed change one must instead have

$$
\min_{i=0,1}\{b_i-L\,\mathrm{TV}(r,p_i)\}>0.
$$

Each individual worst case is attained by reversing the sign rule. Universal
quantification distributes over the two comparisons. Existence of a
winning change does not. Both formulas include identical laws, zero masses,
repeated crossings and $L=0$.

## A sensor that separates the two questions

Take two equally probable starting states and three next states emitting
$u_*=(1/3,1/3,1/3)$, $e_0=(1,0,0)$ and $e_1=(0,1,0)$.

| Starting state | Action 0 | Action 1 | Selected emission |
| --- | --- | --- | --- |
| First | $u_*$ | $e_1$ | $u_*$ via action 0 |
| Second | $e_0$ | $u_*$ | $u_*$ via action 1 |

Thus $p_0=(2/3,1/6,1/6)$, $p_1=(1/6,2/3,1/6)$ and $r=u_*$.
The selected ambiguity is $\log 3$ and each fixed ambiguity is half of it.
At neutral preferences both baselines are $b=(\log 2)/3-(\log 3)/2$.

| Goal | One optimal increment | Best margin |
| --- | --- | --- |
| Beat action 0 alone | $(0,L,L)$ | $b+L/3$ |
| Beat action 1 alone | $(L,0,L)$ | $b+L/3$ |
| Beat both | $(0,0,L)$ | $b+L/6$ |

For every $t$ in $[1/3,2/3]$ the first two coefficients are nonpositive
and the third is $1/6$. The last row attains the resulting upper bound.
At $L=1$ each separate test says yes and the common test says no.
At $L=2$ the displayed common vector wins. The [interactive
example](selector-margin.html) plots every attainable pair as a polygon.
Use **Exact joint tie** to inspect the boundary.

## When does the independent-coin formula apply?

Suppose $r=w p_0+(1-w)p_1$ for $0<w<1$ and the selected ambiguity also
equals the same weighted mean of the fixed ambiguities. Then the selected
cost coincides with the [hidden coin](hidden-transition.md) cost. Writing
$J=H(r)-wH(p_0)-(1-w)H(p_1)$, a fixed increment wins exactly when
$-J/(1-w)<C_0(u+d)-C_1(u+d)<J/w$. The Lean results `coin` and
`coinUniform` recover the corresponding existence and universal tests.
A constant selector satisfies both premises. A predictive mixture alone
establishes only the first.

## Varying the allowed span

The [budget theorem](selector-budget/README.md) uses this attained value
at each span. The [interactive comparison](selector-budget/index.html)
separates strict success from contact and shows when further freedom
ceases to improve the worst margin. The [binary observation example](selector-budget/sensor.md)
realizes both outcomes with identical selected forecasts.

## How to reproduce each result

From the repository root, use the pinned Lean and Mathlib checkout.

```sh
(cd lean && lake --wfail build FepSketches.finite_information \
  Mathlib.LinearAlgebra.Matrix.PosDef Mathlib.Analysis.Complex.ExponentialBounds \
  Mathlib.Tactic.FinCases)
python3 -IB specs/mathematical-foundations/verify_selector_margin.py
python3 -IB specs/mathematical-foundations/verify_selector_examples.py
```

The [Lean checker](verify_selector_margin.py) rebuilds the local imports with
warnings as errors and reports the axioms for each theorem. In
[SelectorMargin.lean](SelectorMargin.lean), `certificate` and `minimax`
establish attainment, `contact` handles a tie, and `uniformSpan` handles
all increments. Theorems `scientific` and `selector` connect the abstract
problem to the one-step score and the state-dependent kernel.
[SelectorExample.lean](SelectorExample.lean) constructs the kernels above
and proves the forecasts, entropies, logarithm bounds, individual optima,
joint optimum and strict threshold. Its theorem `obstruction` gives the
two budget comparisons without numerical rounding.

The [rational replay](verify_selector_examples.py) checks each returned vector
and dual bound. For 5,832 cases it projects cube vertices into the margin
plane and intersects all pairs with the diagonal. The counts are 2,718
positive, 1,566 zero and 1,548 negative. Separate optima give 54 false
positives. A second grid of 3,888 cases uses only original vertices and
edge intersections. Cutting a cube by the tie plane introduces vertices
only on edges, and each remaining half has an affine objective. These
arbitrary baselines test algebra without asserting physical realizability.

For the sensor, the replay computes entropy coefficients from the emission
laws. For $n=2,3$ it bounds $\log n$ by summing $2z^k/k$ for odd $k$
through 35 with $z=(n-1)/(n+1)$. The remaining positive terms sum to at
most $2z^{37}/(37(1-z^2))$. This gives $-0.319<b<-0.318$. Three negative
controls reject a reversed cost difference, omission of interior weights
and two separately optimized preferences.

The [Coq replay](selector-coq/README.md) checks a separate development.
These are research supplements outside the topic catalog. The two proof
systems have distinct encodings and assumptions. Neither a verified
translation nor a new catalog certification follows from these runs.
