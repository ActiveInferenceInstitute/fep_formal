# Sharp preference bounds for noisy parity

How far may a joint preference move before two separate report scores
can beat one joint score? The answer depends on whether the preference
marginals can move too. The [report grouping identity](report-grouping.md)
compares the two scores at a common path law. Here we can compute the
whole interval of possible differences, including every interior point.

The [variable-noise proof](variable-noise/README.md) recovers these
cutoffs at a flip probability of 1/4 and shows how both thresholds change
as the noise moves from deterministic flips to a fair coin.

## The same forecast in two experiments

Let $X,Y$ be independent fair bits. An independent bit $N$ is one with
probability $1/4$. Put $Z=X\oplus Y\oplus N$. Given the hidden bit $X$,
the two reports have the following joint probabilities.

| Hidden bit | 00 | 01 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: |
| 0 | 3/8 | 1/8 | 1/8 | 3/8 |
| 1 | 1/8 | 3/8 | 3/8 | 1/8 |
| Fair mixture | 1/4 | 1/4 | 1/4 | 1/4 |

For a report $W$ and positive preference $f$, use natural logarithms and
unit weights. Define $B(W;f)=D_{\rm KL}(P_W\Vert f)+H(W\mid X)$.
Keep both separate preferences uniform. The joint preference $e$ is
normalized, with ratios $a,b,c,d$ equal to four times its four entries
in the order shown. Impose $1/U\le v\le U$ on each ratio $v$, for $U\ge1$.

* **Free marginals** allow every such joint law.
* **Fixed marginals** additionally require each row and column of $e$
  to sum to $1/2$.

Both experiments use the same predictor and separate preferences.
A common path cost cancels. The difference $\Delta$ is the sum of the
separate costs minus the joint cost. A positive value favors grouping.

[PreferenceChannel.lean](PreferenceChannel.lean) evaluates these costs
from normalized finite laws. The two separate costs each equal $\log 2$.
The joint conditional entropy is $\log 2+H_{\rm Bern}(1/4)$. Its KL
term is $-\log(abcd)/4$. Thus

$$
4\Delta=\log\big((27/16)abcd\big).
$$

## A direct bound without enumerating vertices

Since the arithmetic mean is one, the product is at most one. The
uniform preference attains that value. To find the lower bound,
write $\ell=1/U$ and subtract $\ell$ from each ratio. The remainders
$x_i$ lie between zero and $M=U-\ell$ and sum to $S=4-4\ell$.

The pair sum satisfies $\sum_{i<j} x_i x_j \ge M(S-M)$. To see this,
add the last remainder $w$ to a partial sum $s$. If $s\le M$,
then $sw-M(s+w-M)=(M-s)(M-w)\ge0$. If $s\ge M$, use the previous
pair bound and $sw\ge Mw$. Dropping the nonnegative cubic and quartic
remainder terms from the product now gives

$$
abcd\ \ge\ \ell^3(\ell+S)+\ell^2\max\{0,M(S-M)\}.
$$

[PreferenceBounds.lean](PreferenceBounds.lean) proves both component
inequalities and constructs the following witnesses. Every row gives
a normalized table at every indicated bound.

| Marginals | Bound | Minimizing ratios | Least product |
| --- | --- | --- | --- |
| Free | $1\le U\le3$ | $(U,4-U-2\ell,\ell,\ell)$ | $(4-U-2\ell)/U$ |
| Free | $U>3$ | $(4-3\ell,\ell,\ell,\ell)$ | $(4-3\ell)/U^3$ |
| Fixed | $U\ge1$ | $(\ell,2-\ell,2-\ell,\ell)$ | $[(2-\ell)/U]^2$ |

For fixed marginals the ratios have the form $(a,2-a,2-a,a)$.
The square root of their product exceeds or equals
$\ell(2-\ell)$ because $(a-\ell)(2-a-\ell)\ge0$.
Both free formulas agree at three. At one, all witnesses are uniform.

## Ties and strict reversals

For least product $m$, the exact interval is
$[\log(27m/16)/4,\log(27/16)/4]$. Interpolating each minimizing ratio
toward one preserves normalization, the box and any fixed margins.
The continuous logarithm on this positive segment takes every value
between its endpoints. This step is important because finding two
extrema alone does not prove a tie is feasible.

[PreferenceThresholds.lean](PreferenceThresholds.lean) compares $m$
with $16/27$. With $x=1-1/U$, the first free branch is $1-2x^2$,
and the fixed branch is $(1-x^2)^2$. The first ties are

$$
U_{\rm free}=(54+3\sqrt{66})/43,\qquad
U_{\rm fixed}=1/(1-\sqrt{1-4/\sqrt{27}}).
$$

[PreferenceCosts.lean](PreferenceCosts.lean) quantifies over the joint
laws themselves. The theorem `cost_range` proves both directions of
interval membership. Theorems `tie_iff` and `reversal_iff` show that
some preference yields a tie at or above the cutoff and that a strict
reversal requires exceeding it. The theorem `distinct_experiments`
separates the two experiments at $U=19/10$ using exact arithmetic.
Uniform preferences still favor grouping for every allowed $U$.
The comparison is specific to this channel and these fixed scores.
Optimizing the hidden law would be a different experiment.

## Reproduce the proof and the numerical controls

From the repository root with the pinned Lean workspace and Python 3.11
or later, run the [verification script](verify_preference_bounds.sh).

```bash
bash specs/mathematical-foundations/verify_preference_bounds.sh
```

The script builds the finite-information dependency and checks the four
modules with warnings treated as errors. It prints the axiom dependencies
for all 33 public theorems. The [independent controls](verify_preference_bounds.py)
start from the eight elementary events. Rational arithmetic checks 4,393
distinct vertices counted across 701 bounds from 1 to 8 and 15,422 points
on the two families of segments, including their endpoints. Direct KL
and entropy calculations agree with the log product to an absolute
tolerance of $2\times10^{-15}$ nats. The grid is a numerical cross-check.
The Lean result covers every real $U\ge1$.
