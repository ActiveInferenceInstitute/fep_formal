# Preference correction along a finite cascade

The corrected preference in [the single-channel result](preference-correction.md)
preserves every supported one-step policy comparison. Applying that correction
at each stage of a reporting pipeline can cost more than applying it once at
the end. This excess is a **common additive shift** in expected free energy.
It changes neither the ranking nor the normalized Gibbs weights when the
models meet the posterior's support requirements.

## Exact decomposition

Let $G_i:Y_{i-1}\to Y_i$ be finite channels for $1\le i\le d$, $d\ge1$.
Each stage has a deterministic decoder on all positive entries of its rows.
Take an arbitrary preference $q_0$ and define

$$
L(q,G)=\log\sum_y q(y)\exp H(G_y),\qquad
C_G(q)=G\big(q(y)\exp[H(G_y)-L(q,G)]\big).
$$

Here $Gp$ means the output law under input law $p$. Write
$q_i=C_{G_i}(q_{i-1})$, $K_i=G_d\cdots G_i$,
$c=\sum_i L(q_{i-1},G_i)$, and $r=C_{K_1}(q_0)$.
For every $p\ll q_0$, the final law satisfies $K_1p\ll q_d$ and

$$
\mathrm{CE}(K_1p,q_d)-\mathrm{CE}(p,q_0)=c.
$$

[RefinementCascade.lean](RefinementCascade.lean) proves this by induction
in `stagewise`. The decoder preserves the information about the state,
so `stagewise_efe` adds exactly $c$ to the one-step score of any policy with
such a forecast. Neither statement requires all labels to be reachable.

Now test the displayed identity on the tilted forecast defining $r$.
The one-channel KL certificate gives the first equality below. The second
follows by telescoping with the entire remaining channel $K_{i+1}$.

$$
\begin{aligned}
\Delta_d&=c-L(q_0,K_1)=D_{\rm KL}(r\Vert q_d)\\
&=\sum_{i=1}^{d-1}\big[
   L(q_{i-1},G_i)+L(q_i,K_{i+1})-L(q_{i-1},K_i)
   \big].
\end{aligned}
$$

Each bracket is nonnegative by the two-channel result. Lean proves the KL
identity, the sum and its length, and nonnegativity of every entry.
The equality test (`gap_zero_iff_balanced` and `corrected_iff_balanced`) is

* $\Delta_d=0$ iff $r=q_d$.
* Equivalently, for each $i<d$ and $y$ with $q_{i-1}(y)>0$, the entropy
  $H((K_{i+1})_z)$ is constant across $z$ with $G_i(z\mid y)>0$.
  Different parent labels can have different constants.

**A new stage can erase an earlier excess.** Split one label fairly into
two, then split only the second child fairly. The excess is
$\tfrac12\log(9/8)>0$. Now split only the first child's surviving label
fairly. All four terminal probabilities are $1/4$ under both procedures,
so the excess vanishes. Extending the pipeline changes the suffix channels
inside the decomposition. Looking just one stage ahead can give the wrong
equality test.

## Two different growth regimes

**Unbounded width, depth two.** Replace the second split above by a uniform
split into $N\ge1$ labels. Its sibling stays a singleton. The direct
preference is $(1/2,1/(2N),\ldots,1/(2N))$ and the successive preference
is uniform on $N+1$ labels. [RefinementCascadeChecks.lean](RefinementCascadeChecks.lean)
proves the exact gap and gives a finite witness exceeding any prescribed
real $a$ (`exact_gap` and `unbounded`).

$$
\Delta_2=\log((N+1)/2)-\tfrac12\log N>a
\qquad\text{whenever }N>\exp(2(a+\log 2)).
$$

**Fixed width, growing depth.** If each row can emit at most $b\ge1$
labels, `gap_le_width` proves $\Delta_d\le(d-1)\log b$. Each stage costs
at most $\log b$ by restricting each row to its support. The entropy
chain rule makes the direct correction cost at least the first stage's cost.

Here is a paper proof that the asymptotic rate $\log b$ is sharp for
every fixed integer $b\ge2$. Start with one active label. For $k$ levels
split the active label uniformly into $b$ children, keep just one active,
and carry every inactive label forward unchanged. At each of the next
$d-k$ levels split every active descendant $b$ ways and keep all its
children active. Children carry distinct labels, so there is a decoder.

Every row is uniform over its children. The entropy tilt multiplies its
parent mass by its number of children before splitting, so staged correction
maintains uniformity by induction. The direct correction from a singleton
is the ordinary terminal law. It has $b-1$ leaves of mass $b^{-j}$ for each
$1\le j\le k$, together with $b^{d-k}$ leaves of mass $b^{-d}$. Thus

$$
\begin{aligned}
N&=k(b-1)+b^{d-k},\\
H/\log b&=\sum_{j=0}^{k-1} b^{-j}+(d-k)b^{-k},\\
\Delta_d&=\log N-H.
\end{aligned}
$$

The entropy formula sums the probability of making a random split at
each level. Taking $k=\lceil\log_b d\rceil$ gives $H\le3\log b$ and
$N\ge b^{d-k}$. Therefore

$$
(d-\lceil\log_b d\rceil-3)\log b\le\Delta_d\le(d-1)\log b.
$$

Dividing by $d$ proves the sharp rate along this family. The growing-depth
construction and limit above are analytic. The Lean proof covers the
arbitrary-cascade identities, finite upper bound and depth-two divergence.

## Exact finite checks

Run `bash verify_decision_policy.sh` and `python3 -IB check_refinement_cascade.py`
from this directory. The [standard-library check](check_refinement_cascade.py)
uses rational arithmetic. For a uniform-split tree with $H/\log b=a/c$,
it compares $N^c$ with $b^a$, so the equality test has no floating-point
threshold. It enumerates all 2,898 ordered trees with unary or $b$-ary nodes
for widths 2, 3 and 4 through depths 4, 3 and 2 respectively. It finds
88 balanced trees, independently evaluates 105 explicit examples of the
growing-depth family, and checks 2,048 larger cases from the closed formula.
