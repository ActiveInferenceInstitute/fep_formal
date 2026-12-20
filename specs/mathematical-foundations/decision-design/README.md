# The smallest set of binary decisions that detects information loss

**Moving one posterior by a trillionth can save one test and make the
remaining tests much more sensitive to error.** The five points in
[line.json](examples/line.json) require four tests. In
[near-line.json](examples/near-line.json) a single point moves
$10^{-12}$ of probability from state 3 to state 2. Three tests now
suffice, but even the best three have a worst conditional loss gap of
only $1/2{,}999{,}999{,}999{,}995$. Four ordered cuts still achieve a
gap above $1/11$ on the perturbed points.

## Run the calculation

Use Python 3.11 or later from this directory. The code uses the standard
library and exact rational arithmetic. No installation is needed.

```bash
python3 -B verify.py examples/near-line.json near-line-certificate.json
python3 -B menu.py examples/octagon.json > octagon-certificate.json
python3 -B verify.py examples/octagon.json octagon-certificate.json
python3 -B test_menu.py -v
```

The [supplied certificate](near-line-certificate.json) contains every
candidate partition, witnesses of feasibility or impossibility, and a
minimum menu. The verifier checks it without running the optimizer.

Use a JSON object with a nonempty `posteriors` array. Each report contributes
a probability vector on the same state alphabet. The optional `masses`
array gives the report distribution, uniform by default. Enter fractions
or decimals as strings, and integers as numbers. For example,

```json
{
  "posteriors": [[1, 0], ["1/2", "1/2"], [0, 1]],
  "masses": ["0.25", "0.5", "0.25"]
}
```

The induced joint law is report mass times posterior. The solver removes
zero-mass reports, merges equal posteriors and keeps the first occurrence
order. In the certificate each character of a sign word refers to the
corresponding row of `points`. For a word in `menu`, look up its
`difference` vector $a$ in `cuts`. To make a concrete loss table, set

$$
L(x,1)=\max(a_x,0),\qquad L(x,0)=\max(-a_x,0).
$$

Each action costs between zero and one. A plus sign means action zero is
cheaper. A minus sign means action one is cheaper. With one distinct
occupied posterior, no tests are needed and the margin is undefined.

## What the certificate proves

Fix a prior and sensor. Consider every stochastic post-processing of the
sensor. A binary decision loses value exactly when an output receives
positive contributions from reports with opposite strict rankings. Such
a pair necessarily has different posteriors. Recovery on the prior support
holds precisely when no output mixes different posteriors. Therefore a
menu detects every failure of recovery exactly when **every pair of
distinct occupied posteriors has a strict separator**. To see necessity,
merge only a missed pair. These are the separation criteria formalized
in `FEP.PosteriorSeparation`. The optimization and certificates here are
an independent finite computation.

Let $m$ be the number of distinct occupied beliefs $p_i$ in $d$ states.
The two objectives are ordered.

1. Minimize the number of binary tests covering every unordered pair.
2. At that minimum count, maximize the smallest absolute conditional
   loss gap across **all** tests and **all** occupied beliefs.

A test acts by the linear score $p_i\cdot a$. Every affine score can be
expressed this way since the entries of $p_i$ sum to one. Positive scaling
can put $a$ into the unit box without changing any signs. A tied report
separates no pair in that test. Shifting all scores by a sufficiently
small constant breaks all ties and preserves every existing strict sign,
after which one can rescale. Thus excluding ties leaves the minimum count
unchanged. For a nonempty feasible menu a positive worst gap is attainable,
so tied tests cannot improve the second objective either.

### Why a sign partition is feasible or impossible

Swapping the actions negates the entire sign word. Fixing the first sign
positive and discarding the constant word leaves $2^{m-1}-1$ possibilities.
For each sign word $s$ the linear problem is

$$
\max_{a,\delta}\ \delta
\quad\text{subject to}\quad
{-1}\le a_j\le 1,\qquad s_i(p_i\cdot a)\ge\delta.
$$

For any probability weights $w_i$ and any permitted comparison,

$$
\min_i s_i(p_i\cdot a)
\le \left(\sum_i w_i s_i p_i\right)\cdot a
\le \left\|\sum_i w_i s_i p_i\right\|_1.
$$

The certificate supplies these weights under `dual`. A zero right side
rules out strict separation, and $a=0$ attains zero. For a positive right
side the certificate supplies a comparison attaining that bound. The
verifier needs only the displayed inequality and rational arithmetic to
check optimality, even against real comparisons. For the square, for
instance, opposite corners have the same midpoint. Uniform weights
certify that the alternating sign word `+-+-` is impossible.

[The solver](menu.py) enumerates linear-program bases. In a basis with
$k$ active report inequalities, $d+1-k$ coordinates are at box limits.
The dual weights on the active rows sum to one and make their signed
average vanish in the $k-1$ free coordinates. A nonzero component of
the average forces the corresponding box coordinate to its sign.
The solver tries both endpoints at a zero component, solves the active
equalities by exact elimination and checks all rows. An optimal vertex
can have more tight inequalities than a basis needs. The search tries
all basis choices and allows zero weights. An unresolved sign word
stops the calculation.

### Why no smaller or better menu exists

The solver records the pairs separated by each word as a bit mask.
At a given depth and covered mask, only the largest worst gap matters,
since the next test takes the union of the masks and the minimum of the
gaps. The first depth reaching all pairs gives the optimum count.

[The verifier](verify.py) shares input parsing with the solver. It checks
the complete sign inventory and all inequalities directly. It then
independently branches on an uncovered pair and tries every cut covering
that pair. Every cover must include one such cut. For a submitted menu of
size $k$ and score $b$ it exhausts two searches, for a cover of size at
most $k-1$, and for one of size at most $k$ using only cuts with score
strictly above $b$. Either success rejects the certificate.

## Exact results

| Example | Distinct beliefs | Strict cuts / candidates | Minimum tests | Best worst gap |
| --- | ---: | ---: | ---: | ---: |
| [Repeated belief and unused report](examples/duplicates.json) | 3 | 2 / 3 | 2 | 1/5 |
| [Square](examples/square.json) | 4 | 6 / 7 | 2 | 1/6 |
| [Square with center](examples/center.json) | 5 | 8 / 15 | 3 | 1/11 |
| [Pentagon](examples/pentagon.json) | 5 | 10 / 15 | 3 | 5/27 |
| [Octagon](examples/octagon.json) | 8 | 28 / 127 | 4 | 3/34 |
| [Five pure states](examples/simplex.json) | 5 | 15 / 15 | 3 | 1 |
| [Collinear beliefs](examples/line.json) | 5 | 4 / 15 | 4 | 1/11 |
| [Perturbed line](examples/near-line.json) | 5 | 7 / 15 | 3 | 1/2999999999995 |

For an octagon in convex position, the binary word count alone permits
three tests. Each line can cut at most two adjacent boundary edges, so
all eight edges require at least four tests. The computed menu attains
four. On a line each test can cut only one adjacent interval. On
affinely independent points one can interpolate arbitrary signs, so the
minimum is $\lceil\log_2 m\rceil$. The unit box may require shrinking
the interpolant even when the signs are realizable.

[The tests](test_menu.py) cover all 31 nonempty subsets of the binary
quarter grid and all 63 nonempty subsets of the three-state half grid.
They check all eight examples and reject incorrect primal and dual
witnesses, missing cuts, missed pairs, oversized menus and a suboptimal
margin at the correct count.

## Cost and scope

The inventory already has exponential size in $m$. A conservative bound
on basis and box choices is
$2^d \sum_{k=1}^{\min(m,d+1)}\binom{m}{k}\binom{d}{k-1}$.
Each involves rational elimination on at most $d+1$ variables. A zero
dual bound can trigger a scan of all unresolved words. Cover search
has at most $2^{\binom{m}{2}}$ masks per depth, with at most $m-1$
depths and one possible transition per feasible cut. Large rational
denominators can add substantial cost. Use small inputs.

If the worst gap is $b>0$, perturbing every belief by strictly less
than $b$ in $\ell_1$ preserves all rankings of the chosen tests by
the unit box bound. The objective gives equal importance to rare and
common occupied beliefs. A lower bound on an observed **value loss**
also needs the report masses and routing probabilities. No guarantee
for a different prior, the optimal control policy or a continuous
sensor follows from this finite computation.
