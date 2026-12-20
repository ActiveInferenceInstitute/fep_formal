# From finite observation labels to continuous scores

A cell with twice the reference volume can receive twice the preference
mass even when the preference density is constant. That makes a raw mass
score depend on the instrument's bin widths. The correction is to add the
policy's expected log cell volume to its finite expected free energy (EFE).
Both the preference cost and the state information then have quantitative
limits.

## Model and correction

[ObservationLimit.lean](ObservationLimit.lean) uses finite policies and
states, a measured outcome space $(\Omega,\mu)$, a preference density $q$
and a density $k_s$ for each likelihood row. Densities are strictly positive,
integrable and normalized relative to $\mu$. The state forecast $w_a$ for
policy $a$ comes from an initial law and a transition kernel. Its outcome
density is $m_a=\sum_s w_a(s)k_s$. Put

$$
C(f,g)=-\int f\log g\,d\mu,\qquad
D(f\Vert g)=C(f,g)-C(f,f),\qquad
G(a)=C(m_a,q)-\sum_s w_a(s)D(k_s\Vert m_a).
$$

These formulas concern a single prediction step. The information term is
the mean likelihood-to-mixture KL. The theorem hypotheses below ensure
integrability of all displayed log scores. A density specified only up to
null sets needs a representative satisfying the stated pointwise bounds.

For measurable cells $B_i$ that partition the space, let
$v_i=\mu(B_i)\in(0,\infty)$ and $F_i=\int_{B_i}f\,d\mu$. The function
`histogram` constructs a normalized `FiniteLaw` from these integrals.
The finite sensor uses the histograms of $k_s$, and `predictive_histogram`
shows that its prediction is exactly the histogram $M_a$ of $m_a$.
Write $Q$ for the histogram of $q$. Then

$$
C_P(f,g)=-\sum_i F_i\log(G_i/v_i),\qquad
\widehat G_P(a)=G_P^{\rm raw}(a)+\sum_i M_a(i)\log v_i.
$$

Here $G_i$ is the histogram of $g$ and $G_P^{\rm raw}$ is the library's
`expectedFreeEnergy` with preference masses $Q$. The first formula
substitutes a cell average for a pointwise density. The second follows
because the two log-volume terms in a finite KL difference cancel.

An implementation using the ordinary finite policy selector can set its
preference probabilities to $(Q_i/v_i)/Z_P$, where $Z_P=\sum_i Q_i/v_i$.
Its EFE is $\widehat G_P(a)+\log Z_P$. The additive constant cancels from
every posterior weight after normalization. Lean proves this in
`densityModel_score` and `densityModel_posterior`. The library selector's
`FullSupport` contract holds when every predicted state has positive mass.
The Boltzmann formula and the score error below also allow zero state weights.

## Why the approximation converges

Suppose within each cell the oscillation of $\log q$ is at most $u$ and
that of every $\log k_s$ is at most $v$. The error estimates are uniform
in the policy.

| Quantity | Absolute error bound |
| --- | ---: |
| Corrected preference cost | $u$ |
| Mutual information | $2v$ |
| Corrected EFE | $u+2v$ |
| Gibbs log odds, positive prior masses and any real precision $\gamma$ | $2\lvert\gamma\rvert(u+2v)$ |

For $x$ in one cell, every $g(y)$ there lies between $g(x)e^{-u}$ and
$g(x)e^u$ when its log oscillation is bounded by $u$. Integrating over
that cell and dividing by its volume gives the same bounds on the average.
In particular the log density is bounded on each of finitely many cells.
Lean derives integrability of the weighted log score (`cost_integrable`)
and bounds its integral error (`cost_error`). It also identifies
$D(f\Vert g)$ with $\int f\log(f/g)\,d\mu$ (`divergence_integral`).
Summing the multiplicative
inequalities for the likelihood rows shows that their mixture inherits
the same log oscillation. Applying the cost bound twice per row gives
`information_error` via the finite mutual-information identity. The
posterior normalizer cancels in the odds ratio (`odds_error`).

On a pseudometric observation space, suppose $\log q$ is $L$-Lipschitz
and every $\log k_s$ is $B$-Lipschitz. For maximum cell diameter at most
$\delta_n$, the error is at most $(L+2B)\delta_n$. For every sequence with
$\delta_n\to0$, `score_tendsto` and `logOdds_tendsto` prove convergence.
Lean also proves convergence of each posterior probability, including
zeros of the policy prior (`posterior_tendsto`). The theorem
`policyPosterior_tendsto` transfers this limit to the library's finite
selector with normalized cell averages. The finite label type may change
with $n$. The estimate works even when the partitions are not nested.

[ObservationLimitChecks.lean](ObservationLimitChecks.lean) constructs
the Lebesgue grid of $n+1$ half-open intervals on $[0,1)$ and proves the
limit there. Each doubled grid refines the preceding one (`grid_refines`),
and `nested_limit` proves convergence along the iterated doublings.
On the full sequence the raw finite EFE exceeds the corrected score by
$\log(n+1)$, so it tends to $+\infty$ (`raw_diverges`). The explicit
constant-density model satisfies all these hypotheses. Its corrected
score agrees with its continuous score at every resolution.

The measurable-coordinate results pull back the reference
measure, densities and cells together. The corrected cell cost and
continuous score are unchanged under that transport. Choosing a new
reference measure independently changes what the density means.

## Failure of raw log odds on unequal cells

For cell volumes $h/2^{j_i}$, the bias of raw against corrected log odds
for policies $a,b$ is exactly

$$
{}-\gamma\log 2\,\bigl(\mathbb E_{M_a}j-\mathbb E_{M_b}j\bigr).
$$

This is `raw_logOdds_bias`. Equal volumes give a common shift. A shrinking
mesh by itself need not remove the displayed difference.

For a concrete example let $f_c(x)=1+c(2x-1)$ on $[0,1)$, use likelihood
rows $f_{3/4},f_{-3/4}$ and uniform preference. Policies put weights
$5/6$ and $1/6$ on the first state respectively. The resulting densities
are $f_{1/2}$ and $f_{-1/2}$. Reflection exchanges the policies up to null sets and
preserves both continuous terms, so at prior odds $11/10$ the limiting
corrected log odds are $\log(11/10)>0$.

Partition the left half into $2^n$ equal cells and the right half into
$2^{n+1}$ equal cells. The right half has one extra split, with probability
$1/2+c/4$ under $f_c$. The expected depths therefore differ by $1/4$
at every resolution. With $\gamma=1$, raw log odds converge to
$\log(11/10)-\tfrac14\log 2<0$. This specialization uses direct integration
and symmetry. Lean proves the general bias identity and convergence.

## Replay

From the checkout's `lean/` directory, with the pinned dependencies available,
check the module, the interval construction and all public theorem axioms.

```bash
(
  set -e
  lake build FepSketches.active_inference FepSketches.decision_risk FepSketches.controlled_markov
  src=../specs/mathematical-foundations
  out=$(mktemp -d)
  trap 'if test -f "$out/ObservationLimit.olean"; then rm "$out/ObservationLimit.olean"; fi; rmdir "$out"' EXIT
  build_path=$(lake env printenv LEAN_PATH)
  export LEAN_PATH="$out:$build_path"
  lean -DwarningAsError=true -R "$src" -o "$out/ObservationLimit.olean" "$src/ObservationLimit.lean"
  lean -DwarningAsError=true -R "$src" "$src/ObservationLimitChecks.lean"
)
```

The [independent Python calculation](check_observation_limit.py) evaluates
continuous scores using affine-density antiderivatives. It computes the
finite score by outcome KL plus conditional entropy and checks the
normalization, correction, information, error bounds and odds bias. Run
`python3 -IB check_observation_limit.py` beside this note. Its four
families cover 80 grids, 160 policy scores and 320 log-odds comparisons.
At level 9 the example gives raw log odds $-0.077976631$, corrected log
odds $0.095310164$ and continuous log odds $0.095310180$.

The [finite preference correction](preference-correction.md) answers
a different question. It minimizes a worst-case cost increase for
a decodable finite refinement. Here the reference measure is specified
in advance, and the target is convergence to its density-based score.
