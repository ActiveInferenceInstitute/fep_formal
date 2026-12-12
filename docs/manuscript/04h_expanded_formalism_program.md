# Expanded Formalism Program {#sec:expanded_formalism_program}

The first expansion from {{base_topic_count}} to {{topics_before_second_expansion}} topics is organized around {{expansion_first_families}} theorem families rather than a
flat list of adjacent vocabulary. Each family has one reusable formal owner,
{{expansion_family_size}} topic-scoped projections, a nontrivial finite or measure-theoretic
witness, and at least one bridge to an earlier declaration. This organization
matters mathematically: a normalization lemma, a variational equality, a
contraction theorem, and a path-space identity answer different questions even
when all four are described informally as "free-energy minimization."

## Bayesian inversion at two proof scales

The measure-theoretic layer starts from absolute continuity. For measures
$\mu\ll\nu$, the Radon--Nikodym derivative reconstructs the dominated measure,

$$
\nu\!\left[\frac{\mathrm d\mu}{\mathrm d\nu}\right]=\mu.
$$ {#eq:expansion_rn_reconstruction}

Posterior kernels then reconstruct the swapped prior--likelihood joint and,
over standard Borel spaces, a conditional kernel disintegrates its joint
measure [@rokhlin1949fundamental]. These are almost-everywhere statements with explicit finiteness and
measurability premises. The finite layer has a different support boundary: at
an evidence atom $y$ with positive predictive mass,

$$
q(x\mid y)\,q(y)=p(x)\,k(y\mid x).
$$ {#eq:expansion_finite_bayes}

The development keeps those two carriers connected without pretending that a
finite pointwise quotient [@eq:expansion_finite_bayes] proves unrestricted regular conditional probability.

## Variational duality and information bounds

For a finite reference law $p$ with full support and a bounded potential $f$,
the Gibbs variational identity has an explicit optimizer
$q_f(x)\propto p(x)e^{f(x)}$:

$$
\log\sum_x p(x)e^{f(x)}
=\sum_x q_f(x)f(x)-D_{\mathrm{KL}}(q_f\Vert p).
$$ {#eq:expansion_gibbs_variational}

This finite equality [@eq:expansion_gibbs_variational] is the proof-relevant specialization of the variational
formula associated with Donsker and Varadhan [@donsker1975asymptotic]. It is
not an asymptotic large-deviation theorem. The same family treats coordinate
ELBO decomposition, mean-field coordinate minimization, channel data
processing, and rate--distortion weak duality. Its importance-weighted row
fixes a positive sample count and proves the Jensen lower bound for the product
proposal law; it does not inherit neural-network or estimator-quality claims
from the IWAE application [@burda2016importance].

### What feasibility determines {#sec:affine_information_projection}

Suppose a positive reference law $r$ on a finite set must be adjusted
to match moments $\mathbb E_p T_j=b_j$. Let $S$ contain every atom
that receives positive mass under **some** feasible law. Averages
preserve the moments, so averaging one witness per atom of $S$ gives
a feasible law positive throughout $S$. This identifies the face on
which finite multipliers can work.

Given feasibility, `FEP.VariationalDuality.affine_moment_projection`
constructs a law $p^\star$ with support exactly $S$. On $S$ it satisfies
$\log(p^\star/r)=a+\sum_j c_j(T_j-b_j)$. The expectation of this
expression is $a$ under every feasible law $p$, including $p^\star$.
Splitting the log ratio therefore gives

$$
D(p\Vert r)=D(p\Vert p^\star)+D(p^\star\Vert r).
$$ {#eq:affine_face_projection}

This proves uniqueness of the minimizing law even when the multipliers
are ambiguous. For a uniform reference on $00,01,10,11$, impose bit
means $1/3$ and $1/4$. The independent product has masses
$(1/2,1/6,1/4,1/12)$ and its log ratio is affine in the two bits.
Repeating the first constraint allows its coefficient to be shared
between two multipliers. Setting the first mean to zero instead forces
$(3/4,1/4,0,0)$. No finite exponential tilt of the original positive
reference can remove those last two atoms. The restriction to $S$
in [@eq:affine_face_projection] accommodates this case.

## Control, planning, and temporal inference

The controlled-kernel family distinguishes a normalized action-conditioned
transition from a policy theorem. A finite belief index interprets each
reachable node as a normalized state law, so finite-horizon belief-state
reduction never asserts that the entire real probability simplex is finite.
The soft Bellman and desirability recursions expose the passive dynamics,
temperature, terminal value, and KL control cost used by linearly solvable
control [@todorov2006linearly] and path-integral control [@kappen2005path]. A
separate sophisticated expected-free-energy recursion permits future
observations to change a later action; an open-loop rollout is not accepted as
a substitute.

The temporal family proves forward filtering, backward information messages,
forward--backward smoothing, and smoothing normalization for a finite hidden
Markov model. These equations share the sum--product structure underlying the
classical finite-chain inference literature [@baum1970maximization], but the
formal statements concern exact finite recursions rather than parameter
learning or asymptotic identification. A one-step normalized variational
update, a two-level predictive factorization, and model-averaged prediction
complete the family.

### Why the initial law matters in path control {#sec:path_control_initial}

Let $R$ start from $\mu$ and follow finite transition matrices
$K_0,\ldots,K_{n-1}$. To weight each path by $\prod_{t=0}^n g_t(X_t)$
with $g_t\geq0$, set $h_n=g_n$ and compute backwards

$$
b_t(x)=\sum_y K_t(x,y)h_{t+1}(y),\qquad
h_t(x)=g_t(x)b_t(x),\qquad Z=\mathbb E_\mu h_0.
$$ {#eq:path_backward_messages}

For $b_t(x)>0$, use the new transition
$K_t^\star(x,y)=K_t(x,y)h_{t+1}(y)/b_t(x)$. When the denominator
vanishes, any stochastic row works. In both cases
$b_t(x)K_t^\star(x,y)=K_t(x,y)h_{t+1}(y)$, since the nonnegative
terms on the right sum to $b_t(x)$. Multiplication along the path now
telescopes without canceling zeros. For $Z>0$, starting at $\mu h_0/Z$
gives the weighted path law, independently of the choices on null rows
(`WeightedPath.smooth_mass` and `row_fallback_invariant` in
`FEP.TemporalInference`).

For example, start at zero, draw a fair bit, copy it twice and require
the last bit to be one. Then $Z=1/2$. The all-zero path once had mass
$1/2$ and now has mass zero, regardless of the fallback. An
identically zero terminal weight makes $Z=0$ and precludes
normalization.

For control, take finite costs $c_t$, temperature $\tau>0$ and
$g_t=\exp(-c_t/\tau)$. All messages are positive. Keep the initial law
$\mu$ and use the new rows to define $Q^\star$. Write
$C=\sum_{t=0}^n c_t(X_t)$ and $V_t=-\tau\log h_t$. The path likelihood
ratio is $e^{-C/\tau}/h_0(X_0)$ on the support of $R$. Taking logs
and averaging under any $Q\ll R$ with initial law $\mu$ gives

$$
\mathbb E_Q C+\tau D(Q\Vert R)-\mathbb E_\mu V_0
  =\tau D(Q\Vert Q^\star).
$$ {#eq:fixed_initial_path_gap}

The competitor can depend on its whole past. Equality in the lower
bound singles out a path law, while controllers can still disagree on
unreachable rows. The one-step version, `WeightedPath.bellman`, gives
the row optimizer with residual $\tau D(q\Vert K_t^\star(x,\cdot))$
for each admissible next-state law $q$.

Set $\tau=1$, charge zero initially and assign terminal costs
$(0,\log 3)$. A fair transition becomes $(3/4,1/4)$ at value
$\log(3/2)$. With a fair initial bit and identity dynamics the path is
fixed once the bit is drawn. The optimum is then $(\log 3)/2$.
Global normalization would reweight the initial bit to $(3/4,1/4)$,
violating the constraint in [@eq:fixed_initial_path_gap].

### Prescribing both endpoints {#sec:finite_bridge_scaling}

Now prescribe positive marginal laws $a,b$ for the endpoints of a
path of at least one step. Its reference endpoint table
$r_{ij}=R(X_0=i,X_n=j)$ must be strictly positive here. Individual
intermediate transitions may vanish. For a coupling $\gamma$ of $a,b$,
define the lift

$$
Q_\gamma(\omega)=R(\omega)\frac{\gamma_{ij}}{r_{ij}},
\qquad (i,j)=(\omega_0,\omega_n).
$$ {#eq:conditional_bridge_lift}

The lift retains the reference conditional law given each occupied
endpoint pair. Apply [@eq:finite_recovery_gap] to the endpoint map.
Any other supported path law with the same coupling pays the additional
mean conditional KL. Hence the path problem reduces to minimizing
$D(\gamma\Vert r)$. The product $a\otimes b$ is a positive feasible
witness. Using row and column indicators in [@eq:affine_face_projection]
gives $\gamma^\star_{ij}=u_i r_{ij}v_j$ with positive factors, unique
up to $u\mapsto cu,\ v\mapsto v/c$ for $c>0$. By
[@eq:path_backward_messages] the optimal lift $Q_{\gamma^\star}$ is
Markov, with initial law $a$ and terminal weight $v$. The theorems `Bridge.bridge_minimum` and
`Bridge.markov_realization` thus connect minimization over all supported
laws to one explicit Markov realization.

Start a fair bit and flip it with successive probabilities $1/6$ and
$1/4$. Take $a=(5,8)/13$ and $b=(8,5)/13$. The reference, the first
row adjustment and the minimizing coupling are

$$
r=\frac16\begin{pmatrix}2&1\\1&2\end{pmatrix},\qquad
\gamma_1=\frac1{39}\begin{pmatrix}10&5\\8&16\end{pmatrix},\qquad
\gamma^\star=\frac1{13}\begin{pmatrix}4&1\\4&4\end{pmatrix}.
$$ {#eq:bridge_bit_tables}

In [@eq:bridge_bit_tables] the first column of $\gamma_1$ sums to
$6/13$, still short of $8/13$.
For the last matrix one can check $u=(6,12)/13$ and $v=(2,1)$
directly. Given two zero endpoints, the middle bit equals one with
probability $\bigl((1/2)(1/6)(1/4)\bigr)/(2/6)=1/16$. The factor in
[@eq:conditional_bridge_lift] cancels on this event, preserving the
same conditional probability.

Alternately multiply each row by its target-to-current mass ratio,
then do the same for columns. Each step removes exactly
$D(\gamma_{k+1}\Vert\gamma_k)$ from the divergence of any feasible
coupling to the iterate. To prove convergence, write an iterate relative
to $\gamma^\star$ as an entrywise ratio of column and row factors.
The row update averages column factors under the conditional rows of
$\gamma^\star$. Each row gives a fixed column at least some common
weight $\delta>0$, so these averages span at most $1-\delta$ times
the previous range. The column update takes weighted harmonic means
inside the new range. Both half-steps therefore approach the same table
(`Sinkhorn.tendsto_tv`). Lifting preserves total variation exactly,
since the endpoint classes are disjoint (`Bridge.lift_tv`). On a
positive diagonal with all other entries zero, unequal positive targets
instead force a cycle between the two target diagonals. Every divisor
is positive, yet no supported coupling exists.

## Causal blankets and predictive coding

Causal statements use an ordered finite factorization with named parent sets
and intervention kernels. The local Markov theorem is therefore proved for
that carrier only. An intervention witness changes a descendant while leaving
a named non-descendant invariant. It does not claim general graphical
d-separation or observational identifiability. This scoped construction is
kept distinct from causal blankets defined through dynamical sufficient
statistics [@rosas2020causal] and from the conditional-independence blanket
carrier used elsewhere in the catalog. This distinction also prevents the
finite intervention carrier from inheriting the stationary-diffusion claims of
Bayesian mechanics [@dacosta2021stationary].

Predictive coding is represented by an explicit precision-weighted quadratic
energy, its prediction-error gradient, a finite-jet shift, and a truncated
generalized-filtering correction equation. Under the maintained quadratic
curvature and step-size hypotheses, the correction decreases the energy. The
formal target is thus a named finite update, not the claim that every neural
implementation performs the hierarchical inference proposed in predictive
coding accounts [@friston2009predictive].

## Path thermodynamics and geometric optimization

The path-space family constructs normalized forward and reversed finite path
laws before defining entropy production as their KL divergence. Detailed and
integral fluctuation identities are then consequences of an explicit path-law
ratio, while the Jarzynski [@jarzynski1997nonequilibrium] and Crooks
[@crooks1999entropy] rows state the work, inverse-temperature, and normalization
assumptions needed for their finite forms. The one-step reversible-chain identity has a finite extension
that separates relaxation from persistent stationary currents
[@sec:sampled_currents]. Both comparisons require an explicit choice
of reverse experiment.

The geometric family moves from one-dimensional Bernoulli witnesses to a
finite categorical score model. Fisher positivity is restricted to simplex
tangents; Cramér--Rao states unbiasedness and score regularity; natural-gradient
equivariance requires an invertible full-rank chart; and the Bregman
Pythagorean law names its affine projection and minimizer. These hypotheses
are the formal content that a generic appeal to information geometry
[@amari1998natural; @amari2016information] would otherwise hide.

## Collective inference, dynamics, and learning

Collective inference begins with product generative laws and proves exactly
when VFE and EFE add. The unit-weight product-of-experts pool has its own
positive normalizer; it is not mislabeled as the half-exponent construction of
an equal-weight logarithmic opinion pool.
Consensus uses a stochastic averaging kernel with an explicit strict
contraction coefficient, so convergence follows from a geometric bound rather
than from the word "consensus." A shared finite-dynamics foundation proves
Chapman--Kolmogorov composition, invariance and reversibility under powers,
Dobrushin-bound multiplication, total-variation contraction, and
master-equation mass conservation for the same normalized carrier.
The collective interpretation is motivated by explicitly modeled multiagent
systems [@heins2022spin; @friston2024federated], while the contraction theorem
uses the narrower stochastic-consensus mathematics reviewed by
[@olfatisaber2007consensus]. The formal result therefore establishes neither
an emergent group agent nor a shared generative model unless those structures
are supplied as hypotheses.

The learning family separates concentration from Bayesian algebra. It proves
a sub-Gaussian empirical-mean tail bound, a simultaneous finite-alphabet
frequency bound, and a finite-hypothesis PAC-Bayes loss-gap bound in the
lineage of McAllester's PAC-Bayesian guarantees [@mcallester1999pac]. The last
result is deterministic conditional on a Gibbs loss-gap certificate and a
log-MGF confidence budget; it does not itself derive that budget with high
probability over sampled data. Its bounded-variable specialization is scoped by the
independence and range hypotheses of Hoeffding's inequality
[@hoeffding1963probability]. Posterior-odds recursion, likelihood-gap concentration,
mixture log-loss regret, and Bayes-factor multiplication then expose their
prior-support and likelihood premises. None of these results is empirical
evidence that an FEP model fits a biological system.

## Evidence boundary

For the preceding {{topics_before_second_expansion}}-topic snapshot, each family was assessed through four
independent checks: native Lean compilation with no `sorry`, a
trusted-axiom/declaration audit, a deterministic numerical witness, and
semantic review against the cited formulation. The current dashboard schema
expresses numerical acceptance through typed checks with per-check tolerances.
Those retained receipts remain historical for their exact source; this chapter
does not promote them to evidence for the {{total_topics}}-topic roster. A numerical witness can reveal a sign error,
normalization failure, rank boundary, or unstable parameter region. It cannot
upgrade a scoped finite theorem into a physical law, and it is never counted as
proof evidence.

The {{expansion_second_families}} families in [@sec:formalism_catalogue_155]
extend the program from {{topics_before_second_expansion}} to
{{topics_before_third_expansion}} topics. The historical receipts for the first
expansion retain their original scope.
