# Background and Related Work {#sec:background_and_related_work}

## The Free Energy Principle and Its Mathematical Structure {#sec:the_free_energy_principle_and_its_mathematical_structure}

A strong reading of the Free Energy Principle (FEP) holds that a bounded dynamical system that persists over time can be interpreted, under suitable assumptions, as performing approximate Bayesian inference [@friston2006free]. This proposal, developed by Karl Friston [@friston2010free] and extended into a physics-of-self-organization program [@friston2019free], has been applied from single-cell homeostasis to human cognition through Active Inference [@friston2017active; @parr2022active]. Behind the strongest claim lie at least two mathematical obligations: a specified variational free-energy functional and a theorem connecting the selected system dynamics to a gradient flow or related descent on that functional. Neither persistence nor the name “free energy” supplies that connection automatically.

### Variational free energy and the evidence lower bound {#sec:vfe_as_elbo}

The evidence lower bound (ELBO) in variational inference
[@blei2017variational] has the opposite sign to variational free energy.
For a fixed observation $x$ with $0 < p(x) < \infty$, let $q(z)$ be
a recognition density over the latent variable $z$. Use a common
reference measure for the latent densities, assume $q$ is absolutely
continuous with respect to the posterior, and suppose the two logarithms
below are integrable under $q$. Bayes' rule gives

$$
\text{ELBO}(q) = \mathbb{E}_{q(z)}[\log p(x, z) - \log q(z)] = \log p(x) - \KL[q(z) \,\|\, p(z \mid x)].
$$ {#eq:bg_elbo}

The next section uses $\psi$ for $z$ and $s$ for $x$. The model
$m$ is fixed throughout the calculation.

### Formal Definition: Variational Free Energy {#sec:formal_definition_variational_free_energy}

The variational free energy $\FE$ for an agent with recognition density $q(\psi \mid m)$, generative model $p(s, \psi \mid m)$, and sensory observations $s$ is defined as:

$$
\FE[q, p] \;=\; \underbrace{\KL\!\bigl[q(\psi \mid m) \,\|\, p(\psi \mid s, m)\bigr]}_{\geq\, 0} \;-\; \underbrace{\log p(s \mid m)}_{\text{log-evidence}}
$$ {#eq:eq_1}

Because KL divergence is non-negative by Gibbs' inequality, this immediately yields the **variational bound**:

$$
\FE[q, p] \;\geq\; -\log p(s \mid m) \;=\; \text{surprise}
$$ {#eq:eq_2}

Equivalently, the free energy admits an **energy-entropy decomposition**:

$$
\FE[q, p] \;=\; \underbrace{\E_q\!\bigl[-\log p(s, \psi \mid m)\bigr]}_{\text{energy}} \;-\; \underbrace{\Ent\!\bigl[q(\psi \mid m)\bigr]}_{\text{entropy}}
$$ {#eq:eq_3}

In [@eq:eq_1] the second term is **negative** log evidence.
In [@eq:eq_3] the energy is the mean negative log joint density and
the entropy is $-\E_q[\log q]$ with respect to the same base measure.
With counting measure on a finite alphabet this is Shannon entropy.
With Lebesgue measure it is differential entropy. For example, a fair
bit has entropy $\log 2$ relative to counting measure. Relative to its
own law its density is one, so the same expression gives zero.
Changing the latent base measure can change both terms while leaving
the KL in [@eq:eq_1] unchanged.

#### Three Equivalent Decompositions of Variational Free Energy {#sec:three_equivalent_decompositions}

For comparison with the policy notation below, relabel the observation
as $o$ and the hidden state as $s$. Keep the same support and
integrability assumptions.

**(1) Surprise bound (posterior-tracking form).** Starting from Bayes' rule $p(s \mid o) = p(o, s)/p(o)$ and adding and subtracting $\log q(s)$ inside an expectation under $q$,

$$
F[q] \;=\; -\log p(o) \;+\; \KL\!\bigl[q(s)\,\|\,p(s \mid o)\bigr] \;\geq\; -\log p(o).
$$ {#eq:eq_F_surprise}

Changing $q$ leaves the surprise $-\log p(o)$ fixed. The second term
vanishes exactly when the recognition and posterior laws coincide.

**(2) Energy–entropy form.** Expanding the logarithm gives

$$
F[q] \;=\; \E_{q(s)}\!\bigl[-\log p(o, s)\bigr] \;+\; \E_{q(s)}\!\bigl[\log q(s)\bigr] \;=\; U_q \;-\; H[q],
$$ {#eq:eq_F_energyentropy}

Here $U_q$ is the expected negative log joint density, and $H[q]$
is the entropy relative to the chosen reference measure.

**(3) ELBO form.** Because $F[q] = \E_q[\log q(s) - \log p(o, s)]$, one has

$$
F[q] \;=\; -\text{ELBO}(q), \qquad \text{ELBO}(q) \;=\; \E_{q(s)}\!\bigl[\log p(o, s) - \log q(s)\bigr].
$$ {#eq:eq_F_elbo}

For a fixed model, if the admissible family contains the posterior,
[@eq:eq_F_surprise] identifies it as the unique minimizing law.
With a restricted family the residual KL can remain positive. With a
changing model the posterior itself changes, so improving the lower
bound need not increase the evidence. The finite proofs distinguish
posterior attainment from parameter learning.

### Predictive Coding as Precision-Weighted Prediction Error {#sec:predictive_coding_as_precision_weighted_prediction_error}

Consider a Gaussian observation model with mean $g(s)$ and fixed
positive definite precision $\Pi_\varepsilon$, and a Gaussian prior with
mean $\mu_{\mathrm{prior}}$ and precision $\Pi_s$. Write
$U(\mu)=-\log p(x,\mu)$ for the negative log joint density evaluated at
a candidate state $\mu$. Up to a constant, $U$ is the sum of half the
squared observation and prior errors in the corresponding precision
metrics. For differentiable $g$, the gradient flow of this **point
estimate** objective is

$$
\dot{\mu} = -\nabla U(\mu)
= Dg(\mu)^{\top} \Pi_\varepsilon\, \varepsilon
- \Pi_s\,(\mu - \mu_{\mathrm{prior}}),
\qquad \varepsilon = x - g(\mu).
$$ {#eq:eq_PC_update}

The first term transports a weighted prediction error back to state
coordinates. The second pulls the state toward its prior mean. This
calculation explains the form of a local update in predictive coding
[@friston2018deep]. It leaves the choice of update rule and the
convergence of a sequence of updates as separate questions. In
particular, nonlinear $g$ need not give a convex objective. The
convergence theorem for fep-032 assumes a quadratic objective and
a specified step size. Substituting a point mass for $q$ in a model
with a continuous posterior would violate absolute continuity.

### The Laplace approximation and local curvature {#sec:laplace_approximation}

A Laplace approximation uses a Gaussian recognition density on
$d$ latent coordinates,

$$
q(s) \;=\; \mathcal{N}\!\bigl(s;\,\mu,\,\Sigma\bigr).
$$ {#eq:eq_laplace_q}

Suppose $U$ is twice continuously differentiable near a mode $\mu^*$
of the posterior, and $H_U(\mu^*)$ is its positive definite Hessian
there. The quadratic approximation to $U$ gives the covariance

$$
\Sigma^{*} \;=\; H_U(\mu^{*})^{-1}
\;=\; \bigl[-\nabla^2_s \log p(x,s)\rvert_{s=\mu^{*}}\bigr]^{-1}.
$$ {#eq:eq_laplace_cov}

For $q^*=\mathcal N(\mu^*,\Sigma^*)$ the mean quadratic correction
to the energy is $\tfrac12\operatorname{tr}(H_U(\mu^*)\Sigma^*)=d/2$.
Subtracting the Gaussian entropy cancels this term and gives

$$
F[q^*] \;\approx\; U(\mu^*) + \tfrac12 \log\det H_U(\mu^*)
                       - \tfrac d2 \log(2\pi).
$$ {#eq:eq_laplace_quadratic}

Here the approximation replaces the energy by its second-order Taylor
polynomial. A bound on the average remainder would require control
away from the mode. The determinant is taken in state coordinates,
so observation and state dimensions may differ. Topic fep-016 proves
scalar quadratic identities and the integral of the positive-precision
Gaussian kernel. The matrix approximation above is explanatory.

### The Active Inference Perception–Action Loop {#sec:ai_perception_action_loop}

Fix a policy $\pi$, a predictive joint law $q(o,s\mid\pi)$ and a
preferred-outcome law $p_C$. In the finite model we study the following
convention for expected free energy (EFE) [@millidge2021whence].

$$
\EFE(\pi)
= \underbrace{\mathbb{E}_{q(o \mid \pi)}[-\log p_C(o)]}_{\text{pragmatic cost}}
- \underbrace{\mathbb{E}_{q(o,s \mid \pi)}\!\left[\log q(s \mid o,\pi)-\log q(s \mid \pi)\right]}_{\text{epistemic value}}
$$ {#eq:eq_4}

Here $o$ is a predicted observation and $s$ is a hidden state. The
first term is the cross-entropy with respect to preferences. Subtracting
the mutual information in the second term rewards an informative
observation. For a finite alphabet the expectation uses only occupied
joint atoms. If $p_C(o)>0$ whenever $q(o\mid\pi)>0$, expanding the
mutual information gives the equivalent sum of outcome KL and mean
conditional entropy. The likelihood may have zeros.

The support condition matters in a computation. If a predicted outcome
has zero preference, the extended outcome KL is infinite. Lean's
real logarithm has value zero at zero. Direct evaluation of the real
formula can then assign a negative EFE to the same policy. The model
retains that convention for its existing policy weights, with a separate
extended score that detects the forbidden outcome.

**A sign and normalization check.** Suppose a model stores raw preference
scores $C_o$ and sets $p_C(o)=\exp(C_o)/Z_C$ with
$Z_C=\sum_o\exp(C_o)$. For the convention in [@eq:eq_4], a routine
that maximizes expected score plus state information gain reports
$S_\pi=\mathbb E_{q(o\mid\pi)} C_o + I_q(S;O\mid\pi)$.
Substituting the normalized preferences gives
$\EFE(\pi)=\log Z_C-S_\pi$. Thus negation alone gives the cost
when the input scores are already normalized log probabilities.
With a common preference law and a common horizon the offset cancels
in pairwise differences.

For example, take three outcomes with scores $(0,-1,1)$. A two-state
forecast $(0.8,0.2)$ and conditional outcome laws $(0,0.2,0.8)$
and $(0,0.8,0.2)$ predict $(0,0.32,0.68)$. The first outcome
contributes zero to the expectation but contributes one to $Z_C$.
In nats the expected score is $0.36$, information gain is about
$0.126467$, and the cost is $1.407606-0.486467=0.921139$.
Removing the unreachable outcome from the preference normalizer
would change the objective.

For a finite collection of policies and a uniform prior over them, a
possible selection rule is

$$
P(\pi) \propto \exp(-\gamma \cdot \EFE(\pi)).
$$ {#eq:bg_softmax_policy}

The precision $\gamma>0$ controls the relative weight of lower scores.
With a nonuniform policy prior, multiply the right side by its prior
mass before normalizing. An action plan fixes its actions in advance.
An observation-contingent tree instead selects the next action from the
history. In [@sec:adaptive_transcript] the prior at each child is the
posterior produced by its parent.

### Three functionals, three sets of arguments {#sec:energy_functionals}

**Variational free energy (VFE)** in [@eq:eq_F_surprise] scores a
recognition law against an observation already made. **Expected free
energy (EFE)** in [@eq:eq_4] scores a policy using a forecast. Averaging
the observed-data objective over imagined observations need not give
the planning objective. The sign of the information term matters.

**Generalized free energy (GFE)** also represents beliefs about future
outcomes. Consider the finite decomposition in [@parr2019generalised,
eqs. 19–20], with one future step and a fixed previous state law. Let
$r_\pi$ be the predicted state law, $b_\pi$ a candidate future state
law and $A$ the likelihood. Write $A b_\pi$ for the induced outcome
law and $p_C$ for normalized preferences. Take positive reference laws
for the KL terms and use natural logarithms. The future contribution is

$$
\mathcal G_\pi(b_\pi)
= \KL[b_\pi\|r_\pi]+\KL[A b_\pi\|p_C]
+ \sum_s b_\pi(s) H[A(\cdot\mid s)].
$$ {#eq:gfe_future}

Let $F_\pi^{\rm past}$ sum the observed VFE terms. With policy
belief $w$ and a fixed habit prior $e$, the objective in this case is

$$
\mathcal F(w,b)=\KL[w\|e]+
\sum_\pi w(\pi)\left(F_\pi^{\rm past}+\mathcal G_\pi(b_\pi)\right).
$$ {#eq:gfe_total}

Setting $b_\pi=r_\pi$ recovers the risk plus ambiguity form of EFE
for the **future term**. The past and policy terms still contribute
to the full functional. For a fair binary forecast, a sensor with
two identical fair rows and uniform preferences, every candidate
predicts the same observation. Changing the candidate from the
forecast to a point mass increases the future term from $\log 2$ to
$2\log 2$. All of the increase comes from state complexity. This
example separates the functionals even when their observable
predictions coincide.

For a perfect sensor on the same state and outcome space, the
ambiguity vanishes. Both divergences depend on the candidate.
For positive forecast $r$ and preferences $c$, define
$Z=\sum_s \sqrt{r(s)c(s)}$ and $b^*(s)=\sqrt{r(s)c(s)}/Z$.
Expanding the logarithms gives

$$
\mathcal G(b)=\KL[b\|r]+\KL[b\|c]
=2\KL[b\|b^*]-2\log Z.
$$ {#eq:gfe_minimum}

The optimizer is unique. When $r\ne c$ it strictly improves on
the forecast. For $r=(1/2,1/2)$ and $c=(3/4,1/4)$, the first
state receives probability $0.634$ at the optimum. Neither
matching the forecast nor matching preferences minimizes this
future contribution in that example.

**Changing the model class.** The posterior divergence identity
[@eq:eq_F_surprise] applies to continuous densities with an appropriate
reference measure and integrability conditions. For example, at fixed
variance $v>0$ the divergence from a Gaussian with mean $m$ to the
posterior Gaussian with mean $m_*$ and variance $v$ is
$(m-m_*)^2/(2v)$. This gives the vertical scale of the first
mathematical abstract and requires no policy variable.
The path experiment compares two probability laws on entire trajectories.
It tests how much time direction an observer can recover. Neither a
policy score nor a one-time marginal specifies that path divergence.
The finite policy derivation above therefore has a different domain
from both the Gaussian update and the path comparison.

### Coupled futures on finite paths {#sec:path_cost}

Suppose a system must remain in its initial state for two steps.
Only the binary paths $00$ and $11$ are possible, each with forecast
probability $1/2$. Perfect sensors reveal each state. The first
preference assigns probability $0.9$ to zero, the second $0.1$.
Solving [@eq:gfe_minimum] separately gives probabilities $0.75$ and
$0.25$ for zero. No law on the two allowed paths realizes both answers.
The constraint comes from the dynamics, even though the losses refer
to separate times.

**One law for the entire future.** We introduce a finite path objective
that extends [@eq:gfe_future] at fixed policy. It charges a single
divergence from the trajectory forecast. This is a modeling choice.
An expected sum of divergences from one-step transition priors uses
different arguments [@parr2019generalised]. Let $r$ be positive on a
finite set of feasible paths. For each block $i$, let $A_i$ map a path
to a distribution of reports, $c_i$ be a positive preference law and
$\lambda_i\geq0$ a weight. A block can cover one time, an interval or
a complete transcript. Write $m_i(b)$ for the predictive distribution
under the path law $b$. With $W=\sum_i\lambda_i$, set

$$
J(b)=\KL[b\|r]+\sum_i\lambda_i
\left(\KL[m_i(b)\|c_i]+\sum_x b(x) H[A_i(\cdot\mid x)]\right).
$$ {#eq:path_objective}

In the two-path example take unit weights. All three divergences
contain the same negative entropy. The two log preference terms cancel
in the difference of the two path scores. The unique optimizer is
therefore the fair path law. Both times now have the same marginal.

**When does a pair count as one report?** For two reports $Y,Z$
and a product preference, subtracting the joint block cost from the
sum of the two individual report costs gives

$$
I(Y;Z\mid X)-I(Y;Z),
$$ {#eq:path_information}

where $X$ is the whole path. Indeed the expected log preferences
cancel, leaving joint information gain minus the two
individual gains, or $I(X;Y,Z)-I(X;Y)-I(X;Z)$.
Conditional independence of the reports makes the separate cost
lower by their mutual information. For repeated perfect reports of
a fair bit, this reduction is $\log 2$ nats. The choice of blocks
therefore changes the optimization problem even at fixed policy.

**What if the preference concerns a relationship?** A preference
for agreement between reports can leave both marginal preferences
unchanged. Keep the separate preferences $c,d$. Replace their product
in the joint cost by a positive law $e$ and write $P$ for the
predictive law of the pair. At fixed $b$, the new difference is

$$
\Delta_e(b)=I(Y;Z\mid X)-I(Y;Z)
+\sum_{y,z}P(y,z)\log\frac{e(y,z)}{c(y)d(z)}.
$$ {#eq:coupled_preference_cost}

Only the joint cross entropy changes. Consequently any lower and
upper bounds on this log ratio over occupied pairs also bound the
change in the difference. The finite report supplement proves both
identities and the bounds in Lean, allowing zero entries in the
report kernel.

Consider a fair path bit $X$, an independent fair bit $Y$ and a
second report $Z=X\oplus Y$. Each report alone is uninformative.
The pair identifies the path. A preference $e$ puts mass $1-\delta$
on agreement and $\delta$ on disagreement, split equally within
each pair of cells, with $0<\delta<1$. Its marginals remain uniform.
At the fair forecast, [@eq:coupled_preference_cost] gives
$\Delta_e=\tfrac12\log(16\delta(1-\delta))$. The separate cost is
higher at $\delta=1/2$ and lower at $\delta=1/100$.

**How large a preference change can reverse the ranking?** Keep the
path law fixed. Introduce an independent noise bit $N$ with
$P(N=1)=1/4$ and set $Z=X\oplus Y\oplus N$. The three bits $X,Y,N$
are independent and $X,Y$ are fair. The predictive pair remains
uniform. Compare separate uniform preferences with a joint preference
$e$ whose four ratios $v_{yz}=4e(y,z)$ lie in $[1/U,U]$, $U\geq1$.
Both separate channels are uninformative about $X$. Given $X$, each
row of the channel from $Y$ to $Z$ contains $3/4$ and $1/4$.
Substituting into [@eq:coupled_preference_cost] gives

$$
4\Delta_e=\log\!\left(\frac{27}{16}\prod_{y,z}v_{yz}\right).
$$ {#eq:parity_gap}

The product is at most one because its factors average to one.
With freely varying preference marginals its minimum is
$(4-U-2/U)/U$ up to $U=3$, then $(4-3/U)/U^3$. In the first
regime a minimizing vector is $(U,4-U-2/U,1/U,1/U)$. Above three
the upper bound cannot be reached. Three ratios can sit at the
lower bound and the fourth takes the remaining mass.

Requiring both preference marginals to stay uniform changes the
answer. The table must have diagonal ratios $a$ and off-diagonal
ratios $2-a$. Its minimum product is $[(2-1/U)/U]^2$. The first
admissible ties in the two experiments occur at

$$
U_{\rm free}=\frac{54+3\sqrt{66}}{43},
\qquad
U_{\rm fixed}=\frac{1}{1-\sqrt{1-4/\sqrt{27}}}.
$$ {#eq:parity_thresholds}

At $U=1.9$ the free minimum is about $-0.01808$ nats, so some
preferences favor separate scoring. With fixed marginals the minimum
is about $0.00377$ nats and grouping still wins throughout. Every
intermediate gap up to the uniform-preference maximum occurs along
a feasible segment. The noisy parity supplement proves the bounds
and attainability in Lean for this channel. The thresholds describe
the first possible tie, while the uniform preference always favors
grouping.

**Optimizing can reverse the comparison.** Now vary the path law,
keeping the forecast $r$ fair. Let $q=(1-\delta,\delta)$. The joint
objective becomes $\KL[b\|r]+\KL[b\|q]+\log 2$. Normalizing the
geometric mean of $r$ and $q$ gives the unique minimizer by
[@eq:gfe_minimum]. Its probability of path one is
$\sqrt{\delta}/(\sqrt{1-\delta}+\sqrt{\delta})$. The separate
objective is $\KL[b\|r]+2\log 2$ and attains its minimum at $r$.
Subtracting the minima gives $\log(1+2\sqrt{\delta(1-\delta)})$,
strictly positive throughout the open interval. Even at
$\delta=1/100$ the optimized joint cost is lower. The comparison at
a single path law cannot decide which minimum is smaller.

**A step size for coupled observations.** Let $z$ be a positive
path law and remove structurally impossible reports before specifying
the preference laws. Use $d_z$ for the gradient of $J$ at $z$ up to
a common additive constant. Expanding both types of divergence gives

$$
J(b)-J(z)-\langle b-z,d_z\rangle
=\KL[b\|z]+\sum_i\lambda_i\KL[m_i(b)\|m_i(z)].
$$ {#eq:path_remainder}

Each predictive divergence is bounded by the path divergence by
data processing. Thus the remainder lies between one and $1+W$
times $\KL[b\|z]$. This is relative smoothness with a negative
entropy reference [@lu2018relative]. Normalize the weights
$z(x)\exp(-d_z(x)/(1+W))$ to obtain $w$. Comparing the expansion
at $b$ and $w$ and cancelling the normalization constant gives

$$
J(w)-J(b)+(1+W)\KL[b\|w]\leq W\KL[b\|z].
$$ {#eq:path_comparison}

Taking $b=z$ proves descent. Taking $b$ to be a minimizer proves
contraction of the divergence from that minimizer by a factor at
most $W/(1+W)$. With three unit-weight perfect reports of one
persistent bit and uniform references, a half step negates the
log odds and cycles. A quarter step reaches the optimum at once.

The accompanying finite path supplement checks the comparison and
iteration bounds in Lean. Its domain is the full simplex on the
listed paths. A product restriction, an updated forecast or an
adaptive change of sensors would require a new argument.

### The Theoretical Landscape {#sec:the_theoretical_landscape}

The same notation for a distribution can stand for a belief, a stationary law or a preferred outcome. We specify its role for each area.

1. **Foundational Variational Bounds** ([@eq:eq_1]--[@eq:eq_3]): Built upon Kullback--Leibler (KL) divergence and the Evidence Lower Bound (ELBO) originating in machine learning. Variational free energy $\FE$ serves as a tractable upper bound on surprise under the associated variational construction [@friston2007variational; @friston2008variational], and [@sec:energy_functionals] specifies how generalized free energy treats uncertain future outcomes [@parr2019generalised]. A Boltzmann--Gibbs density $p^{*}(\Gamma)\propto\exp[-F(\Gamma)]$ becomes a bridge to statistical mechanics only after an energy map, units, normalization, and temperature convention are fixed; an equilibrium law and a Bayesian posterior are not identical merely because both can be written in exponential form.

2. **Active Inference** (EFE and policy objectives; [@eq:eq_4]): Introduces temporal policies in which organisms take physical action to minimize Expected Free Energy [@friston2015epistemic], decomposed into epistemic and pragmatic terms [@sajid2021active]. The relationship between VFE and EFE, and the hypotheses needed to move among published EFE decompositions, are nontrivial [@millidge2021whence]. Champion et al. [@champion2026reframing] compare four formulations and give conditions for a unifying likelihood mapping. Topic fep-021 fixes an extended-nonnegative-real convention, $G=C\mathbin{\dot-}\mathrm{IG}$, while the maintained finite carrier derives real-valued pragmatic-minus-epistemic and risk-plus-ambiguity identities and stage-updated open-loop EFE. The controlled expansion adds finite soft-control recursions and one exact two-stage observation-dependent feedback witness; the later policy-tree family defines observation-contingent trees at arbitrary finite depth, finite Bellman optima, open-loop embedding and dominance, and a treewise EFE decomposition [@friston2020sophisticated]. The collective expansion adds explicitly independent product-agent and fixed-consensus laws. None establishes equivalence to every published EFE formulation, infinite-horizon or continuous-belief planning, or emergent collective agency. Central informal object: a policy selector $\pi^{*} = \arg\min_{\pi}\,\E[G(\pi)]$.

3. **Information Geometry** ([@sec:information_geometry_results], [@sec:mathlib4_and_measure_theoretic_probability]): Models belief updates as traversal of statistical manifolds governed by the Fisher Information Metric and natural gradients [@amari1983foundation; @amari2016information]. On a regular parametric family, a positive definite Fisher matrix defines a metric that measures local statistical distinguishability. In coordinates it takes the form

$$
g_{ij}(\theta) = \mathbb{E}_{p(x \mid \theta)}\!\left[\frac{\partial \log p(x \mid \theta)}{\partial \theta^i} \cdot \frac{\partial \log p(x \mid \theta)}{\partial \theta^j}\right],
$$ {#eq:bg_fisher_metric}

Given [@eq:bg_fisher_metric], natural gradient descent replaces $\nabla F$ by $g^{-1}\nabla F$. Under the regularity, nondegeneracy, and transformation assumptions that make the statistical manifold and inverse metric well-defined, this vector field is coordinate-covariant and represents metric steepest descent. The catalog constructs the complete one-parameter Bernoulli instance and a finite categorical score carrier with explicit full-rank and null directions. It proves simplex-tangent Fisher positivity, pullback, scalar Cramér--Rao, invertible-chart natural-gradient equivariance, mirror and affine Bregman identities, and replicator equivalence. The later full-support scalar exponential family adds log-partition gradient/Hessian, centered score, Fisher--variance equality, KL--Bregman duality, and interval-local mean-coordinate injection. It does not yet define arbitrary smooth atlases, affine connections, curvature, or general geodesic existence.

4. **Bayesian Mechanics** ([@sec:bayesian_mechanics_results]): Develops inference-related dynamics using Fokker–Planck equations, non-equilibrium steady states (NESS), and decompositions with skew components [@parr2018markov; @friston2021stochastic]. Sakthivadivel [@sakthivadivel2023bayesian] frames this as "a physics of and by beliefs," while Friston et al. [@friston2024path] develop a path-integral treatment of particular kinds. The catalog formalizes measure and finite Bayesian inversion, filtering and smoothing, hierarchy and model averaging, finite blanket and intervention laws, and finite stationary currents. It does not derive the general stochastic-analytic Fokker--Planck construction or causal identification from observational data.

5. **Thermodynamic Foundations**: Relates FEP language to thermodynamic potentials, finite path-law fluctuation and Jarzynski identities [@jarzynski1997nonequilibrium], Landauer's principle [@landauer1961irreversibility], and nonequilibrium thermodynamics [@prigogine1977nature; @pavliotis2014stochastic]. The standard Helmholtz relation $\mathcal F=-k_{\mathrm B}T\log Z$ and the variational identity $F_{\mathrm{var}}=\mathrm{KL}(q\Vert p(\cdot\mid o))-\log p(o)$ live in different modeling layers. Identifying them requires an explicit Boltzmann generative model, units, normalization, and temperature scaling; the present catalog proves scoped finite identities but does not prove that physical identification.

### The Formalization Gap {#sec:the_formalization_gap}

This project addresses a narrower, directly inspectable **verification gap**: familiar FEP labels often sit several definitions and hypotheses away from the Lean propositions that can currently be stated against the pinned library. It does not claim priority over every earlier formal-methods treatment. The table below reports the present catalog's scope, rather than attempting an unbounded census of prior work or numerical software.

| Topic-facing concept | Current formal object | Semantic disposition |
|----------------------|-----------------------|----------------------|
| Variational free-energy bound (fep-002) | Surprisal plus native `ℝ≥0∞` KL; bound and posterior self-case | `formalized` at this narrowed abstraction |
| KL laws (fep-014) | Native KL self/zero laws and composition-product chain rule | `formalized` |
| EFE convention (fep-021) | Explicit `ENNReal` pragmatic-cost-minus-epistemic-value convention with monotonicity and balance | `formalized` at that convention |
| Four-block partition (fep-005) | Pairwise-disjoint finite fibers with unique state membership; no blanket independence claim | `formalized` at partition scope |
| Nonequilibrium current (fep-025) | Transition-induced antisymmetric current, stationarity conservation, and a nonzero three-cycle witness | `formalized` in finite state space |
| Fisher metric (fep-004/fep-038) | Positive-definite finite weighted metric and an exact Bernoulli statistical-family specialization | `formalized` at finite/Bernoulli scope |
| Finite softmax (fep-028) | Support-aware full finite probability vector with exact zero off-support and global normalization | `formalized` |
| Conjugate update (fep-045) | Exact normalized Bernoulli posterior closure and parameter update under positive binary evidence | `formalized` at binary scope |
: The verification gap: each topic-facing concept against the formal object the catalog currently states in Lean, and that object's semantic disposition.

_Current semantic status of representative catalog rows. The generated coverage report is authoritative for all {{total_topics}} rows._

## Interactive Theorem Proving: Lean 4 and Mathlib {#sec:interactive_theorem_proving_lean_4_and_mathlib}

Lean 4 is a functional programming language and interactive theorem prover (ITP) based on dependent type theory [@moura2021lean]. Machine-checked projects such as CompCert [@leroy2009compcert], the perfectoid-spaces development [@buzzard2020], the Liquid Tensor Experiment [@scholze2022liquid], and the polynomial Freiman--Ruzsa proof [@pfr2023lean] illustrate different scales and styles of formal verification. This work targets **Mathlib4** [@mathlib2020] through the pinned **`{{lean_toolchain}}`** toolchain and Mathlib **`{{mathlib_tag}}`** revision recorded in `lean/lean-toolchain` and `lean/lakefile.lean`; it does not rely on mutable upstream declaration counts.

### Type Theory Foundations and Tactic Mode {#sec:type_theory_foundations}

Lean 4 rests on the Calculus of Inductive Constructions (CIC), a dependent type theory in which propositions and types are the same kind of object. A proof of proposition `P` is a term of type `P`; consequently, the kernel that type-checks terms is the same kernel that verifies proofs. Writing a proof in Lean is therefore identical to writing a program whose type is the statement of the theorem. Users rarely write proof terms directly; instead, they invoke *tactics*—metaprograms that incrementally build the term. A proof in tactic mode takes the following shape:

```lean
theorem kl_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    : 0 ≤ InformationTheory.klDiv μ ν := by
  exact zero_le _
```

Here `by` enters tactic mode and `zero_le` discharges non-negativity because Mathlib's native divergence takes values in the nonnegative extended reals. The type, rather than an informal convention, rules out a negative result. This style is introduced in depth in [@sec:lean_4_a_primer_for_active_inference_researchers].

### Why Lean 4 for Physical Theories? {#sec:why_lean_4_for_physical_theories}

Lean 4 offers four properties critical for formalizing the FEP:

1. **Dependent types with universe polymorphism**: Types can depend on values, enabling precise encoding of parameterized families of probability measures, finite policy spaces, and transition kernels across the universes used by Mathlib.

2. **Mathlib4's measure-theoretic and information-theoretic stack**: The pinned library provides Bochner integration, Radon--Nikodym derivatives (`MeasureTheory.Measure.rnDeriv`), sigma-algebra constructions, finite and probability measures, Markov kernels, and `InformationTheory.klDiv : Measure α → Measure α → ℝ≥0∞`. It also supplies self-divergence, a zero characterization for finite measures, Gibbs' inequality, and a composition-product chain rule. The extended codomain preserves infinite divergence; any real-valued FEP identity still needs explicit finiteness before applying `.toReal`.

3. **Advanced proof automation**: The pinned Lean 4 `{{lean_toolchain}}` toolchain and Mathlib4 `{{mathlib_tag}}` supply automation including the `grind` tactic (SMT-style), `positivity`, and related solvers. The kernel checks the terms produced by these tactics.

4. **Available LLM–ITP tooling**: LeanDojo [@yang2024leandojo], Lean Copilot [@song2025copilot], and LEGO-Prover [@xin2024lego] provide relevant examples of Lean-facing proof-search or assistance. Their existence motivates the optional review stage; it supplies no correctness evidence for this catalog.

Modern physical theories, however, often outpace formalized repositories. The catalog and maintained foundations now cover finite Markov dynamics, a one-parameter smooth statistical instance, arbitrary finite-dimensional score geometry, native posterior kernels, generic conditional-independence laws, and a concrete finite blanket factorization with typed dynamics. Full continuous Bayesian mechanics still requires stochastic processes, Fokker--Planck evolution, smooth manifold structure, and system-specific blanket-existence arguments. Rows are therefore narrowed to the strongest exact theorem supported by their objects instead of adding local axioms solely to obtain a green compiler result.

### Lean 4 Release Cadence and Tactic Evolution {#sec:lean4_release_cadence}

The repository records **`{{lean_toolchain}}`** in `lean/lean-toolchain`. The available tactics and imported declarations depend on that choice.

This evolution shapes maintenance, but tactic availability is not the semantic maturity criterion. A row can be warning-free and `sorry`-free while proving only a weak proxy. Upgrades therefore require both a native compile and a renewed semantic review of the theorem's relation to its advertised FEP claim.

### Prior Formalization Work in Adjacent Domains {#sec:prior_formalization_work}

The following projects illustrate related mathematical and computational questions.

| Project | System | Domain | Scope | Relevance to FEP |
|---------|--------|--------|-------|------------------|
| Hammers for Helmholtz [@avigad2017] | Lean 3 | Real analysis / measure theory | Foundational | Provides the measure-theoretic backbone reused in Mathlib4 |
| Information-theoretic inequalities [@mehtaMetaIT2021] | Isabelle/HOL | Classical information theory | Shannon entropy, mutual information | Complementary to KL-based FEP work |
| Formalized statistical mechanics [@paulson2022thermo] | Isabelle/HOL | Classical thermodynamics | Partition functions, entropy | Thermodynamic catalog rows build on analogous ideas |
| LeanDojo [@yang2024leandojo] | Lean 4 | Proof search benchmarks | Retrieval-augmented LLM | Demonstrates tractability of LLM ↔ Lean interfaces |
| Mathlib information theory [@mathlib2020] | Lean 4 | Measure-theoretic information theory | Native KL divergence and chain rules | Direct library substrate for fep-002 and fep-014 |
| Categorical ontology / classical simulation [@namjoshi2026fundamentals] | Lean 4 | Foundations | Definitions of classical / quantum systems | Adjacent formalization of physical theories |
: Prior formalization work in adjacent domains, with the prover, domain and scope of each project and its methodological relevance here.

The landscape shows that adjacent domains have proven tractable. We have not conducted the systematic, date-bounded search needed to establish whether this is the first catalog-scale FEP formalization, so we make no priority claim. The inspectable contribution is the particular versioned catalog, semantic audit, and receipt boundary reported here.

## The LLM–ITP Bridge {#sec:the_llm_itp_bridge}

Recent systems illustrate several ways to connect language models with interactive theorem provers:

| System | Year | Approach | Benchmark | Key innovation |
|--------|------|----------|-----------|----------------|
| LeanDojo [@yang2024leandojo] | 2024 | Retrieval-augmented | LeanDojo Benchmark | Grounded tactic suggestion via premise retrieval |
| Baldur [@first2023draft] | 2023 | Whole-proof generation | miniF2F | End-to-end proof generation + repair |
| LEGO-Prover [@xin2024lego] | 2024 | Modular growing libraries | miniF2F | Reusable lemma construction |
| DeepSeek-Prover [@deepseek2024prover] | 2024 | RL from proof feedback | miniF2F | RLPAF — reinforcement learning from proof assistant feedback |
| AlphaGeometry [@trinh2024alphageometry] | 2024 | Neuro-symbolic | IMO Geometry | Synthetic data + symbolic deduction |
| AlphaProof [@alphaproof2024] | 2024 | Gemini + AlphaZero | IMO 2024 | Silver-medal level problem solving |
| Lean Copilot [@song2025copilot] | 2025 | Editor integration | N/A | Real-time tactic suggestion in VSCode |
| DeepSeek-Prover-V2 [@deepseek2025proverv2] | 2025 | RL + subgoal decomposition | miniF2F, ProofNet | Reinforcement learning for structured proof planning |
: Systems bridging language models and interactive theorem provers, by year, approach, reported benchmark and key innovation.

These systems largely begin with already formalized targets and concentrate on proof search. Translating a physical theory adds an earlier modeling burden: choosing definitions, types, scope, and assumptions for concepts such as Markov blankets, solenoidal flows, and Expected Free Energy decompositions. The maintained kernel in this work emphasizes that translation and review problem. The optional Hermes path can explain or refine candidate Lean, but it supplies no correctness or authorship claim without subsequent compilation and a claim-ready full receipt.

### From an informal claim to a proof obligation {#sec:the_axiomatization_vs_problem_solving_distinction}

Proof search begins with a statement in a formal language. The preceding
modeling decision can be more consequential. For example, a finite set
partition can be specified using only labels and membership. Conditional
independence of random variables requires a probability law. A proof of
unique membership cannot supply that law. The catalog records a semantic
review alongside the statement so that these choices remain open to
scrutiny after compilation.

## The FEP Debate and the Case for Formalization {#sec:the_fep_debate_and_the_case_for_formalization}

The mathematical status of the FEP has been actively debated in the literature, along three principal lines of critique:

1. **Blanket conditions.** The partition of states into internal, external, sensory, and active components is not always well-defined for arbitrary dynamical systems ([@biehl2021critique]). Specifically, Biehl et al. demonstrate that *"various definitions of the 'Markov blanket' proposed in different works are not equivalent"* and that crucial vector-field rewritings are not generally correct absent previously unstated assumptions. The canonical Markov-blanket claim is that the state space admits a factorization $X = \Psi \times B \times H$ (external, blanket, internal) such that the blanket $b = (s, a)$ renders external and internal states conditionally independent,
$$
p(\psi, \eta \mid b) \;=\; p(\psi \mid b)\,p(\eta \mid b)\qquad\text{(conditional independence given the blanket)}.
$$ {#eq:eq_markov_blanket}
[@eq:eq_markov_blanket] is a *statistical* condition about a specific family of joint densities, and whether a given dynamical system satisfies it depends on the system's drift, diffusion, and steady-state structure—properties that are not determined by the choice of state-space partition alone. The blanket partition sits at the intersection of two very different objects: an algebraic/set-theoretic decomposition of the state space, and a probabilistic conditional-independence statement about its dynamics. Conflating the two is precisely the locus of Biehl et al.'s critique. Accordingly, **fep-005** formalizes only the algebraic side: a four-part disjoint cover with unique membership. The maintained `FEP.MarkovBlanket` foundation adds a separate normalized finite joint of the form $P(b)P(i\mid b)P(e\mid b)$, proves positive-mass conditional factorization and zero conditional mutual information between internal and external states given the blanket, and constructs a nontrivial transition whose allowed dependencies are encoded in its types. These results settle a concrete finite instance; they neither derive the blanket from fep-005's arbitrary labels nor prove that generic stochastic dynamics admit or preserve such a structure.

2. **Particular partitions.** The conditions needed for a steady-state
   description matter in the critique of [@aguilera2022particular].
   For illustration, take a diffusion with drift $f$, constant noise
   matrix $\sigma$ and $D=\sigma\sigma^\top/2$. If a smooth positive
   stationary density $p^*$ exists, its probability current satisfies

$$
J(x) = f(x)p^*(x)-D\nabla p^*(x),
\qquad \nabla\cdot J(x)=0.
$$ {#eq:eq_helmholtz_current}

   Writing $F=-\log p^*$ gives $J/p^*=f+D\nabla F$. A drift ansatz
   $f=-(D+Q)\nabla F$ with a constant skew-symmetric $Q$ therefore
   gives $J=-p^*Q\nabla F$. Specifying a drift, constructing a normalizable
   density and checking the boundary conditions are distinct obligations.
   Topic fep-025 treats a finite model. Its directed three-cycle has
   zero net divergence at each state and nonzero edge current. The
   sampling argument in [@sec:sampled_currents] asks how that current
   appears in a comparison of finite path laws.

3. **Overloaded notation.** The same symbol can refer to different mathematical objects in different derivations [@andrews2021math]. Lean's type system makes many such conflations visible: for example, a `Measure ℝ` cannot be passed where an $\mathbb{R}$-valued function is required without an explicit bridge. It cannot prevent a modeler from choosing an inadequate definition or assigning the same underlying type to semantically different quantities.

These debates motivate the present work: formal verification in Lean 4 does not adjudicate the underlying semantic disagreements. It makes statement-level hypotheses and proof dependencies inspectable, while the separate semantic audit records whether those formal objects reach the motivating claim.

## Recent Developments (2024–2026) {#sec:recent_developments_20242026}

Recent FEP work includes path-integral and geometric treatments of Bayesian mechanics [@sakthivadivel2023bayesian; @friston2024path] and a comparison and unification of Expected Free Energy formulations [@champion2026reframing]. Translating such claims into Lean requires more than proof search: the modeler must choose probability spaces, codomains, finiteness conditions, stochastic-process interfaces, and a semantic acceptance target. This catalog makes those choices reviewable one row at a time. Compiler acceptance answers derivability of the stated proposition; the disposition and assumption review answer the separate question of how far that proposition reaches toward its topic label.
