# The optimal priced selector at every finite preference

[Priced sensor](../README.md) · [Global bound](../lean.md) · [Budget cutoff](../cutoff/ConstructiveCutoff.lean) · [Theorem signatures](lean-types.txt)

A scalar equation determines the unique optimal binary channel at every
finite logit difference and positive information price. The argument also
identifies the optimal gain, handles missing actions and gives a lower
bound at each step of a numerical search. [Lean](AllPrices.lean) proves
the optimizer and strict gain region for the original priced cost.
[Decimal controls](verify.py) test the executable calculation separately.

## The cost and the channel convention

The initial state $S$ is a fair bit. A stochastic channel picks $A$ in
$\{0,1\}$ after observing $S$. On a match the sensor emits $S$. On a
mismatch it emits a fresh fair bit. Write
$\alpha=P(A=1\mid S=0)$, $\beta=P(A=1\mid S=1)$ and allow both endpoints.
Use natural logarithms, $h=\ln 2$, a finite price $\lambda>0$, a finite
logit difference $v$ and $q=\sigma(v)=(1+\exp(-v))^{-1}$. Then

$$
z=P(A=1)=(\alpha+\beta)/2,\quad
p=P(Y=0)=3/4-z/2,\quad e=P(S\ne A)=(1+\alpha-\beta)/2.
$$

Minimize the one-step cost
$C=D(p\Vert q)+he+\lambda I(S;A)$, where $D$ is Bernoulli KL and $I$
is mutual information. The marginal forecast is scored before the
sampled action is revealed. The information price is a separate modeling
choice. This analysis does not cover arbitrary state priors, other sensors,
information about an intermediate report, action priors, multistep
planning or generalized free energy.

A blind randomized channel has $\alpha=\beta$. Its best cost is
$C_b=D(\operatorname{clip}_{[1/4,3/4]}(q)\Vert q)+h/2$.
A positive gain $G=C_b-C$ favors the state-dependent channel.

| Meaning | This paper and Python | Imported Lean definitions |
|---|---|---|
| Probability of action one in each state | $\alpha,\beta$ | $1-c.a,1-c.b$ |
| Mass of action one | $z$ | $1-p\,c$ |
| Forecast of outcome zero | $p$ | $\mathrm{forecast}\ c$ |
| Error given action zero or one | $r_0,1-r_1$ | $x0\,c,x1\,c$ on occupied rows |
| Price and log tilt | $\lambda,u$ | $t,u$ |

Throughout, $r_i=P(S=1\mid A=i)$ on occupied actions. Any choice
in $[0,1]$ on an absent action is harmless because its coefficient is
zero. A zero cell contributes zero to information and entropy.

## A single scalar selects the optimal action probabilities

Define $m=h/\lambda$, $k=\ln\cosh m$, $j=\ln 3$ and
$v_c=j+2\lambda k$. Here $0<k<m$ since $1<\cosh m<\exp m$.
The cutoff study uses the scaled constant $K=\lambda k$.
For $-k\le u\le k$, set

$$
A_u=1-\exp(-k-u),\quad B_u=1-\exp(u-k),\qquad
z_u=\frac{A_u}{A_u+B_u}.
\tag{1}
$$

The corresponding target error probabilities on actions zero and one are

$$
R_u=\frac{\exp(-m-u)-\exp(-2m)}{1-\exp(-2m)},\qquad
X_u=\frac{\exp(u-m)-\exp(-2m)}{1-\exp(-2m)}.
\tag{2}
$$

**Theorem.** The following channel is the unique minimizer.

* If $v\ge v_c$, take $u=-k$, so $z_u=0$ and always play zero.
* If $v\le -v_c$, take $u=k$, so $z_u=1$ and always play one.
* Otherwise take the unique root in $(-k,k)$ of

$$
z_u=\tfrac32-2\sigma(v+2\lambda u).
\tag{3}
$$

In all cases use
$\alpha_*=2z_uX_u$ and $\beta_*=2z_u(1-X_u)$.
Thus $G_*>0$ if and only if $|v|<v_c$. Equality at either threshold
belongs to the constant-action branch. At $v=0$ the root is zero and
the channel flips the initial bit with probability $1/(1+\exp m)$.

**Feasibility and scalar uniqueness.** $A_u$ rises strictly from zero
and $B_u$ falls strictly to zero. Both are nonnegative and never vanish
together. Cross multiplication gives strict increase of $z_u$ from zero
to one. The right side of (3) strictly decreases. At $u=-k$ it is positive
precisely when $v<v_c$, and at $u=k$ it is less than one precisely when
$v>-v_c$. Continuity gives the interior root. For bisection one may clip
$\sigma$ to $[1/4,3/4]$. The clipped right side is nonincreasing and
the unique interior intersection remains unchanged.

Both errors in (2) are positive since $|u|\le k<m$, and each is at most
$1/2$. Indeed, with $d=(1+\exp(-2m))/(1-\exp(-2m))$,

$$
1-2R_u=d A_u,\qquad 1-2X_u=d B_u.
$$

Consequently $(1-z_u)(1-2R_u)=z_u(1-2X_u)$, or equivalently
$(1-z_u)R_u+z_u(1-X_u)=1/2$. This is the fair-state constraint.
The joint cells assigning masses $1-z_u,z_u$ to the two actions and
posteriors $R_u,1-X_u$ therefore give a legitimate channel with the
claimed $\alpha_*,\beta_*$. In particular,
$1-\alpha_*=2(1-z_u)(1-R_u)$ and $1-\beta_*=2(1-z_u)R_u$.

## An exact regret identity proves global optimality

Fix any $u$ in the closed bracket, abbreviate $R=R_u$, $X=X_u$
and let $z,p,r_0,r_1$ belong to an arbitrary competitor. The two
identities $1-X=\exp(u+m)R$ and $X=\exp(u-m)(1-R)$ follow from (2).
Introduce the affine function

$$
\ell(r)=\lambda\big[(1-r)\ln(2(1-R))+r\ln(2R)\big].
$$

Expanding relative entropies gives both row identities, even at $r=0,1$,

$$
\begin{aligned}
\lambda D(r\Vert 1/2)&=\lambda D(r\Vert R)+\ell(r),\\
\lambda D(r\Vert 1/2)+h(1-2r)
 &=\lambda D(r\Vert 1-X)+\ell(r)+\lambda u.
\end{aligned}
$$

The fair prior implies $(1-z)r_0+zr_1=1/2$ and
$e=1/2+z(1-2r_1)$. Mutual information is the action-weighted
posterior divergence from that prior. Averaging the two identities yields

$$
he+\lambda I=h/2+\ell(1/2)+\lambda zu+\lambda L,\qquad
L=(1-z)D(r_0\Vert R)+zD(1-r_1\Vert X).
\tag{4}
$$

Put $p_d=\operatorname{clip}_{[1/4,3/4]}\sigma(v+2\lambda u)$,
$z_d=3/2-2p_d$ and $b_u=(v-\operatorname{logit}(p_d))/2+\lambda u$.
The Bernoulli three-point identity

$$
D(p\Vert q)-D(p_d\Vert q)=D(p\Vert p_d)
 + (p-p_d)(\operatorname{logit}(p_d)-v)
$$

and $p-p_d=-(z-z_d)/2$ now give the exact certificate

$$
\begin{aligned}
B(u)&=D(p_d\Vert q)+h/2+\ell(1/2)+\lambda z_d u,\\
C-B(u)&=D(p\Vert p_d)+\lambda L+b_u(z-z_d)\ \ge 0.
\end{aligned}
\tag{5}
$$

All terms are nonnegative. For an unclipped forecast $b_u=0$.
At upper clipping $z_d=0$ and $b_u\ge0$, while at lower clipping
$z_d=1$ and $b_u\le0$. In particular (5) gives a lower bound at
**every** bisection step. The feasible channel of (1) and (2)
at that same step gives an upper bound. Their difference equals
$D(3/4-z_u/2\Vert p_d)+b_u(z_u-z_d)$ in exact arithmetic.

The theorem's chosen $u$ gives $z_u=z_d$, including both endpoint
branches. Its feasible channel attains $B(u)$ exactly. Equality requires
$p=p_d$, hence $z=z_d$, and every positive-mass posterior must equal
its target by strict positivity of binary KL away from equality.
These masses and posteriors determine the entire joint law and, because
both states have positive probability, the channel is unique. This also
handles a missing action. In the interior, $X_u<1/2$ implies
$\alpha_*<\beta_*$, so the unique optimum strictly beats every blind
channel. At either outer branch the optimizer itself is blind.

Changing $v$ to $-v$ sends $u$ to $-u$, exchanges $R,X$, sends $z$
to $1-z$ and sends $(\alpha,\beta)$ to $(1-\beta,1-\alpha)$. This
combined relabeling preserves the gain. Complementing only the action
labels can change the gain even when it preserves the mutual information.

## Numerical checks and the size of a missed improvement

From the repository root, run the following commands with the pinned
Lean workspace already built. The numerical check uses only the Python
standard library and prints a JSON report to standard output.

```sh
study=specs/mathematical-foundations/selector-budget/information/optimizer
python3 -IB "$study/verify_optimizer.py"
python3 -IB "$study/verify.py"
```

[The reference](optimizer.py) bisects the clipped scalar equation.
[The verifier](verify.py) checks four-cell enumeration against an
independent entropy and log-partition formula. It computes the regret
residual for each optimum and eight other channels, including null actions.
It separately compares each optimized cost with all $33^2$ grid channels
in 25 settings. The JSON records 145-digit
arithmetic, 352 bisections for nontrivial roots, 85 parameter settings,
and 36 observations along six convergence sequences. The bracket width
after $n$ bisections is $2k/2^n$ in exact arithmetic.

| Price | Final logit | Best gain on the grid | Optimized gain in nats |
|---:|---|---:|---:|
| 1 | $0$ | 0.05864862 | 0.05889152 |
| 1 | $v_c/2$ | 0.03564613 | 0.03572214 |
| 1 | $0.975 v_c$ | 0 | 0.00011045518 |
| 1 | $v_c-10^{-24}$ | outside grid audit | $7.38188976\times10^{-50}$ |
| 1 | $v_c$ | outside grid audit | 0 |

The price set spans $0.01$ to $1000$, logits include $\pm1000$, and
the controls check both sides of each threshold at distance $10^{-24}$.
The largest observed mass residual was below $2.7\times10^{-105}$.
Absolute primal-minus-dual differences at the final solutions were
below $4.1\times10^{-142}$. Rounded subtraction can make such tiny
differences negative. These diagnostics use ordinary decimal rounding
without directed intervals. The exact sign and uniqueness claims rely on
the mathematical argument. For smaller prices, larger prices or still
closer thresholds, substantially more precision or iterations may be
needed. The method assumes a positive finite price throughout.


## Formal proof map and replay boundaries

1. [Optimizer.lean](Optimizer.lean) imports the original
   [cost and channel](../InformationPrice.lean). `Tilt` records the two
   log ratios and `Fits` the weighted Bayes constraints.
   `regret` proves (5) relative to a feasible channel matching the targets.
   `unique_optimum` proves the equality case, including null actions.
2. [Scalar.lean](Scalar.lean) imports the
   [cutoff constants](../cutoff/ThresholdParameters.lean).
   `width` is $k$ in this paper, while `SensorCutoff.k` is $\lambda k$.
   `tilt_of_bracket` proves the log ratios from the posteriors.
   `interior_root` uses the intermediate value theorem on the fair-state
   balance equation. The Lean variable `mass` is the right side of (3).
3. [AllPrices.lean](AllPrices.lean) constructs the optimizer from that
   root. `interior_optimal` recovers the two action-zero fields and
   proves strictly positive gain. `high_optimal` and `low_optimal` cover
   the two closed outer branches. `unique_root` uses uniqueness of the
   channel to establish uniqueness of the root. `all_prices` proves the
   full optimality and sign statement without assuming stationarity,
   the existence of a root or either cutoff inequality.
4. [Coordinates.lean](Coordinates.lean) proves that the exponential
   expressions in (1) and (2) match the Lean balance and posterior
   formulas. The functions `policy` and `mass` are the two sides of (3).
   `unique_scalar` establishes a unique intersection in the open bracket.
5. [OptimizerChecks.lean](OptimizerChecks.lean) checks the neutral channel,
   both threshold ties and strict improvements at every displacement
   strictly inside the two boundaries.

[The verifier](verify_optimizer.py) reuses the dependency checks in
[the pinned cutoff verifier](../cutoff/verify_cutoff.py). It reads the
reviewed sources, compiles them in a temporary directory with warnings
treated as errors and checks [the audit queries](AuditOptimizer.lean)
against the declaration roster and [the exact theorem text](lean-types.txt).
It checks 33 optimizer theorem signatures and 134 explicit declarations
including the imported model and threshold constants. The permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`.
Use `--output` with a new or empty directory outside the Lean workspace
to retain the compiler transcript, axiom report and input hashes.
`--lean-root` can select a prepared workspace with the same pins.

The proof uses real arithmetic. The finite-precision bisection code,
its iteration bounds under rounding and the numerical controls do not
have a verified implementation relation to the Lean definitions.
The [independent Coq proof](../coq/README.md) derives the optimizer
and the strict gain interval using a separate library of real numbers.
The [conditional budget result](../conditional/Threshold.v) remains a
separate theorem with explicit hypotheses. Cross-system translation
and catalogue certification remain open.
