# When does a lossless observation change the policy?

A sensor reports a bit. Keep report 0 as it is. When the sensor reports 1,
toss a fair coin and show either label 1 or label 2. A reader can reconstruct
the original bit exactly. Yet this can reverse the most probable policy,
even when the same relabeling is applied to the preference law.

## A reversal with no information loss

Both policies use the identity sensor on a binary state. Their transitions
ignore the current state and predict the next state as follows. The original
preference law is fair. The new preference law on labels 0, 1 and 2 is
$(1/2,1/4,1/4)$.

| Policy | Probability of state 1 | Policy prior | Increase in one-step EFE |
| --- | ---: | ---: | ---: |
| A | $3/4$ | $4/7$ | $(3/4)\log 2$ |
| B | $1/4$ | $3/7$ | $(1/4)\log 2$ |

Before the split, both policies have the same pragmatic cost and the same
state information by symmetry. Their posterior odds A to B are $4/3$.
After the split, a report of 1 costs an additional $\log 2$ nats in expected
negative log preference. Policy A encounters that cost more often. At
precision $\gamma$ the new posterior log odds are

$$
\log(4/3) - \frac{\gamma}{2}\log 2.
$$

At unit precision B wins since $(4/3)^2 < 2$. The tie occurs at
$2\log(4/3)/\log 2$. A decoder still recovers every original report.
The example separates recovery of the state information from invariance
of policy selection under this expected free energy (EFE) convention.

## The two contributions to the change

Fix a finite one-step generative model. For policy $a$ write $p_a$ for the
predicted outcome law, $q$ for the preference law and $G(z\mid y)$ for the
channel applied to both. The state prediction is unchanged. Write $X$ for
the next state, $Y$ for the original outcome and $Z$ for the reported one.
The score to minimize is cross-entropy minus mutual information.
With natural logarithms its change, reported minus original, is

$$
D_a =
\sum_{y,z}p_a(y)G(z\mid y)\log\frac{q(y)}{(Gq)(z)}
+ I_a(X;Y)-I_a(X;Z).
$$

Only outcomes with positive $p_a(y)$ need positive $q(y)$. Each occupied
pair then has a positive denominator as well. Zero-weight cells contribute
zero. The formula excludes infinite cost from a reachable forbidden
outcome. It makes no use of a logarithm at zero on occupied pairs.

The first term follows by summing the two log preferences over the coupled
reports. It can have either sign. The second term is nonnegative and vanishes
exactly when a common reverse channel recovers the original sensor rows on
states occupied under $a$. On the full-support domain this sum agrees with
the [risk and ambiguity calculation](observation-loss.md).

Suppose a fixed decoder reads $y$ from every $z$ reached from $y$. On
each occupied pair $(Gq)(z)=q(y)G(z\mid y)$. The information loss vanishes
and the remaining change reduces to

$$
D_a = \sum_y p_a(y) H(G(\cdot\mid y)).
$$

Thus the entropy of a randomized refinement matters even when the
labels it adds carry no further information about the state. A constant
row entropy shifts every policy by the same amount.

## Which preference law cancels a change of labels?

The [minimax correction](preference-correction.md) proves the following
formula in Lean and extends it to arbitrary competing preferences.
Here is the direct calculation when the conditional proportions of the
sublabels are fixed.

Consider a decodable refinement with row entropies $h_y=H(G(\cdot\mid y))$.
Take strictly positive original preferences $q$. Require the new preference
law to have the same conditional distribution of sublabels within each
original label. This means it must be $G r$ for some positive law $r$ on
the original alphabet. The score change at predicted law $p$ becomes

$$
\sum_y p(y)\left[h_y+\log\frac{q(y)}{r(y)}\right].
$$

Indeed each used sublabel has mass $r(y)G(z\mid y)$ under that preference
law, and a decoder preserves the information term. A common shift for
**every** forecast is equivalent to equality of the bracketed numbers.
Use each point mass as a forecast for necessity and average for sufficiency.
Consequently the unique choice under the conditional constraint is

$$
r(y)=\frac{q(y)\exp h_y}{C},\qquad
C=\sum_y q(y)\exp h_y.
$$

Normalization forces the common shift to be $\log C$. It cancels from
every posterior odds ratio at fixed precision. In the opening example
$r=(1/3,2/3)$ gives equal mass to each of the three final labels and
restores the original odds. This adjustment changes the aggregate
preference assigned to report 1. If the original preference marginals
must also be preserved, $r=q$ is compulsory and a universal common shift
is possible exactly when all row entropies agree. For a restricted policy
family it suffices that their expectations agree. Uniqueness above uses
the larger class of all forecasts.

## From a pairwise comparison to the whole posterior

The [mixture comparison](mixture-recovery.md) turns the following odds
identity into a sharp bound on the change of any bounded policy average.

Let $P$ and $Q$ denote the original and reported policy posteriors with
the same policy prior and precision. The library's normalized
`policyPosterior` requires positive predicted state, predicted outcome and
preference masses for both models. The policy prior may have zeros.
For policies $a,b$ with positive prior mass the normalizers cancel and

$$
\log\frac{Q(a)}{Q(b)}
= \log\frac{P(a)}{P(b)} - \gamma(D_a-D_b).
$$

A positive right side favors $a$, zero gives a tie and a negative value
favors $b$. The entire posterior is unchanged exactly when
$\gamma D_a$ is constant on the support of the prior. This includes zero
precision and a prior concentrated on a single policy.

For any candidate policy law $r$ supported on that prior, define

$$
J(r) = D_{\rm KL}(r\Vert P) + \gamma\sum_a r(a)D_a.
$$

The log ratio of the two normalized masses consists of the scaled
distortion and a constant from the partition functions. Taking its
expectation under $r$ and subtracting the corresponding identity under
$Q$ eliminates the constant. The result is an exact regret formula

$$
J(r)-J(Q) = D_{\rm KL}(r\Vert Q).
$$

Hence $Q$ uniquely minimizes this objective. Substituting $r=P$ gives

$$
D_{\rm KL}(P\Vert Q)+D_{\rm KL}(Q\Vert P)
=\gamma\sum_a (P(a)-Q(a))D_a.
$$

For positive precision, the new law strictly reduces mean distortion
whenever it differs from the old one. This comparison fixes the
observation channel and uses one-step scores throughout.

## Proof and replay

[PolicyDistortion.lean](PolicyDistortion.lean) imports the existing
[report model](ObservationLoss.lean). Its public namespace is
`FEP.PolicyDistortion`.

| Claim | Declarations |
| --- | --- |
| Relative support and signed score change | `preferenceChange_eq`, `efe_change`, `distortion_eq_shift` |
| Information loss and recovery | `informationLoss_nonneg`, `informationLoss_zero_iff` |
| Decodable refinements | `decoded_predictive`, `refinement_information`, `refinement_preference`, `refinement_distortion` |
| Posterior support and ranking | `posterior_pos_iff`, `log_odds_change`, `reported_mode_pair_iff` |
| Variational update and invariance | `objective_regret`, `objective_minimum_iff`, `posterior_divergence`, `posterior_eq_iff` |

[PolicyDistortionChecks.lean](PolicyDistortionChecks.lean) proves the
log odds for every real precision and the reversal at unit precision.
Policy A is `true` and policy B is `false`. The file prints axioms for the
16 public results and the two example theorems.

From the repository root with the pinned Mathlib cache, run

```bash
mkdir -p output/margins
cd lean
lake build FepSketches.decision_risk FepSketches.active_inference \
  FepSketches.path_thermodynamics FepSketches.information_geometry
lake env sh -ec '
  export LEAN_PATH="$PWD/../output/margins:$LEAN_PATH"
  D=../specs/mathematical-foundations
  for name in ObservationLoss PolicyDistortion; do
    lean -DwarningAsError=true -R "$D" \
      -o "../output/margins/$name.olean" "$D/$name.lean"
  done
  lean -DwarningAsError=true "$D/PolicyDistortionChecks.lean"
'
```
