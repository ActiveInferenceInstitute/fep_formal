# Three free energy functionals

A measured outcome, a policy forecast and a belief about an unobserved
future have different roles. Start by naming which of these is fixed.
Here the state and outcome sets are finite, logarithms use nats and
the forecast has one future step. Each row of the executable likelihood
is a distribution over outcomes given a state. Transpose an
outcome-by-state matrix before calling this example.

| Quantity | Inputs and convention | Implementation |
|---|---|---|
| Variational free energy (VFE) | Recognition law and joint masses at the measured outcome. The evidence is the sum of the joint masses. | `variational` computes the mean log ratio of recognition to joint mass. |
| Expected free energy (EFE) | Policy forecast, sensor and preferred outcome probabilities. Lower scores are better. | `expected` subtracts state–outcome mutual information from expected negative log preference. |
| Generalized free energy (GFE) | Policy weights and prior, observed terms and a candidate future state law for each policy. | `generalized` adds policy KL to the weighted sum of observed VFE terms and the future terms below. |

## When the future contribution reduces to EFE

Use the finite decomposition of [Parr and Friston (2019), equations 14 and 19–20](https://doi.org/10.1007/s00422-019-00805-w).
Fix the previous state distribution. Write $r$ for a policy’s predicted
state law, $b$ for the candidate law, $A$ for the observation channel,
$bA$ for its output marginal and $c$ for normalized outcome preferences.
The future contribution for this policy is

$$
\mathcal G(b)=D_{\rm KL}(b\|r)+D_{\rm KL}(bA\|c)
+ \sum_s b(s)H(A(\cdot\mid s)).
$$

At $b=r$ the first term vanishes. The remaining terms equal EFE
under the risk plus ambiguity convention. The policy KL and past terms
still enter GFE. Compute the outcome marginal again when changing $b$.
A difference in state KL alone does not predict the change in the score.

## Two checks in opposite directions

Take a fair binary forecast. For a sensor whose rows are both fair and
uniform preferences, the future term at a point mass is $2\log 2$.
EFE stays at $\log 2$ because the forecast is unchanged. In fact,
for any constant sensor the difference equals the state KL exactly.

For a perfect sensor and preferences $(3/4,1/4)$ the future term at
$b=c$ is about 0.130812 nats, **below** EFE at about 0.143841 nats.
The decrease in risk outweighs the increase in state complexity.
The first example has a [Lean proof](EnergyFunctionals.lean).
The second is a [numerical control](test-energy-functionals.mjs).

## Reproduce and interpret

The [numerical module](energy-functionals.mjs) accepts ordinary arrays.
Forecast, policy prior and preferences must be positive. Probability
sums use an absolute tolerance of $10^{-12}$. Positive recognition mass
on a zero joint atom is rejected. Neither probability clipping nor
renormalization repairs an invalid input.

The [Lean module](EnergyFunctionals.lean) imports the existing VFE and EFE
definitions. Its observed example requires a positive posterior. The
predictive reduction uses the library's full support assumptions. Use a
positive policy prior for the ordinary KL interpretation. The aggregate
identity is algebraic in the supplied observed sums. It does not derive
a temporal factorization or verify a numerical runtime.

Run from the checkout with the pinned Lean workspace built.

```sh
node --test specs/mathematical-foundations/test-energy-functionals.mjs
(cd lean && lake env lean -DwarningAsError=true ../specs/mathematical-foundations/EnergyFunctionals.lean)
```

The five axiom reports concern these standalone results. They leave
the catalog roster and the maturity of its topics unchanged.
