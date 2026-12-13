# Which information survives an update?

A Gaussian example shows how the step size changes the distance to the
posterior. A second example shows how forgetting a starting state changes
conditional independence. Both calculations keep the observation fixed.

## Following the gradient

Fix the scalar filter, prior and observation. Let the posterior have mean
`a` and variance `v > 0`. Vary only the recognition mean `m` at variance
`v`. The [reference kernel](../../src/fep_formal/formal/compositions/smooth_reference_kernel.lean)
gives the gap above evidence surprisal and the Fisher metric.

```text
G(m) = F(m) − surprisal = (m − a)² / (2v)
dF/dm = (m − a) / v                   Fisher metric = 1/v
dm/dt = −v dF/dm = a − m
```

[GaussianFlow.lean](GaussianFlow.lean) solves the equation with the gradient
evaluated at the current mean. Multiplying the error by exp(t) gives a
quantity with zero derivative. This proves uniqueness among differentiable
solutions on the real line. The solution can restart at any time.

```text
m(t) = a + exp(−t) (m(0) − a)
G(m(t)) = exp(−2t) G(m(0))
```

The mean tends to the posterior mean and the gap tends to zero.
Time measures optimization with a single datum. New observations, changes
in recognition variance, expected free energy and physical dissipation
are outside this result.

### When does a step overshoot?

The reference kernel's `naturalGradientFlow` holds the initial direction
fixed. At time h it gives one explicit Euler step. The signed error is
multiplied by 1 − h, so the gap is multiplied by (1 − h)². A strict
improvement occurs exactly when the initial mean differs from the target
and 0 < h < 2. Crossing the target can still improve the estimate.

| Step h | Mean after one step from m = 3 toward a = 1 | Gap at v = 2 |
| ---: | ---: | ---: |
| 0 | 3 | 1 |
| 1/2 | 2 | 1/4 |
| 1 | 1 | 0 |
| 3/2 | 0 | 1/4 |
| 2 | −1 | 1 |
| 3 | −3 | 4 |

At h = 2 the mean reflects across the target. At h = 3 the gap quadruples.
An exact initial mean stays fixed for every step.

## Forgetting the starting state

Consider a finite starting state S and a later blanket value b of positive
probability. Use the **conditional** weights w(s) = P(S = s given b).
Suppose internal X and external Y have independent conditional laws within
each component, with probabilities L(s,x) and R(s,y) given S = s and b.
Averaging gives a mixture of products.

```text
J(x,y) = Σs w(s) L(s,x) R(s,y)
P(x)   = Σs w(s) L(s,x)             Q(y) = Σs w(s) R(s,y)
J(x,y) − P(x)Q(y) = Σs w(s) [L(s,x) − P(x)] R(s,y)
```

The right side is the covariance across starting states of two cell
probabilities. Subtracting Q(y) from R(s,y) leaves the sum unchanged because
the other factor is centered. [BlanketMixture.lean](BlanketMixture.lean)
proves both marginal identities and the residual equation. Factorization
holds exactly when **every** residual vanishes. A single pair of numerical
summaries generally misses other cells.

The theorem `information_zero_iff` applies the test at every positive-mass
blanket value. Conditional mutual information is a sum of nonnegative
terms. A row of weight zero can be any normalized version. No conditional
law is inferred by dividing by zero.

### Two ways for a mixture to behave

With two equally weighted binary components giving deterministic pairs
(0,0) and (1,1), the mass at (1,1) is 1/2. The product of its marginals is
1/4. Conditioning on the starting state removes all dependence. Forgetting
it restores the dependence.

With three equally weighted components, neither marginal needs to be shared.

| Component | P(X = 1) | P(Y = 1) | P(X = 1, Y = 1) |
| --- | ---: | ---: | ---: |
| A | 0 | 0 | 0 |
| B | 1/2 | 1 | 1/2 |
| C | 1 | 0 | 0 |
| Mixture | 1/2 | 1/3 | 1/6 |

The mixed joint mass 1/6 equals the product (1/2)(1/3). The other three
cells factorize as well. This extends the [shared marginal calculation](../../src/fep_formal/formal/causal_dynamics.lean).
For dynamics, one must still establish component independence and derive
the conditional weights for the proposed transition law. A boundary label
in a model file alone cannot supply these hypotheses.

## Reproduce both calculations

From the repository root with the pinned Lean environment ready, run

```sh
cd lean
lake build FepSketches
lake env lean -DwarningAsError=true ../specs/mathematical-foundations/GaussianFlow.lean
lake env lean -DwarningAsError=true ../specs/mathematical-foundations/BlanketMixture.lean
cd ..
node --test specs/mathematical-foundations/test-flow-mixture.mjs
```

The two standalone proofs import the maintained library. Their axiom
reports are separate from the catalog receipt. The [integer checks](test-flow-mixture.mjs)
exercise selected binary mixtures and a grid of step sizes independently
of Lean. The examples illustrate the quantified results.
