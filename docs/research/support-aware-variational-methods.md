# Support-aware Gibbs laws and finite Markov paths

These extensions reuse the normalized `FEP.FiniteLaw` and `FEP.FiniteKernel`
carriers. The path examples connect controlled Markov kernels, EFE policy
selection, temporal inference, variational duality and path thermodynamics. They add generic
foundation results while retaining the 168 topic IDs, primary statements and
semantic dispositions. The [work package](../../specs/support-aware-variational-methods/README.md)
records scope, acceptance and review.

## Choose what stays fixed

Start with a reference path law R. Even on two states, the choice of
which marginals may move changes the answer.

| Problem | Constraint | Normalization |
| --- | --- | --- |
| Smoothing | The evidence has positive total mass. | Divide the weighted paths by one global normalizer. |
| KL-regularized control | Every candidate keeps the initial law and stays within the support of R. | For positive temperature, normalize the exponential of the negative cost divided by temperature separately at each occupied initial state. |
| Schrödinger bridge | Both endpoint marginals are prescribed. | For a positive endpoint table and positive targets, scale its rows and columns. Keep the conditional path law given the endpoints. |

For a quick check, start at a fair bit, copy it once, and apply terminal
weights `(1, 1/3)`. Global normalization puts probabilities `(3/4, 1/4)`
on paths `00, 11`. With the initial law fixed, each start admits only one
path, so the probabilities stay `(1/2, 1/2)`. Prescribing a fair initial
law and a biased final law is infeasible under these dynamics. Changing
the flip probabilities makes a bridge possible in the next example.

### Reconstruct a bridge by hand

Start with a fair bit and use independent flips of probabilities `1/6`
and `1/4` at the two steps. The probability of a final change is
`(1/6)(3/4) + (5/6)(1/4) = 1/3`. Order both endpoints as `0, 1`.
The reference joint table is therefore `r = [[2,1],[1,2]] / 6`.
Ask for initial masses `(5,8)/13` and final masses `(8,5)/13`.

1. The margins force any coupling to be `[[x,5−x],[8−x,x]] / 13`
   with `0 ≤ x ≤ 5`.
2. Positive row and column scaling preserves the odds ratio, the product
   of the diagonal entries divided by the product of the other two.
   Its value in r is 4. Solve `x² = 4(5−x)(8−x)`. Only `x = 4`
   is feasible. The other root is `40/3`.
3. Each path with endpoints i and j receives a multiplier
   `γ(i,j)/r(i,j)`, where γ is that coupling. The multiplier is the
   same for all paths sharing those endpoints, so conditioning on them
   cancels it.

Run this exact arithmetic check in Python. The first and last coordinates
index the table. The middle coordinate is the unobserved state.

```python
from fractions import Fraction as F
from itertools import product


def step(x, y, flip):
    return flip if x != y else 1 - flip


paths = {
    (i, k, j): F(1, 2) * step(i, k, F(1, 6)) * step(k, j, F(1, 4))
    for i, k, j in product((0, 1), repeat=3)
}
r = {(i, j): sum(paths[i, k, j] for k in (0, 1)) for i, j in product((0, 1), repeat=2)}
u, v = (F(6, 13), F(12, 13)), (2, 1)
gamma = {(i, j): u[i] * r[i, j] * v[j] for i, j in r}
assert sum(gamma.values()) == 1
assert gamma[0, 0] + gamma[0, 1] == F(5, 13)
assert gamma[0, 0] + gamma[1, 0] == F(8, 13)
lift = {(i, k, j): mass * gamma[i, j] / r[i, j] for (i, k, j), mass in paths.items()}
assert paths[0, 1, 0] / r[0, 0] == lift[0, 1, 0] / gamma[0, 0] == F(1, 16)
```

The path `010` changes mass from `1/48` to `1/52`. Given endpoints
`00`, its conditional probability stays `1/16`. The computation verifies
feasibility and this conditional probability. The
[bridge proof](../../src/fep_formal/formal/temporal_inference.lean)
supplies the optimality argument. For every supported candidate Q with
the specified marginals, `Bridge.path_pythagoras` gives
`D(Q ‖ R) = D(Q ‖ lift) + D(lift ‖ R)`. The first term is nonnegative
and vanishes only at the lift.

Try alternating row and column normalization in the
[mathematical foundations lab](../../specs/mathematical-foundations/README.md).
After correcting one margin, inspect the other. A single correction can
disturb it. With positive data, [convergence in total variation](formal-kernel-methods.md#endpoint-constraints-and-iterative-scaling)
also holds after lifting to paths. For a diagonal reference with unequal
target marginals the updates can alternate forever, even with positive
denominators throughout.

## Gibbs normalization and support

For prior `q`, precision `γ` and cost `c`, the existing construction is
`Q*(a) = q(a) exp(-γ c(a)) / Z`. Its normalizer is strictly positive for every
real precision because the prior is a normalized finite law. No full-support
assumption is needed for normalization.

The controlled-Markov module now proves three reusable facts:

| Qualified name in `FEP.ControlledMarkov` | Exact boundary |
| --- | --- |
| `boltzmannPosterior_eq_zero_iff` | A posterior atom is zero exactly when its prior atom is zero. |
| `boltzmannPosterior_pos_iff` | A posterior atom is positive exactly when its prior atom is positive. |
| `log_boltzmannPosterior` | The posterior log is the prior log minus energy minus log normalizer, on an atom with positive prior mass. |

The logarithm premise is atomwise. At a shared zero atom a candidate-weighted
term must vanish before a logarithm identity is applied.

## Relative support and signed precision

Let `Q` charge only atoms with positive prior mass. The EFE-policy module derives
the exact identity

```text
γ E_Q[c] + finiteKL(Q, q) = finiteKL(Q, Q*) - log Z.
```

`efeControl_scaled_objective_eq_kl_sub_logPartition` holds for every real `γ`,
including zero. For nonzero `γ`, division yields the gap for the existing
objective `Jγ(Q) = E_Q[c] + γ⁻¹ finiteKL(Q, q)`:

```text
Jγ(Q) - Jγ(Q*) = γ⁻¹ finiteKL(Q, Q*).
```

The exact names are
`efeControlObjective_sub_eq_kl_of_relativeSupport` and
`efeControlObjective_eq_optimizer_iff_of_relativeSupport`. Nonnegative KL and
its equality characterization imply a unique minimum at positive precision
and a unique maximum at negative precision, among supported candidates. The
module includes strict inequalities for every supported nonoptimizer. The
released full-support theorem signatures remain available and consume the
stronger supported results.

The sparse witness has prior `[1/2, 1/2, 0]` and potential
`[0, log 3, 7]` (cost is its negative at precision one). Its partition is
exactly `2`, and its posterior is `[1/4, 3/4, 0]`. A large potential on the
forbidden atom cannot create mass. The prior is a strict nonoptimizer, and a
separate supported point-mass witness exhibits the negative-precision maximum.

Two proved countermodels delimit these results. Dropping candidate support
allows an unsupported Boolean point mass to beat the posterior under the
repository's real-valued totalized KL. At zero precision the posterior remains
the prior, while Lean's totalized reciprocal removes the KL penalty from the
divided objective; a full-support Boolean prior need not minimize expected cost.
The all-real scaled identity does not make that zero-precision objective a
minimization theorem. Negative precision here is a mathematical sign case,
without a physical precision interpretation.

The [numerical API](mathematical-methods.md#reusable-finite-variational-methods)
uses potential `φ = -γ c`. Its supported normalized diagnostic agrees with the
ordinary logarithmic KL interpretation. Its explicit infinity boundary is
extended KL; it does not replace the totalized finite functional at zero
reference mass. Numerical evaluations provide no native proof evidence.

## Actual marginals of general-horizon paths

For a homogeneous kernel `K`, initial law `μ₀` and horizon `n`, the maintained
path law assigns mass `μ₀(x₀) ∏ K(x_t, x_{t+1})`. Write `μ_t` for prediction
by `kernelPower K t`. New proofs establish actual pushforward laws:

| Qualified name in `FEP.PathThermodynamics` | Result |
| --- | --- |
| `markovPathLaw_map_coordinate` | Coordinate `t : Fin (n+1)` has law `μ_t`. |
| `markovPathLaw_map_stage` | Adjacent pair `t : Fin n` has joint law `μ_t(i) K(i,j)`. |
| `markovPathLaw_sum_coordinate` | Expectations of coordinate functions reduce to `μ_t`. |
| `markovPathLaw_sum_stage` | Expectations of adjacent-pair functions reduce to the corresponding joint. |

These reductions need no positivity assumptions. They follow from normalized
path masses, snoc decomposition and induction, without introducing a second
path carrier or assuming the desired marginals.

With positive initial law, terminal reference `ρ`, forward kernel `K` and
reverse kernel `R`, the existing full-path log-ratio split now reduces to

```text
EP(K, μ₀; R, ρ; n)
  = crossEntropy(μ_n, ρ) - entropy(μ₀)
    + Σ(t<n) Σ(i,j) μ_t(i) K(i,j) log(K(i,j) / R(j,i)).
```

The theorem is `entropyProduction_markov_marginal_decomposition`. Positivity
is explicit because the real totalized logarithm does not encode infinite
production at a zero reverse atom. For a stationary full-support chain against
the same reverse kernel, `entropyProduction_markov_stationary_horizon` proves
that production is `n` times its one-step value. The existing three-state
biased cycle therefore has production exactly `n * log(2) / 4`: zero at horizon
zero and strictly positive at every positive horizon.

## Reversible endpoint KL drop

Suppose `K` has positive entries and satisfies detailed balance for a positive
stationary law `π`. With a positive actual initial law, initialize the reverse
chain at the actual evolved endpoint `μ_n`. The pathwise ratio telescopes,
and the mean identity becomes

```text
EP(K, μ₀; K, μ_n; n) = finiteKL(μ₀, π) - finiteKL(μ_n, π).
```

`entropyProduction_markov_reversible_KL_drop` proves this for every horizon.
The qualified composition witness
`FEPComposed.fep099_markov_path_KL_drop_reduction` specializes it
to one step and explicitly consumes the existing fep-099 dissipation theorem.
Its namespace is part of the source contract, rather than an inferred graph
edge. No new authored scientific relation is installed by the import alone.

Reverse initialization matters. A native counterexample uses horizon zero and
a reversible reset kernel: replacing the actual endpoint by the stationary
law can give positive path production although the initial-minus-final KL
drop is zero. Reversibility by itself does not justify that replacement.

These are finite, exact statements. They identify no physical heat, biological
state, empirical outcome or continuous-time limit. Validation keeps native
compilation, declaration axioms, numerical checks and publication rendering
as separate evidence stages.
