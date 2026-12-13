# How far should a future belief move?

Suppose a sensor reveals the state perfectly, the forecast and preferences
are both uniform on two states, and our proposed belief assigns probability
$0.9$ to the first state. An update that uses the full state score changes
$0.9$ to $0.1$. Repeating it brings us back to $0.9$. Using half the
score reaches $0.5$ in one step.

This note derives why the half step works for **any finite sensor** on
the support described below. It also explains how the full step, even
when it oscillates, gives a bound on the error in the current objective.

## One policy and one future time

Fix a forecast $r$, a row-stochastic observation channel $A$ and a
normalized outcome preference law $c$. A row describes the observations
given one state. Write $D$ for KL divergence in nats. For a prospective
state law $b$, minimize only the [future contribution](energy-functionals.md)

$$
J(b) = D(b\|r) + D(bA\|c) + \sum_s b_s H(A_{s\cdot}).
$$

At $b=r$ this equals expected free energy in the risk plus ambiguity
convention. Optimizing over $b$ changes the question. Observed-data
variational free energy, other time points and the policy prior are
outside this minimization. A coupled trajectory may constrain the
marginals and invalidate an independent update.

Assume finite nonempty alphabets, positive $r,c$ and a positive current
belief $z$. Permit zero channel entries and use $0\log 0=0$. In sums of
log ratios, omit outputs unreachable from every state. Keep the original
preference masses on reachable outputs. Renormalizing those masses
would shift every objective by the same constant. Every retained output
has positive probability under $zA$.

## Two uses of the same state score

The [finite sensor calculation](SensorOptimality.lean) gives a convenient
first-order expansion. For each state form the score

$$
d_s = \log(z_s/r_s) + H(A_{s\cdot})
      + \sum_{o:A_{so}>0} A_{so}\log((zA)_o/c_o).
$$

Subtract the expansion at $z$ from the expansion at $b$ to obtain

$$
J(b)-J(z) = D(b\|z)+D(bA\|zA)+\langle b-z,d\rangle.
$$

Both divergences are nonnegative. The second is at most the first by
data processing. To see this, compare the joint laws $b_s A_{so}$ and
$z_s A_{so}$. Their divergence is $D(b\|z)$ because the two conditional
sensors coincide. Marginalizing over the state drops the expected
divergence of the two posterior laws.

For a step size $t$, define a normalized exponential update

$$
T_t(z)_s = z_s \exp(-t d_s)/Z_t,\qquad
Z_t=\sum_j z_j\exp(-t d_j).
$$

Inserting this expression into the definition of KL gives

$$
D(b\|T_t(z))=D(b\|z)+t\langle b,d\rangle+\log Z_t.
$$

Evaluate the identity at $b$ and at $z$. Subtraction cancels the
normalizer. Adding any constant to every score leaves the update
unchanged.

### Use a full step to measure the possible improvement

Set $v=T_1(z)$. The exact identity is

$$
J(b)-J(z)=D(b\|v)+D(bA\|zA)-D(z\|v).
$$

Consequently $J(z)-D(z\|v)$ is a lower bound on the minimum. The gap
$D(z\|v)$ can be computed without knowing the optimizer. It never
exceeds the earlier score range because
$D(z\|v)=\langle z,d\rangle+\log Z_1$ and $\log Z_1\le -\min_s d_s$.
A small forward divergence $D(v\|z)$ alone does not give this certificate.

### Use a half step to lower the objective

Set $w=T_{1/2}(z)$. Now subtraction yields

$$
J(b)-J(z)=2D(b\|w)-D(b\|z)+D(bA\|zA)-2D(z\|w).
$$

Apply this once at $w$ and once at an arbitrary comparator $b$. Their
difference keeps track of the information lost through the sensor.

$$
\begin{aligned}
J(w)-J(b)+2D(b\|w)
 &=D(b\|z)-D(bA\|zA)\\
 &\quad-\big[D(w\|z)-D(wA\|zA)\big]\\
 &\le D(b\|z).
\end{aligned}
$$

Taking $b=z$ proves a decrease of at least $2D(z\|w)$. A minimizer
$b_*$ exists by continuity on the compact simplex. It is unique because
the state KL is strictly convex, the outcome KL is convex and the last
term is affine. Taking $b=b_*$ therefore gives

$$
D(b_*\|w) \le \tfrac12 D(b_*\|z).
$$

The optimizer is in the **first** argument of both divergences.
Iteration halves this upper bound at every step. It need not halve the
objective gap itself. The conclusion is an exact-arithmetic statement.

For $z_0=z$ and $z_{n+1}=T_{1/2}(z_n)$, the comparison inequality
also bounds the objective gap. Drop its nonnegative $2D(b_*\|z_{n+1})$
term and apply the halving bound $n$ times to obtain

$$
0 \le J(z_{n+1})-J(b_*) \le D(b_*\|z_n)
\le 2^{-n}D(b_*\|z_0).
$$

The shift by one step matters. The right side depends on the unknown
minimizer. For a stopping rule use the computable full-step certificate
at the current iterate instead.

## Check the two extreme sensors

- **Perfect sensor.** With $A=I$ the score is
  $\log(z_s^2/(r_s c_s))$. Thus $w_s$ is proportional to
  $\sqrt{r_s c_s}$, the [exact optimizer](PerfectSensor.lean).
  The full update is proportional to $r_s c_s/z_s$. Applying that rule
  twice returns the starting law. At the opening example the objective
  stays at $2[0.9\log(1.8)+0.1\log(0.2)]$ under the full step.
- **Uninformative sensor.** Identical rows make the outcome and
  ambiguity terms constant. Then $v=r$ is optimal in one step, and $w$
  is the normalized geometric mean of $z$ and $r$. The certificate
  $D(z\|v)$ equals the actual gap.

For numerical use, subtract the largest log weight before exponentiating.
Retain the log weights to evaluate divergences when a small positive
mass might underflow. A floating-point stopping rule needs an error
budget before it can serve as a rigorous inequality.

## Mathematical context and verification scope

This is the relative-smoothness argument of
[Lu, Freund and Nesterov](https://arxiv.org/abs/1610.05708) specialized to
negative entropy on a simplex. The two divergences bound the first-order
remainder between one and two times the reference divergence. This
explains the factor of two without a Euclidean smoothness assumption.

[SensorOptimality.excess](SensorOptimality.lean) supplies the expansion.
[ChannelDescent.lean](ChannelDescent.lean) proves the two update identities,
the full-step certificate and the half-step comparison. Its
`sparse_data_processing` allows zero channel entries and zero masses in the
comparator. It requires a positive reference and positive predictive mass
at every output. The preference and forecast must be positive for the
descent results. The proof of `reachable` propagates the initial output
condition through the positive iterates of `walk`.

`iterate_bound` and `gap_bound` take a minimizing law and its optimality
as hypotheses. Existence, uniqueness and the reduction that removes
unreachable outputs are mathematical arguments in this note. The
supplement leaves the catalog and its verification roster unchanged.

## Reproduce the Lean check

Run this block in Bash from the checkout with the pinned Mathlib cache
available. It compiles the imported sensor proof into a temporary
directory and checks the supplement with warnings treated as errors.

```bash
set -eu
root=$(git rev-parse --show-toplevel)
proofs="$root/specs/mathematical-foundations"
cd "$root/lean"
lake --wfail build FepSketches.finite_information
scratch=$(mktemp -d)
trap 'rm -f "$scratch/SensorOptimality.olean"; rmdir "$scratch"' EXIT
lake env lean -R "$proofs" -DwarningAsError=true \
  -o "$scratch/SensorOptimality.olean" "$proofs/SensorOptimality.lean"
LEAN_PATH="$scratch" lake env lean -R "$proofs" -DwarningAsError=true \
  "$proofs/ChannelDescent.lean"
```

The last command prints ten axiom reports for the update identities,
comparison, descent, certificate, halving, data processing, reachability
and both iteration bounds.
