# Optimizing coupled futures on a finite path space

A binary system stays fixed for two times. Its feasible paths are $00$ and
$11$, equally probable under the forecast. A perfect report at each time
has preference for zero of $0.9$ and $0.1$ respectively. Applied separately,
the [one-report objective](channel-descent.md) gives probability of zero
$0.75$ at the first time and $0.25$ at the second. Which path law has
these marginals? None. Every feasible path gives the same state twice.

## Charge path complexity once

Fix a policy. Let $X$ be a nonempty finite set of admissible trajectories,
$r$ a positive forecast on $X$, and $b$ any law on $X$. Each report block
has its own finite alphabet, stochastic kernel $A_i$, positive preference
law $c_i$ and nonnegative weight $\lambda_i$. Use $m_i(b)=bA_i$ and
$W=\sum_i\lambda_i$. Write $D$ for KL divergence in nats. Define

$$
J(b)=D(b\|r)+\sum_i\lambda_i
\left[D(m_i(b)\|c_i)+\sum_x b(x)H(A_i(\cdot\mid x))\right].
$$

This is a choice of path extension of the
[generalized future cost](energy-functionals.md). One path divergence
keeps dependence across times. In the example the three reference laws
give products $0.5(0.9)(0.1)$ and $0.5(0.1)(0.9)$. For unit weights the
minimizer is proportional to their cube roots, giving the fair law.
The computation follows by combining the three divergences into three
times the divergence to that law plus a constant.

Fix the path support before optimizing. Disallowing a trajectory removes
it from $X$. Kernel entries can vanish. Every retained report must have
positive predictive mass at the initial positive law $z$. Reachability then
persists under every finite update. Dropping impossible reports from a
preference law of mass $a>0$ on reachable reports and renormalizing
subtracts $-\log a$ from the unweighted block cost. Restore the constant
when comparing different supports or policies.

## How much can the belief move?

Set $h_i(x)=H(A_i(\cdot\mid x))$. On the simplex a score is

$$
d_z(x)=\log\frac{z(x)}{r(x)}+
\sum_i\lambda_i\left[h_i(x)+
\sum_y A_i(y\mid x)\log\frac{m_i(z)(y)}{c_i(y)}\right].
$$

The omitted derivative is constant across paths. The exact remainder
$J(b)-J(z)-\langle b-z,d_z\rangle$ equals
$D(b\|z)+\sum_i\lambda_i D(m_i(b)\|m_i(z))$. By data processing it lies
between $D(b\|z)$ and $(1+W)D(b\|z)$. The upper coefficient is attained
when every block reads out the whole path. For a discussion of this
form of relative smoothness see [Lu, Freund and Nesterov](https://doi.org/10.1137/16M1099546).

Define $w(x)\propto z(x)\exp(-d_z(x)/(1+W))$.
[PathDescent.lean](PathDescent.lean) proves, for every comparator $b$,

$$
J(w)-J(b)+(1+W)D(b\|w)\le W D(b\|z).
$$

Taking $b=z$ gives descent. From $z_0=z$, repeat this update and
write $\rho=W/(1+W)$. Given a minimizing law $b_*$, the checked bounds are

$$
D(b_*\|z_n)\le \rho^nD(b_*\|z_0),\qquad
J(z_{n+1})-J(b_*)\le W\rho^nD(b_*\|z_0).
$$

The divergence has the minimizer first. With zero total weight the first
step recovers $r$. With three unit-weight perfect readings of one persistent
bit and uniform references, a step of length $s$ multiplies log odds by
$1-4s$. The half step cycles between $0.8$ and $0.2$. The quarter step
reaches $0.5$ directly.

## When grouping reports changes the loss

For two unit-weight reports and a product preference, separate block costs
minus joint block cost equal $I(Y;Z\mid X)-I(Y;Z)$. To see this, expand
each cost as expected negative log preference minus information about
$X$. The preference terms cancel. Repeating one perfect fair bit gives
$-\log 2$. In contrast, draw a fair bit $Y$ independently of the fair
state $X$ and use $Z=X\oplus Y$. Only the pair reveals $X$, giving
$+\log 2$. Thus even the sign depends on the observation law.

The proof accepts kernels directly and makes no independence assumption
between report blocks. To use a transcript, specify its joint kernel.
The comparison does not imply that a constrained product approximation,
a changing forecast, or an adaptive observation rule descends. See
[Parr and Friston](https://doi.org/10.1007/s00422-019-00805-w) for the
distinct treatment using one-step transition priors.

## Reproduce the checks

Run from a checkout with the pinned Lean dependencies and Python 3.11+.
The [numerical controls](verify_path_descent.py) exercise the examples,
sparse sensors and comparators on the boundary. Lean checks the algebra,
comparison and iteration bounds for generic finite kernels. Existence of
a minimizer is supplied as a hypothesis for the two iteration bounds.
The [grouping supplement](report-grouping.md) proves the signed identity
and both strict sign criteria. The bit examples are numerical illustrations.

```bash
set -eu
root=$(git rev-parse --show-toplevel)
proofs="$root/specs/mathematical-foundations"
python3 -I "$proofs/verify_path_descent.py"
cd "$root/lean"
lake --wfail build FepSketches.finite_information
scratch=$(mktemp -d)
trap 'rm -f "$scratch/SensorOptimality.olean" "$scratch/ChannelDescent.olean"; rmdir "$scratch"' EXIT
for unit in SensorOptimality ChannelDescent; do
  LEAN_PATH="$scratch" lake env lean -R "$proofs" -DwarningAsError=true \
    -o "$scratch/$unit.olean" "$proofs/$unit.lean"
done
LEAN_PATH="$scratch" lake env lean -R "$proofs" -DwarningAsError=true \
  "$proofs/PathDescent.lean"
```
