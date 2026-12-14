# How grouping reports changes the objective

This note proves the comparison in [Optimizing coupled futures](path-descent.md)
and section 4.1.7 of the manuscript. The calculation holds at a fixed path
law. Its sign does not determine the difference between optimized values.

The [noisy parity example](preference-bounds.md) gives sharp limits
for the contribution from a bounded joint preference and proves
when a tie or strict reversal is attainable.

## Keep the same preferences

Fix any finite path law $b$ on $X$. For each path $x$, specify a joint
report distribution $a_x$ over $Y\times Z$. Let $c,d$ be positive
preference distributions on the two report alphabets. The predictive law
of the pair is $P=\sum_x b(x)a_x$. Use the actual marginals of $a_x$
for separate reports. For unit weights the first report costs

$$
B_Y=D(P_Y\|c)+\sum_x b(x)H((a_x)_Y).
$$

Define $B_Z$ analogously. The joint report costs
$B_{YZ}=D(P\|c\otimes d)+\sum_x b(x)H(a_x)$. Both formulations
charge a single path divergence, so that term cancels. The expected
negative log preference also cancels because the log of a product adds.
The entropy terms give

$$
B_Y+B_Z-B_{YZ}=\sum_x b(x)I_{a_x}(Y;Z)-I_P(Y;Z).
$$

This keeps the original product preference, including mass it assigns to
unreachable pairs. A renormalized preference on the reachable set changes
the constant. The equality need not hold with a different joint preference.

## Two signs and two strict cases

- When the reports are independent conditional on every path, the first
  term is zero. Dependence between the predictive reports then makes the
  separate cost strictly smaller. Two perfect copies of one fair bit
  give a difference of $-\log 2$ nats.
- When the predictive reports are independent, the second term is zero.
  A single positive-mass path with dependent reports then makes the
  separate cost strictly larger. Take a fair bit $X$, an independent
  fair bit $Y$, and $Z=X\oplus Y$. Only the pair reveals $X$. The
  difference is $+\log 2$ nats.

## A preference for the relationship itself

Suppose the pair should usually agree. Use a positive normalized joint
preference $e$ and keep $c,d$ in the separate costs. They need not be
the marginals of $e$. Subtracting two joint cross entropies gives

$$
\Delta_e(b)=B_Y+B_Z-B_{YZ,e}
=\sum_x b(x)I_{a_x}(Y;Z)-I_P(Y;Z)
+ \mathbb E_P\log\frac{e(Y,Z)}{c(Y)d(Z)}.
$$

The last term lies between the smallest and largest log ratios on
pairs with positive predictive mass. In particular, a uniform bound
on the absolute log ratio smaller than the magnitude of the original
gap guarantees that the sign persists. This compares expectations
under the same predictive law. The correction need not equal the
mutual information of the preference law.

## A reversal after optimizing

Take $X$ to be a path bit with a fair forecast $r$. Draw an independent
fair bit $Y$ and set $Z=X\oplus Y$. With candidate probability
$b(1)=t$, the predictive masses in the order $00,01,10,11$ are
$((1-t)/2,t/2,t/2,(1-t)/2)$. The pair reveals the path. Either
report alone remains fair at every $t$.

Give the joint preference the same four-cell form with parameter
$0<\delta<1$. Both marginal preferences are fair for every $\delta$.
Put $q=(1-\delta,\delta)$ and include the path divergence once on each
side. The separate and paired objectives reduce to

$$
S(b)=D(b\|r)+2\log 2,\qquad
T(b)=D(b\|r)+D(b\|q)+\log 2.
$$

At the fair forecast $S(r)-T(r)=\frac12\log(16\delta(1-\delta))$.
The difference changes sign at $\delta=1/2\pm\sqrt3/4$.
Let $s=r$ minimize $S$. For $T$, normalize the two weights
$\sqrt{1-\delta},\sqrt\delta$ to obtain the law $v$. Expanding the
logarithms gives $T(b)-T(v)=2D(b\|v)$, so $v$ is the unique minimizer.
Consequently

$$
S(s)-T(v)=\log(1+2\sqrt{\delta(1-\delta)})>0.
$$

At $\delta=0.01$ the separate cost wins at the fair forecast.
After optimization, the paired cost wins. For any kernels, whenever
the two minima exist, evaluating the gap at their minimizers brackets
the difference of minima,

$$
\Delta_e(s)\le S(s)-T(v)\le \Delta_e(v).
$$

The left inequality uses $T(v)\le T(s)$. The right uses $S(s)\le S(v)$.
This bracket holds without a uniqueness assumption. The comparison
uses the full path simplex at fixed policy throughout.

## Proof and controls

[ReportGrouping.lean](ReportGrouping.lean) proves the identity and both
weak and strict sign criteria. `supported_kl` needs positive reference
mass only on occupied atoms. `sparse_information` uses that property
for a joint law and the product of its marginals. This covers
deterministic observations and zero rows or columns. `early_forecast`
and `late_forecast` show that taking marginals commutes with averaging
over paths. `signed_gap` combines these identities. No independence
assumption is needed for the equality.

`change_preference` and `joint_preference_gap` give the correction
and the resulting identity. `correction_bounds` proves both bounds
on occupied pairs. `bracket_minima` proves the general comparison
assuming minimizers. The closed forms for the binary example are
derived above and tested numerically. The Lean result does not
construct those minimizers.

From the repository root, with the pinned Lean dependencies and Python
3.11 or later, run the [numerical controls](verify_path_descent.py)
and check all fourteen theorem declarations. The Python checks include 256
comparisons with sparse rows and 505 points on the parity cost curves.

```bash
set -eu
python3 -I specs/mathematical-foundations/verify_path_descent.py
cd lean
lake --wfail build FepSketches.finite_information
lake env lean -DwarningAsError=true ../specs/mathematical-foundations/ReportGrouping.lean
```
