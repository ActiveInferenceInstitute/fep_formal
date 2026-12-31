# Exact minima at two state resolutions

What does grouping cost when each model chooses its own future law?
For one policy and one future step, let $f$ and $g$ be the fine and grouped
minimum future costs in nats. We compute $y=g-f$ for the three partition
records and `overlap-asymmetric` in the [exchange](fixtures/formal-exchange.json).
The [probe](algebraic_probe.py) checks that `partition-posterior`,
`partition-mismatch` and `partition-predictive` share their future inputs.
The supplied trial law drops out. Recognition enters only at the end.
For an application, see [where a ranking reverses](recognition.md#which-parameters-change-the-choice).

## Turn row products into a global minimum

For prediction $r$, sensor $A$, report preferences $c$ and fixed observed
cost $V$, the [conditional generalized free energy](README.md#follow-the-three-costs) is

$$
J_V(b)=V+D(b\Vert r)+D(bA\Vert c)+\sum_i b_i H(A_i).
$$

Here $D$ is KL divergence and $H$ is entropy. Minimize over $b\ll r$.
Take $r$, $c$ and a proposed law $a$ strictly positive, as in these records.
Choose a positive integer $n$ clearing the denominators of $A$ and form

$$
P_i=\left(\frac{a_i}{r_i}\right)^n
\prod_{j:A_{ij}>0}\left(\frac{(aA)_j}{A_{ij}c_j}\right)^{nA_{ij}}.
$$

Split the state log ratio at $a$ and the report log ratio at $aA$.
The entropy contributes the $-\log A_{ij}$ terms. This gives

$$
J_V(b)=V+\frac{1}{n}\sum_i b_i\log P_i +
D(b\Vert a) + D(bA\Vert aA).
$$

If every $P_i=L$, the weighted mean of the log products is $\log L$.
Both divergences are nonnegative, and the first vanishes only at $b=a$.
Thus $a$ uniquely attains $V+\log L/n$ even allowing competitors with
zero entries. See `marginal_profile` and `row_optimum` in [Minimum.lean](Minimum.lean).

Set $V=0$ at both resolutions. The fine forecast is $r=(1,1,2)/4$.
For grouping $G$, the cell forecast is $t=rG$. The pooled sensor is
$B=RA$, where $R_{zi}=r_iG_{iz}/t_z$ on occupied cells. Apply the
same calculation to $(t,B,c)$ with a fresh candidate.

## Pool two deterministic states

The [partition](PartitionOptimum.lean.in) has sensor rows $(1,0)$,
$(0,1)$ and $(1/2,1/2)$, with $c=(1,2)/3$. Take $n=2$.
Since $P_2/\sqrt{P_0P_1}=a_2^2/(a_0a_1)$, equal products force
the third mass to be the geometric mean of the first two. Write

$$
a=(z^2,1,z)/S,\qquad S=1+z+z^2,\qquad z>0.
$$

The square roots of $P_0$ and $P_1$ are $3(4z^4+2z^3)/S^2$ and $3(z+2)/S^2$.
Hence $4z^4+2z^3=z+2$ and $f=\log(3(z+2)/S^2)$.
Pooling the first two states makes both sensor rows fair. The cell
forecast $(1/2,1/2)$ is optimal, with common product $9/2$. Thus

$$
g=\frac{1}{2}\log(9/2),\qquad \exp(2y)=\frac{S^4}{2(z+2)^2}.
$$

## Split the middle state across two cells

In `overlap-asymmetric` the middle state splits equally and the outer
states go to opposite cells. With $c=(3,2,1)/6$, the two sensors are

$$
A=\frac{1}{6}\begin{pmatrix}3&3&0\\0&6&0\\0&2&4\end{pmatrix},
\qquad B=\frac{1}{15}\begin{pmatrix}5&10&0\\0&7&8\end{pmatrix}.
$$

For the [fine law](AsymmetricFine.lean.in) write $a=(x,1,w)/Z$ with
$Z=1+x+w$. The middle report has mass $s/Z$ for $s=1+x/2+w/3$.
With $n=6$, divide by the middle row product $P_1=(12s/Z^2)^6$.

$$
\frac{P_0}{P_1}=\left(\frac{4x^3}{3s}\right)^3,\qquad
\frac{P_2}{P_1}=\left(\frac{3w^5}{2s^2}\right)^2.
$$

Setting both ratios to one and eliminating $s$ gives $27w^5=32x^6$.
Put $u=w/(2x)>0$. Then $x=27u^5$ and $w=54u^6$. Using $4x^3=3s$ gives

$$
52488u^{15}=36u^6+27u^5+2,\qquad
f=\log F(u),\qquad F(u)=\frac{16x^3}{Z^2}.
$$

The [cell calculation](AsymmetricCells.lean.in) uses $t=(3,5)/8$.
For a cell law $(v,1-v)$ with $0<v<1$, the middle report has mass
$m/15$ where $m=7+3v$. With $n=15$, equating products gives

$$
5^5\cdot 7^7 v^{20}m^3=2^{13}\cdot 3^{20}(1-v)^{23}.
$$

The common product is $C(v)^5$. Using both solutions gives

$$
C(v)=\frac{256v^4m^2}{75},\qquad
g=\frac{1}{3}\log C(v),\qquad \exp(3y)=\frac{C(v)}{F(u)^3}.
$$

## Read the bounds and restore recognition

[Root existence](AlgebraicRoots.lean.in) follows from opposite endpoint
signs and continuity. Each listed interval $(M/10^{30},(M+1)/10^{30})$ contains
a solution. The uniqueness result above concerns the minimizing laws.

| Parameter | $M$ |
| --- | --- |
| $z$ | 812198440869924696939737855655 |
| $u$ | 530977063893708400208394451277 |
| $v$ | 509354087344991832668154347906 |

[The penalty bounds](AlgebraicMinima.lean.in) use opposite endpoints
for numerator and denominator. For $0<\ell<z<h$, a lower bound on
$\exp(2y)$ is $(1+\ell+\ell^2)^4/(2(h+2)^2)$. Read `LogBand` as
$N/10^{27}\le\exp(ky)\le(N+1)/10^{27}$ with the following values.

| Problem | $k$ | $N$ |
| --- | --- | --- |
| Partition records | 2 | 2360352651103868096925025989 |
| `overlap-asymmetric` | 3 | 1778236494201096822288059532 |

For posterior $p$ and [recognition](recognition.md) $q\ll p$, the full
optimized gap is $y-d$ with $d=D(q\Vert p)-D(qG\Vert pG)$.
In `overlap-asymmetric`, $p=r$ and $q=(1/2,0,1/2)$ give $qG=(1/2,1/2)$
and $\exp(2d)=2/(16/15)=15/8$. Comparing on scale six shows that
recognition loss exceeds the positive future penalty. The grouped
minimum is lower because $\exp(3y)<15/8$ implies

$$
\exp(6(y-d))=\frac{\exp(3y)^2}{(15/8)^3}<\frac{8}{15}<1.
$$

From the FEP_Formal root, print the generated Lean source
and run the [Lean checks](../../tests/test_state_resolution.py) in a
[prepared workspace](README.md#check-the-examples-in-lean).

```sh
uv run --locked python -m specs.ontology-bridge.algebraic_probe
uv run --locked pytest -q -n 0 --no-cov tests/test_state_resolution.py \
  -k 'algebraic_minima or shifted_root_brackets'
```
