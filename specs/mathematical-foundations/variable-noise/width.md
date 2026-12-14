# How wide is the interval where preserving margins changes the decision?

[Interactive charts](index.html#width) · [Exact brackets](peak.json) · [Peak theorem](NoisePeak.lean) · [Model and assumptions](README.md)

Imagine an experimenter specifies the smallest allowed preference ratio.
A ratio of 1 requires a fair preference. A ratio of 1/3 allows each entry
to range from one third to three times its fair mass. This choice of
coordinate changes how we compare the sizes of two permitted ranges.

For the [one-step parity experiment](README.md), let $U$ and $V$ be the
first free and fixed ties at the same flip probability $e$. Set

$$
x = 1 - 1/U, \qquad y = 1 - 1/V, \qquad
W = 1/U - 1/V = y-x.
$$

For a ratio floor strictly between $1/V$ and $1/U$, some freely chosen
preference reverses the ranking and every preference preserving both
margins gives a positive gap. Here $W$ measures the length of this open
interval. The [coordinate comparison](coordinates.md) proves that the upper span
$V-U$ and the relative change $V/U$ peak at deterministic flips. No probability distribution over preferences is assumed.

## Which noise levels maximize the width?

**The largest possible width is $\sqrt{2/3}-2/3$, about 0.149830.** It
occurs exactly when $U=3$, at two flip probabilities near 0.03265135 and
0.96734865. Even in a deterministic channel the interval is narrower.
At a fair flip the two thresholds coincide and the width vanishes.

The [core equality](NoiseWidth.lean) comes from the cost identity. At each
first tie the minimum product of the four preference ratios is
$\exp(-4s(e))$, where $s(e)=\ln 2+e\ln e+(1-e)\ln(1-e)$ in nats.
Equating the two products gives the branch equations

$$
(1-y^2)^2 =
\begin{cases}
  1-2x^2 & x \le 2/3, \\
  (1-x)^3(1+3x) & x > 2/3.
\end{cases}
$$

The change occurs when $x=2/3$, where the common product is $1/9$ and
$y=c=\sqrt{2/3}$. The [peak proof](NoisePeak.lean) bounds each side
directly.

- **Below the change**, $y<c$ and $x^2=y^2(1-y^2/2)\ge c^2 y^2$.
  Thus $W\le(1-c)y<(1-c)c=c-2/3$.
- **Above the change**, put $d=x-2/3>0$. We have
  $1-y^2\ge 1/3-4d/3$. For $d>1/4$ the right side is negative.
  For $0<d\le1/4$, subtracting the squared right side from the squared
  left side gives $d^2(2/9-3d^2)\ge0$. It follows that
  $y^2\le2/3+4d/3<(c+d)^2$, so again $W<c-2/3$.

The maximum requires $s(e)=\ln(9)/4$. The signal is continuous and
falls strictly from $\ln 2$ to zero as $e$ moves from zero to one half.
There is one root on that interval. Reflection gives the only other
root. See `NoisePeak.sharp`, `characterize` and `two_maximizers`.

## How quickly does the interval close near a fair flip?

On the first branch, when $0<s(e)\le\ln(9)/4$, the identity
$2(y-x)(y+x)=y^4$ gives the quantitative estimate

$$
\frac{y^5}{32} < W-\frac{y^3}{4} < \frac{y^5}{18}.
$$

The exact remainder is $y^7/(8(y+x)^2)$. Since $y/2<x<y$, the two
bounds follow. The expansion variable is the displacement of the fixed
ratio floor. The [Lean theorem](NoiseWidth.lean) uses direct inequalities
and needs no limiting argument.

At $e=0$, the common product is $1/16$. Testing rational box sizes gives
$U>37/10$ and $20/3<V<15/2$. These imply $W<y^3/4$, so the lower
bound fails past the branch change. [NoiseBoundary](NoiseBoundary.lean)
proves this counterexample and the zero-width fair case.

## How to check the result

Run the [Lean replay and numerical tests](README.md#reproducing-the-calculations).
The [probability checker](peak.py) bisects the decreasing half of the
signal curve 72 times using rational bounds. For each positive logarithm
argument it removes a power of two to leave $1\le q\le2$. With
$t=(q-1)/(q+1)$, the first $N=32$ terms of
$2\sum_{j\ge0}t^{2j+1}/(2j+1)$ underestimate or equal $\ln q$.
The omitted tail is at most $2t^{2N+1}/((2N+1)(1-t^2))$. The checker
propagates both endpoints even for negative coefficients. Integer square
roots enclose the maximum itself. Each [reported interval](peak.json)
has width $2^{-73}$. Use `peak.py --write` to regenerate them.

Two optional algebra checks cover parts of the comparison. With jsCoq
0.17.1 and Z3 available on the executable path, run the following from
this directory.

```sh
python3 -I -B check_algebra.py
```

- [Coq](NoiseWidth.v) clears denominators using $x=a/c$ and $y=b/c$ for
  integers with $0\le a<b<c$. It proves the fifth-order inequalities
  under the cleared product identity. It assumes no rationality of the
  original thresholds.
- [Z3](NoiseWidth.smt2) checks the two real polynomial branches, strict
  inequalities, the junction, and three satisfiable controls, including
  a tail counterexample. The queries start from the product equations.

Neither algebra check constructs the channel, derives the cost identity
or proves existence of the two signal roots. These remain Lean results.
Independent formal verification of the whole argument remains open.
