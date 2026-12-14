# From a finite noisy channel to three extrema in Coq

[Model](../README.md) · [Compare the three measurements](../coordinates.md) · [Optimization and ties](decisions.md) · [Replay](replay.py)

How can a channel maximize the gap in one coordinate and fall short of
the maximum in another? The distinction is already present in two real
polynomial equations. This second proof derives their common target from
a finite channel and constructs their unique roots. It uses Coq's real
library independently of the [Lean argument](../Coordinate.lean).

## From eight conditional masses to information

A hidden bit and the first report are independent fair bits. The second
report equals their parity followed by an independent flip with probability
$e\in[0,1]$. [Channel.v](Channel.v) enumerates both rows of the conditional
law. Within each row the four entries are two copies each of $e/2$ and
$(1-e)/2$. The marginal of either report remains fair, while the predictive
law of the pair assigns $1/4$ to every cell. The mutual information in nats
is the mean over the two rows of the sum of $p\ln(p/(1/4))$ over the cells.
The theorem `channel_information` evaluates that sum as

$$
s(e)=\ln 2+e\ln e+(1-e)\ln(1-e).
$$

A zero cell contributes zero by its weight, so the deterministic flips
require no limit of the logarithm. [Information.v](Information.v) proves
that the target $w=\exp(-4s(e))$ rises strictly from $1/16$ to $1$ on the
first half of the interval and reflects about $1/2$.

## Why both roots exist and are unique

[Radii.v](Radii.v) gives the fixed radius $y=\sqrt{1-\sqrt w}$. For
$w\ge 1/9$ the free radius is $x=\sqrt{(1-w)/2}$. For $0<w<1/9$ the
continuous polynomial $w-(1-x)^3(1+3x)$ changes sign between $2/3$ and
$1$. The intermediate value theorem supplies a root strictly between them.
At $x=2/3$ both branches must hold. In fact `join_constraint` proves that
replacing $3$ by any other coefficient in $1+3x$ breaks the join.

The theorem `channel_radii` connects the finite information calculation
to the matched products. It establishes existence and pointwise uniqueness
on the probability interval. The comparisons require neither continuity of
the radii nor a separately supplied solution. The construction uses classical
real analysis and supplies no floating-point algorithm.

## Where the coordinate matters

Write $U=1/(1-x)$ and $V=1/(1-y)$. The [comparison lemmas](Comparison.v)
control the ratio and span across the branch change. The final
[theorems](Extrema.v) apply to the constructed radii.

| Result | Attainment |
| --- | --- |
| `deterministic_order` | $V/U$ and $V-U$ both attain their maxima exactly at $e=0,1$. |
| `fair_order` | Their minima are $1,0$, both attained only at $e=1/2$. |
| `inverse_order` | $1/U-1/V=y-x$ reaches $\sqrt{2/3}-2/3$ exactly at $t,1-t$, where $1/64<t<1/2$ and $w(t)=1/9$. |

The [preference optimization](decisions.md) proves that these two
radii give the first attainable ties. It characterizes strict reversal
and the open interval separating the two preference families. This
result assumes the specified binary channel and unit costs.
[The range proof](attainment.md) fills the entire interval between
the optimal gap and the neutral gap, including both endpoints.

## Replay and inspect the assumptions

Use Python 3.11 or newer with jsCoq 0.17.1 on `PATH` and the bundled
`coq-reals.coq-pkg`. From the repository root run

```sh
python3 -I -B specs/mathematical-foundations/variable-noise/independent/replay.py
python3 -B specs/mathematical-foundations/variable-noise/independent/test_replay.py
```

The runner checks the library digest, combines the nine files in dependency
order and submits one fresh source file to jsCoq. The JSON output includes
the nine source digests, all 96 dependency reports and the nine final
signatures checked against the [expected statements](statements.json). The allowlist admits only the two decisions used by classical
Dedekind reals, functional extensionality and classical logic. The pinned
engine may warn that evaluation falls back to call-by-value. Its warning is
retained in the output. The runner is an optional research check outside the
catalogue and release gates.
