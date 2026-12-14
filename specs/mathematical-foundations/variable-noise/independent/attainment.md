# Which cost gaps can a preference attain?

[Preference minima](decisions.md) · [Coq proof](Attainment.v) · [Lean statement](../NoiseRange.lean) · [Replay](README.md#replay-and-inspect-the-assumptions)

A first tie answers a sign question. How large or small can the
difference become, and could some intermediate values be missing?

In the one-step parity model let $s$ be the signal in nats, $B\ge 1$
the bound on the preference ratios and $r=1-1/B$. Write $P$ for the
[minimum ratio product](decisions.md#how-the-optimizer-changes-at-three)
in the chosen family. The theorem `gap_range` gives the exact answer
for the sum of the separate costs minus the joint cost.

$$
\{\Delta : \text{the table is feasible}\} =
\left[s+\tfrac14\ln P,\;s\right].
$$

The lower endpoint comes from an optimizing preference. The upper
endpoint comes from the neutral table with every ratio equal to one.
At $B=1$ both coincide, so the interval is a singleton. Both deterministic
channels and the fair flip are included.

## Why there can be no holes

The four positive ratios $a,b,c,d$ sum to four. Pairwise arithmetic
and geometric mean bounds give

$$
abcd \le \frac{(a+b)^2(c+d)^2}{16} \le 1.
$$

Start at an attaining table for $P$. Interpolate each ratio $a$ by
$(1-t)a+t$, with $0\le t\le1$. The segment stays in the ratio box,
its entries still sum to four, and a fair row or column remains fair.

The product is a continuous polynomial in $t$. It takes the values $P$
and $1$ at the endpoints. The intermediate value theorem gives every
target product between them. This proof needs no monotonicity assumption
on the interpolated product. For a proposed gap $g$ in the stated interval,
choose the target $\exp(4(g-s))$. Applying the [cost identity](decisions.md#why-the-minimum-decides-the-sign)
to an attaining table gives $g$.

## A boundary case with unequal families

At $B=3$ the free minimum is $1/9$ and the fixed minimum is $25/81$.
The two intervals share the upper endpoint $s$. Their lower endpoints
are respectively $s-\ln(3)/2$ and $s+\ln(5/9)/2$. At a fair flip $s=0$,
every gap is nonpositive. The uniform table attains zero in each family.

The proof concerns feasibility under the model's unit costs and fair
separate preferences. It assigns no probability to any gap and makes
no claim about how many preferences attain the same value.
