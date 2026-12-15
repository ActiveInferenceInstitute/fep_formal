# An independent Coq proof for the priced binary sensor

[Priced selector](../README.md) · [Lean optimizer](../optimizer/README.md) ·
[Coq source](Priced.v) · [Public theorem types](signatures.json)

With a fair binary state, one binary action, positive information price
$\lambda$ and finite preference logit $v$, the optimal ordered channel
is unique. The controller strictly beats **every** blind randomized
action precisely for

$$
{-v_c} < v < v_c,\qquad
v_c=\ln 3+2\lambda\ln\cosh((\ln 2)/\lambda).
$$

At $v\ge v_c$ always choose zero. At $v\le -v_c$ always choose one.
Both statements include equality. For a start at $4\ln 2$ and allowed
displacement $L$, a strict gain is attainable exactly when
$4\ln 2-v_c<L$. The proof includes the case of a negative budget,
which admits no final logit.

The earlier [conditional budget theorem](../conditional/Threshold.v)
assumed upper and lower score estimates. This development derives the
sign region directly from the cost. It uses Coq's standard real
numbers independently of the Lean implementation. There is no checked
translation between proof assistants. The result concerns the same
one-step model, with a marginal outcome forecast evaluated before the
sampled action is revealed. It excludes other priors, intermediate
reports, multistep control and generalized free energy.

## From an ordered channel to conditional errors

For $S$ uniform and $p=P(A=1\mid S=0)$, $q=P(A=1\mid S=1)$,
write $z=(p+q)/2$, $r=P(S=1\mid A=0)$ and $x=P(S=0\mid A=1)$.
The fair prior and the action probabilities give

$$
(1-z)r+z(1-x)=1/2,\qquad p=2zx,\qquad q=2z(1-x).
$$

The Coq names `alpha` and `beta` reconstruct $p,q$. They correspond
to $1-c.a,1-c.b$ in Lean. A null action permits any conditional error.
Uniqueness refers to $p,q$, since two descriptions can differ freely
on null rows. `every_channel` constructs a posterior description for
every ordered pair in the closed square and `bounded_actions` proves
the reverse inclusion.

A match emits the initial bit. A mismatch emits a fresh fair bit.
Write $f=3/4-(p+q)/4$ for the marginal probability of outcome zero,
$e=(1+p-q)/2$ for mismatch probability and $h=\ln 2$. For a finite
$v$, `pref` gives $\sigma(v)=\exp(v)/(1+\exp(v))$. The cost is

$$
C=D(f\Vert\sigma(v))+he+\lambda I(S;A).
$$

Here $D$ is binary relative entropy in nats. `channel_cost` computes
information as the sum of four joint-cell terms
$w(\ln w-\ln w_{\rm independent})$. A cell with zero joint mass
contributes zero. `four_cells` proves that this sum equals
$(1-z)D(r\Vert 1/2)+zD(x\Vert 1/2)$, including missing actions.
`ordered_cost` carries the identity into the physical cost.

## Why the scalar equation suffices

The proof uses the exponential tangent inequality to establish strict
binary KL positivity away from the target. It treats a zero observation
mass separately. `exact_regret` gives the following decomposition for
target action mass $d$ and target conditional errors $a,b$ satisfying
the two tilt relations and fair-state constraint. Write $f_d=3/4-d/2$.

$$
\begin{aligned}
C-C_*={}&D(f\Vert f_d)\\
 &+\lambda\big[(1-z)D(r\Vert a)+zD(x\Vert b)\big]\\
&+\left[(v-\operatorname{logit}(f_d))/2+\lambda u\right]\,(z-d).
\end{aligned}
$$

For $m=h/\lambda$ and $k=\ln\cosh m$, put
$E(u)=(\exp u-\exp(-m))/(\exp m-\exp(-m))$. The bracket
$-k\le u\le k$ gives positive errors $a=E(-u)$ and $b=E(u)$ at most
$1/2$. `bracket_tilt` proves
$\ln(1-b)-\ln a=u+m$ and $\ln b-\ln(1-a)=u-m$.

Inside the strict region put $d=3/2-2\sigma(v+2\lambda u)$ and solve
$(1-d)a+d(1-b)=1/2$ for $u$ in the open bracket.
`endpoints` gives opposite signs. `interior_root` applies the
intermediate value theorem. `mass_interior` proves $0<d<1$ at a root.
At this root the linear term in the regret vanishes.
`solution_from_root` then establishes optimality. Two optimal channels
agree in both coordinates and hence in $d$. The inverse logit recovers
$u$, yielding `unique_root`. This argument does not assume that all
intermediate values of the trial mass are feasible.

At the high boundary use $d=0$, $u=-k$ and at the low boundary
$d=1$, $u=k$. The last term has the correct one-sided sign on each
branch. `constant_zero` and `constant_one` establish unique optimality
on the closed tails. `all_channels` covers every positive price.
`active_channel` proves $p<q$ at an interior root, so no blind
channel $p=q$ can tie. `strict_region` and `exact_budget` finish the
comparison without an assumed forecast bound or witness estimate.

## Offline replay and numerical controls

With the [pinned jsCoq environment](../../../selector-coq/README.md)
available, run from the repository root.

```sh
study=specs/mathematical-foundations/selector-budget/information/coq
python3 -IB "$study/replay.py"
python3 -IB "$study/controls.py"
```

[The verifier](replay.py) checks the proof and shared engine hashes,
the complete statement roster and the printed dependencies. By default
it traverses dependencies jointly through an opaque proof wrapper.
Use `--separate` to issue an assumption query per proof. Run one
jsCoq process at a time because the pinned CLI extracts libraries into
a shared directory. The real library and the allowed classical principles
are those of [the selector replay](../../../selector-coq/replay.py).
The JavaScript backend can report its fallback from VM computation
to reduction by value. The proof uses no extra postulates.

[The numerical check](controls.py) reconstructs all 1,089 ordered
channels on a grid with denominator 32. Three conditional probabilities
on each absent action give 1,093 posterior descriptions. The probability
identities use exact rationals and the independent logarithmic comparison
uses 80 decimal digits. At unit price and neutral preference, switching
from $(1/3,2/3)$ to $(2/3,1/3)$ preserves information and reverses
the sign of the gain. This control catches orientation errors that an
information-only comparison misses. The finite-precision diagnostics
and their correspondence to the proof remain separate from the
real-arithmetic theorem. No catalogue or release status is changed.
