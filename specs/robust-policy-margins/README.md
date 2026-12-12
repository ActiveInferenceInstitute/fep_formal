# How far can a belief move before a policy loses?

[Open the interactive study](lab.html) locally in a browser. The two
examples start with the same expected loss gap. Both have the same range
of statewise loss differences, yet the first possible ties occur at
different distances. The [manuscript discussion](../../docs/manuscript/05a_mathlib_maturity.md)
works through the example with less mass at the highest score.

## A sharp comparison for fixed policies

Let $p$ be a probability law on a finite state space and let $A,B$ be
two fixed real-valued loss vectors. Write $d_s=B_s-A_s$ so that a
positive score $g(p)=\mathbb E_p d$ favors A. For any interval
$[\ell,u]$ containing the scores,

$$
|g(q)-g(p)|\le (u-\ell)\,\mathrm{TV}(p,q),\qquad
\mathrm{TV}(p,q)=\tfrac12\sum_s|p_s-q_s|.
$$

Subtract the midpoint of the interval from the scores. This leaves
the change in expectation unchanged because the signed mass change
sums to zero. Bounding each centered score gives the inequality.
The downward change attains this bound exactly when every state that
loses mass has score $u$ and every state that gains mass has score
$\ell$. The condition is vacuous for unchanged coordinates.

With $\ell=\min_s d_s$ and $0\le r\le 1$, the
[Lean development](PolicyMargins.lean) establishes equality of two
attained optima.

$$
\min_{q:\,\mathrm{TV}(p,q)\le r}\mathbb E_q d
=\max_{c\ge\ell}\left\{\mathbb E_p\min(d,c)-(c-\ell)r\right\}.
$$

Every cap gives a valid lower bound by applying the range inequality to
the capped score. Choose an attained score $c$ with
$p(d>c)\le r\le p(d\ge c)$. Remove all the mass above it and,
when needed, take the same fraction from every state tied at $c$.
Return this mass to a state minimizing $d$. The new law attains
the bound. If $c=\ell$, a minimizer can spend less than $r$.
The optimizer need not be unique. Zero masses and tied scores are
allowed.

A is strictly better for every law in the ball exactly when the minimum
is positive. A zero minimum means the ball contains a tie. For a finite
menu, repeat the comparison against each competing policy. Every policy
comparison here uses the same candidate belief. A score that changes
its information-gain term when the belief changes needs an additional
argument. This result alone does not establish robustness of general
expected free energy or of an adaptive policy search.

## A three-state calculation

For $A=(1,1,0)$ and $B=(0,2,3)$ the differences are $(-1,1,3)$.
The horizontal coordinate of the interactive triangle is affine in
the score. Write $h$ for the initial probability of the last state.
Taking each attained score as the cap gives the exact lower envelope
over the feasible beliefs,

$$
\min_{\mathrm{TV}(p,q)\le r} g(q)
= \max\{g(p)-4r,\ g(p)-2h-2r,\ -1\}.
$$

| Starting belief | Gap at start | Least gap at radius 0.20 | First tie | Belief attaining that tie |
| --- | ---: | ---: | ---: | --- |
| (0.20, 0.70, 0.10) | 0.80 | 0.20 | 0.30 | (0.50, 0.50, 0) |
| (0.45, 0.20, 0.35) | 0.80 | 0 | 0.20 | (0.65, 0.20, 0.15) |

For the first row only 0.10 can move from the last state to the first.
The next 0.10 must come from the middle state to maximize the drop.
At radius 0.20 the first row retains a strict winner, even though the
common range bound has reached zero.

## Proof map and replay

This supplemental study imports the existing finite laws, expectation
and total variation definitions. The formal declarations live in
the namespace `PolicyMargins`. They do not change the catalogue roster.

| Declarations | Mathematical content |
| --- | --- |
| `score_bound`, `drop_eq_iff`, `ranking_stable` | Absolute bound, equality in the downward bound and strict comparison. |
| `sharp_transfer`, `worst_gap`, `robust_iff` | Transfer witness and sharp criterion when one extremal donor can supply the radius. |
| `tie_example` | A point mass and the uniform law on two states show why strictness matters. |
| `clipped_bound`, `quantile_minimum` | Lower bound at any cap and attainment at a supplied threshold. |
| `threshold_exists`, `clipped_duality` | Existence of a threshold and the attained optimization identity on the whole radius interval. |

From the repository root, use the pinned Lean environment and Node.

```bash
node --test specs/robust-policy-margins/test.mjs
cd lean
lake --wfail build FepSketches
set -o pipefail
lake env lean -DwarningAsError=true ../specs/robust-policy-margins/PolicyMargins.lean |
  diff -u ../specs/robust-policy-margins/axioms.txt -
```

The [axiom transcript](axioms.txt) covers every public theorem here.
The [numerical check](test.mjs) compares the lab against all 5,151
beliefs on the hundredth grid at each of 101 radii for both starting
laws. It also checks the clipped polygon vertices. This is an independent
check of the illustration. The general result rests on the Lean proof.
