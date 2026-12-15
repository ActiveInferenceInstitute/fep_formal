# When does a hidden transition beat both fixed actions?

[Lean declarations](HiddenTransition.lean) · [Audited replay](verify_hidden_transition.py) · [Attainable preference gaps](continuity.md) · [Controlled meter example](https://github.com/ActiveInferenceInstitute/gnn-models/pull/22)

## Which experiment is being scored?

A state-independent coin selects the first transition with probability
$0<w<1$. Let $x,z$ be the two predicted state laws, $A$ the shared
observation kernel, $p=xA$, $q=zA$ and $m=wp+(1-w)q$. Score the
mixed state **before** learning the coin. The one-step expected free
energy is minimized. In nats, up to the common log partition, it is

$$
C(x,d)=\sum_i p_i\log p_i
+ \sum_s x_s H(A_s)-\sum_i d_i p_i.
$$

Here $d$ gives finite preference logits. The past variational term and
policy-prior penalty are outside the score. Revealing the coin before
scoring would average the two branch costs. State-dependent selection
would require recomputing the laws conditional on selection.

## Why can the mixture win?

Write $C_0,C_1,C_m$ for the three costs. Prediction is linear in the
state law. The expected ambiguity and preference terms therefore cancel
from the difference between revealed and hidden scores. The remaining
entropy difference satisfies

$$
wC_0+(1-w)C_1-C_m
= w D_{\rm KL}(p\Vert m)+(1-w)D_{\rm KL}(q\Vert m)=J.
$$

In Lean, `support` proves that a zero of $m$ is a common zero.
`supportedKL` expands the logarithmic score only at positive reference
atoms. `jensen`, `predictive` and `balance` then establish the identity.
`nonnegative` and `zero` give $J\ge0$, with equality exactly when $p=q$.
No lower bound on individual atom probabilities is required.

For $\Delta=C_0-C_1$ the strict comparison is

$$
C_m<\min(C_0,C_1)
\iff \ell<\Delta<u,\qquad
\ell=-J/(1-w),\quad u=J/w.
$$

The weak comparison includes both endpoints. Contact at $\ell$ ties
the first branch and contact at $u$ ties the second. A three-way tie
requires both $J=0$ and $\Delta=0$. With $w=1/3$ and $J>0$, the tie
locations in units of $J$ are $-3/2$ and $3$. Interchanging the two
denominators would place both ties incorrectly.

## How does one common preference change affect both tests?

Take baseline gap $g$ and allow a common logit increment with range at
most $L\ge0$. Subtracting a constant leaves all comparisons unchanged,
so each increment may be taken in $[0,L]$. With
$D=\tfrac12\sum_i |p_i-q_i|$, `attainable` applies
`Robustness.costRange` to give every gap in $[a,b]=[g-LD,g+LD]$.

- `possible` proves that **some** increment gives a strict win exactly
  when $\ell<u$, $\ell<b$ and $a<u$.
- `uniform` proves that **every** increment gives a strict win exactly
  when $\ell<a$ and $b<u$.

Both tests use a single gap. There is no division by $D$. When $L=0$
or $D=0$, the attainable set is a singleton. When $J=0$, the strict
window is empty even if both weak comparisons hold.

## When do equal forecasts hide unequal ambiguity?

Consider three states with observation rows $(1,0,0)$, $(0,1,0)$ and
$(1/2,1/2,0)$. Comparing the first two point states at equal coin
weights gives disjoint support and $J=\log 2$. Now compare an equal
mixture of those states with the third state alone. Both predict
$(1/2,1/2,0)$, yet the first conditional entropy is zero and the
second is $\log 2$. Their gap is $-\log 2$ for every shared preference.
The controlled binary meter at prior $1/15$ instead has equal predicted
state laws, so its ambiguities agree as well.

## Replay the finite theorem

From the repository root with the pinned Lean and Mathlib checkout, run

```sh
(cd lean && lake --wfail build FepSketches.finite_information)
python3 -I specs/mathematical-foundations/verify_hidden_transition.py
```

The checker compiles the range and mixture sources with warnings as
errors, audits all 17 new theorems, and runs exact small controls.
This is a research supplement outside the topic catalogue. Independent
formal certification and native execution of a specific model remain
separate checks.
