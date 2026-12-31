# When three small model errors reverse a choice

A binary observer guesses the next hidden state. A mistake costs one.
The reference transition predicts state one with probability $0.49$
from either starting state. A hit is equally likely in either state.
After a hit the observer still guesses zero.

Consider three changes. Raise each transition probability of state one
by $0.004$. Change the hit probabilities from $(0.5,0.5)$ to
$(0.496,0.504)$. Finally, charge $0.006$ extra for guessing zero.

| Changes in force | Posterior probability of one | Optimal guess |
| --- | --- | --- |
| No change, or cost alone | $49/100$ | 0 |
| Transition, with or without cost | $247/500$ | 0 |
| Sensor, with or without cost | $1029/2083$ | 0 |
| Transition and sensor | $15561/31247$ | 0 |
| All three | $15561/31247$ | 1 |

Even the last posterior still favors zero. The extra cost lowers the
decision threshold to $0.497$. Using the reference action under all
three changes costs an extra $31241/15623500$.

## One step with two models

[ModelError.lean](ModelError.lean) works on arbitrary finite state,
action and observation sets. Use total variation (TV), half the sum of
absolute mass differences. At a shared action let $r$ bound the incoming
belief distance, $d$ bound the reference transition's TV contraction
factor and $\tau$ bound the TV error of each transition row.
The theorem `prediction` bounds the TV distance between the two
predictions $p,q$ by $\rho=\min(1,dr+\tau)$. Apply the reference transition
to both beliefs first, then average the row errors under the other belief.

Let $f,g$ be the likelihoods of the same observed symbol, bounded by
$M$, with $|f_s-g_s|\le\eta\le M$. Write $Z_p,Z_q$ for their respective
evidences. Given positive evidences, `posterior` proves

$$
\max(Z_p,Z_q)\,\mathrm{TV}(P,Q)
\le M t + \eta(1-t), \qquad t=\mathrm{TV}(p,q).
$$

Here $P,Q$ are the normalized posteriors. Split each state's mass into
the common part $\min(p_s,q_s)$ and the unmatched remainder. Apply that
split to the likelihood and its complement relative to the cap.
The two absolute mass differences together cost at most
$M|p_s-q_s|+2\eta\min(p_s,q_s)$. The complementary terms cover the
evidence mismatch when normalizing.

The coefficient is sharp. Take $p=(t,1-t,0)$, $q=(0,1-t,t)$,
$f=(1,\eta,1)$ and $g=(1,0,1)$ with $0<t,\eta<1$. The posteriors
have disjoint supports and the larger evidence equals $t+\eta(1-t)$.
Charging sensor error only on unmatched mass would also fail at
identical predictions. From a fair bit, the columns $(0.51,0.49)$ and
$(0.49,0.51)$ yield posterior TV $0.02$ despite zero incoming TV.

## Can the other observer see the symbol?

Call a state safe if $f_s>\eta$. The theorem `support_iff` gives an
exact test for **every** prediction within TV distance $\rho$ of $p$
and every allowed perturbation of this one column. Assume the observation
alphabet contains at least two symbols. Positive evidence is guaranteed if
and only if all states are safe or the reference mass of safe states
strictly exceeds $\rho$.

If an unsafe state exists and the budget reaches the safe mass, move all
safe mass to that unsafe state. Redirect every unsafe row to a different
symbol. This gives a normalized model with zero evidence. Extra constraints
on other columns or on which predictions a transition can reach can
rule out that construction. The test remains sufficient in those cases.

## A certificate for the action sequence

Use a positive reference evidence $Z_p$ and the support test to update
the radius from the reference record alone,

$$
r' = \min\left(1,\frac{(M-\eta)\rho+\eta}{Z_p}\right).
$$

For each rival $b$ of the proposed action $a$, bound the reference
cost contrast $c_a-c_b$ between $l$ and $h$. Bound its possible
increase in the other model by $\kappa_{ab}$ state by state. Individual
absolute cost errors add to give such a bound. A common state-dependent
offset cancels exactly. By `regret`, the other observer's excess loss
from using $a$ instead of $b$ is at most

$$
(h-l)r+\kappa_{ab}-\mathbb E_{\text{reference}}(c_b-c_a).
$$

Require this quantity to be strictly negative for every rival before
each update and after the final observation. The theorem `synchronize`
constructs both greedy runs, proves that every action agrees and bounds
their final belief distance. The two runs condition on the same sequence
of observations. They can assign it different probabilities.

## Replay

Run the [exact checks](check_error.py) from the repository root.

```bash
.venv/bin/python -IB specs/filter-actions/check_error.py
```

The checks enumerate quarter-grid binary predictions and likelihood
columns, including 12,544 positive pairs and 3,125 support tests.
They also exercise six sharp examples, all eight subsets of the changes
above and all 32 five-symbol words in an action-dependent model with
transition, emission and cost errors of $1/256$. The
[study replay](README.md) checks the general Lean proofs separately.
