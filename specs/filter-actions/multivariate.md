# Two uninformative sensors can settle a decision

A hidden bit starts at one with probability $1/4$. It flips with
probability $1/4$, so the predicted probability of one is $3/8$.
Two binary sensors report together after this transition.

| New hidden bit | 00 | 01 | 10 | 11 |
| --- | --- | --- | --- | --- |
| 0 | 1/2 | 0 | 0 | 1/2 |
| 1 | 1/8 | 3/8 | 3/8 | 1/8 |

Either sensor alone gives a fair bit in either state. But **a disagreement
rules out state zero**. Report 10 has probability $9/64$ and puts all
posterior mass on one. Replacing the joint row by the product of its
marginals assigns probability $1/4$ to 10 in both states. This leaves the
posterior at $3/8$. Under unit mismatch loss the two models guess opposite
bits. The joint model makes no error given this reading.

[The multivariate filter](../../src/fep_formal/formal/compositions/multivariate_filter.lean)
proves the example in `fair_coordinates`, `same_marginals` and
`disagreement`. It uses the same normalized laws as the
[temporal inference kernel](../../src/fep_formal/formal/temporal_inference.lean).

## One clock tick for a joint reading

For a hidden state $s$ and two finite coordinate blocks $X,Y$, write
$K_s(x,y)$ for the joint sensor row. First use
$F_s(x)=\sum_y K_s(x,y)$. Then use $K_s(x,y)/F_s(x)$ if the denominator
is positive. On a zero row, any normalized fallback for the second block
works because the first update already gave that state zero mass.

The theorem `split_evidence` factors the observation probability into the
first probability and the second conditional probability. At positive
joint evidence, `split_filter` proves equality of the two posterior laws.
Apply the transition only once. For example, after reading the first bit
of 10 above the belief is still $3/8$. The conditional probability of
the second bit being zero is zero in state zero and $3/4$ in state one.

The theorem `split_record` repeats this equivalence over any finite
sequence of paired readings with time-varying transitions and sensors.
It preserves raw terminal weights even on impossible records.
`same_record` transfers this to evidence and, where defined, normalized
beliefs. `relabel_record` allows a bijective recoding at any one time,
including coordinate swaps. Observation times stay in chronological order.

## Smoothing and a missing reading

Each `Frame` keeps a transition and the observed likelihood column.
Different times can use different finite sensor alphabets. With starting
mass $w_0=p$, the forward pass computes

$$
w_t(j)=\ell_t(j)\sum_i w_{t-1}(i)T_t(i,j).
$$

The sum of the weights is the prefix evidence. The theorems
`chronological_step` and `chronological_filter` connect the pass to the
ordinary normalized filter. `duality` moves any terminal readout backward
through the same record. With final readout one, let $b_t(j)$ be the
likelihood of the remaining observations given state $j$ at time $t$.
At every cut, `cut_smoothing` proves that $w_t(j)b_t(j)$ divided by the
whole record's evidence is the normalized smoothing marginal.

Suppose the first coordinate is visible at time $t$ and the second
is missing. Use the first marginal at that time. Let $Z_y$ be the
evidence of the entire record completed with second coordinate $y$,
and let $Z$ be the evidence of the visible record. Then
`missing_evidence` and `missing_filter` give

$$
Z=\sum_y Z_y,\qquad
p_{\mathrm{visible}}=\sum_y (Z_y/Z) p_y \quad (Z>0).
$$

Here $p_y$ is the final belief under completion $y$. Null completions have
zero weight. The completion probabilities incorporate observations made
after the missing coordinate. This calculation sums over a hidden value.
It assumes no additional state information from the fact of missingness.

## Is the old reading worth recovering?

For any finite nonempty action menu with real terminal losses, compare
the best action given the visible record with optimizing separately
for each recovered value. `recovery_nonneg` proves that the expected
saving is nonnegative. `recovery_zero_iff` says it vanishes exactly
when one action is optimal for every positive completion. Ties count.
The comparison holds the recorded dynamics and later readings fixed.

In the [three-step example](check_multivariate.py), observe
**10, 0?, 01**. The terminal probability of state one is $67/136$,
just below the threshold for guessing one.

| Middle reading | Probability given all visible data | Final probability of one | Best guess |
| --- | --- | --- | --- |
| 00 | 12/17 | 1/3 | 0 |
| 01 | 5/17 | 7/8 | 1 |

The expected saving from recovering the bit is $15/68$. This is also
the break-even price under the stated loss.

Run `.venv/bin/python -IB specs/filter-actions/check_multivariate.py`
from the checkout root. The exact rational checks enumerate all 16
hidden paths per record, 64 complete records and 96 records missing
one second coordinate. They compare the normalized scan with raw
weights, test both coordinate orders and both point-mass fallbacks,
and check all 640 smoothing cuts against direct path sums. Of the
80 possible masked records, 16 benefit from recovery, including 12
where the missing reading precedes the last step.
