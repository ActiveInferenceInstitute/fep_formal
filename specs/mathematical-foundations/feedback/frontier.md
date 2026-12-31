# Which records preserve every decision?

A recorder optimized for one false-positive budget can hide evidence
needed at another. Consider the four reports in the [retry model](README.md).
The first is fresh and three independent fair coins then choose between
a fresh report and a copy. A fresh blank, zero or one has probabilities
(30, 8, 2)/40 under the candidate and (30, 5, 5)/40 under the comparator.
The observer sees the word and knows the recorder's rule.

## One budget

At size 1/10, the full-record power is 482359/2560000. The least number
of visible words that need any extra message is five. One bit per selected
word suffices. The lower bound allows any randomized decision on each marked
history of each selected word, including different decisions for histories
with identical weights.

[Counts](../Counts.lean) constructs the integer table. Probability masses
have denominator 8 × 40⁴. Every allowed copy has weight 40. Likelihood
ratios are multiplied by 625, so the cutoff 8/5 becomes 1000.
[Sharp](../Sharp.lean) retains the position of every entry to keep distinct
coin histories separate. It measures real-valued acceptance in units of
1/20160. Divide each total by 20160 × 8 × 40⁴ to recover probabilities.
The comparator budget is 41287680000 and the best candidate total is
77794859520.

The proof first establishes a pointwise inequality using five times
candidate mass minus eight times comparator mass. Equality forces each
strict decision. Four words therefore require a message because they mix
both signs. Even allowing every flag on those four words forces more
comparator mass than the budget permits. The fifth word releases tie mass.
`FEP.FourReports.best` proves optimality and `five_is_minimum` proves the
least cardinality. This communication cost counts words requiring a
message. Other coding objectives can give different optima.

## Every budget

Let p and q be two finite laws. By [Curve](../Curve.lean),
`FEP.Curve.frontier` says a deterministic public code preserves the whole
binary testing frontier exactly when each pair of histories x and y with
the same code satisfies

$$p(x)q(y)=p(y)q(x).$$

Within a class, sample a history with weights proportional to p + q.
The same randomized decoder restores either input law under this
condition. A class impossible under both laws may use any fallback.
`finite_choices` extends this to each action probability of a finite
randomized decision. It matches the action distribution under either law.
Matching the original action's correlation with the actual hidden history
is a different requirement.

If the left product is larger, choose the cutoff
(p(x) + p(y))/(q(x) + q(y)). At the size of the strict test, the
difference of the products divided by q(x) + q(y) lower-bounds lost
power. This result permits zero probabilities.

For a whole-episode mixture r = (1−a)q + ap the obstruction scales by a.
At a = 0 every record suffices. For any positive a up to one, the exact
sufficiency criterion stays unchanged. See `authority`, `blend_optimal`
and `scaled_loss`. A controller that resamples at each time step need
not generate this mixture.

## Check the experiment

Run `python specs/mathematical-foundations/feedback/curve.py` at the
repository root with Python 3.11 or newer. The program enumerates
visible words first. It checks each history mass against the independent
[schedule-first calculation](recorder.py). It interpolates randomized
tests at exact rational breakpoints and computes the largest loss on
the union of the curves' vertices.

| Number of ratios in a word | Words | Extra bits with fixed width per word |
| --- | ---: | ---: |
| 1 | 41 | 0 |
| 2 | 28 | 1 |
| 3 | 8 | 2 |
| 4 | 4 | 2 |

Thus 40 words require a distinction to preserve every budget. These
are exactly the words with adjacent zeros or adjacent ones. Keeping
the word visible uses 137 combined labels. If it can be discarded,
15 likelihood ratios suffice. The kernel checks the counts in `census`.
The separate Python calculation finds the five-word design loses up to
12977/1080000 of detection probability at size 889/32768. For the word
`0000` with flags `100` and `000`, the conflicting pair alone guarantees
at least 1/600 loss there. All numbers refer to the stated synthetic laws.

With the package built, run the independent compiler and axiom checks
using `uv run pytest tests/test_agency_lean.py -m serial_lean -n 1 --no-cov`.
These files consume the package from the mathematical workbench. They
are outside the package's declaration and topic totals.
