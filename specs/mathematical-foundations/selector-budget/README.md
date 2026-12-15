# The budget at which a common preference change can win

[Interactive comparison](index.html) · [Realizable sensor](sensor.md) · [Compare the selectors](sensor.html) · [Price the initial information](information/README.md)

The selected transition can match the forecast of a fixed mixture of two
actions and still have different expected ambiguity. The two facts play
different roles. Matching the mixture is exactly what makes the best
common margin eventually stop improving. The smallest weighted baseline among
matching mixtures determines whether a strict improvement can ever occur.

## Assumptions and decision rule

Fix three normalized finite outcome laws $p_0,p_1,r$ and two real baseline
margins $b_0,b_1$. In the one-step expected free energy model they are
the two fixed-action costs minus the selected-transition cost. All laws
and expected ambiguities stay fixed. A single change to the shared
preference logits has span at most $L\ge 0$. Other policy or past
inference costs are outside this comparison.

Write $B(t)=t b_0+(1-t)b_1$ and
$V(t)=\mathrm{TV}(r,t p_0+(1-t)p_1)$. Let $T$ contain both endpoints and
each in-range coordinate crossing $(r_j-p_{1j})/(p_{0j}-p_{1j})$ with
nonzero denominator. Coq's totalized division duplicates zero in the
parallel case. The [selector proof](../selector-coq/Selector.v) establishes the exact
optimum and its attainment. The budget curve is the lower envelope

$$
\rho(L)=\min_{t\in T} \{ B(t)+L V(t)\}.
$$

The weight $t$ is a comparison variable. It need not be an action
probability. A strict win means **one** permitted change improves both
comparisons.

The theorem `budget_frontier` exhausts three cases.

1. A candidate with $V=0$ and $B\le 0$ rules out strict success at every budget.
2. If all candidates have $V=0$ and positive $B$, every budget allows success.
3. Otherwise all flat constraints are positive and a rising constraint exists.
   Define $H=\max_{t\in T, V(t)>0} -B(t)/V(t)$. Success is equivalent to $L>H$.

In the third case the sign of $\rho(L)$ is exactly the sign of $L-H$ by
`exact_sign`. At a nonnegative $H$, `critical_tie` gives an attained weak
win with at least one tight comparison via `boundary` in the base proof.
There is no least strictly winning budget when $H\ge 0$. A negative
threshold means zero already works. A zero slope must be checked before
division, and the empty positive-slope set needs no artificial maximum.

## How the value changes between budgets

For $L<M$ take any active weights $t$ at $L$ and $u$ at $M$.
The theorem `sensitivity` gives

$$
V(u)(M-L)\le \rho(M)-\rho(L)\le V(t)(M-L).
$$

Thus even at ties the later active slope cannot exceed the earlier one.
With normalized laws the curve is nondecreasing and 1-Lipschitz.
The theorem `concavity` proves concavity, and `common_line` proves exact
affinity between budgets sharing an active weight.

Choose $t_*$ to minimize $V$ on $T$, breaking ties by the smallest
intercept $B$. The final line is active exactly from

$$
K=\max\left(\{0\}\cup
  \left\{\frac{B(t_*)-B(u)}{V(u)-V(t_*)}:u\in T,\ V(u)>V(t_*)\right\}\right).
$$

The Coq lemmas `cutoff` and `eventual_ray` construct the cutoff and prove
the equivalence for every nonnegative budget. The final slope is the least
TV distance to the entire forecast segment by `closest_weight`.

- `plateau_iff` proves eventual constancy exactly when some mixture gives $r$.
- `obstruction_iff` proves permanent failure exactly when some such mixture
  also has nonpositive weighted baseline.

For the three-outcome example, `sensor_threshold` proves that the strict
boundary is $\log(27/4)$. For the midpoint forecast with disjoint fixed
actions and margins 0 and 2, `midpoint_plateau` gives $\min(L/2,1)$.
Changing those margins to −2 and 2 gives `permanent_tie`, which rules out
every strict win. The additional examples use algebraic offsets and do
not assert a particular sensor realizing them.

## Algebra and sensor realizability

The [binary sensor](sensor.md) realizes two different plateaus with the
same selected forecast. Its clear rule ties at $3\ln(4/3)$ and wins strictly
above it. Its noisy rule cannot win even weakly. In both cases, the final
slope is zero. This illustrates why a distance to the forecast segment
alone cannot decide strict success. Changing a logit does not change
a forecast, an ambiguity or the information available to the selector.

## Comparing the two foundations

[Lean](../Frontier.lean) uses three normalized finite probability laws.
[Coq](../selector-coq/Frontier.v) uses rows in selected, action-zero,
action-one order. For each outcome, put the three probabilities and
the logit increment in the same order in both encodings. Then equal total
mass makes an additive shift of the increments invisible. The pairwise
span condition is equivalent to lying in some interval of length $L$.
Normalization supplies the unit upper bound on the slopes.

The [Lean checker](verify_lean.py) prints the 17 matched statements from
[the Lean types](lean-types.txt) alongside the [Coq type index](../selector-coq/Frontier.json).
The [Coq checker](../selector-coq/replay.py) independently requires those
types to match fresh kernel output. The correspondence is mathematical
review of the following hypotheses and witnesses.

| Claim | How to compare the conclusions |
|---|---|
| Attainment and strict success | Lean constructs the optimum. For Coq the original theorem `tv_minimax` supplies `optimum`, and `translate_span` connects a general span to a box. |
| Strict cutoff | Lean's `critical_tie` exhibits the weak witness. In Coq also apply `boundary` to obtain a tight comparison at contact. |
| Sensitivity | Both bounds hold for every choice of active weights at strictly ordered budgets. Different active slopes may coexist at the same budget. |
| Final affine line | Lean names its onset for any final weight. In Coq use `cutoff` for the chosen weight and `eventual_ray` for existence. Equal slopes add only a redundant zero to Coq's maximum. |
| Plateau | The final slope vanishes exactly on the forecast segment. Lean's `plateau_level` additionally identifies the smallest weighted baseline over matching mixtures. |

The exact cutoff is an infimum when it is nonnegative and the rising
set is nonempty. In this case an increment that ties at the cutoff still
ties if reused unchanged at a larger budget. A different feasible
increment is needed for a strict improvement.

## Reproduce the proof and arithmetic checks

Use the repository's [pinned Lean workspace](../../../lean/README.md)
and the [jsCoq environment](../selector-coq/README.md). From the repository
root, run these commands with Python 3.11 or newer.

```sh
cd specs/mathematical-foundations
python3 -B selector-budget/verify_lean.py
python3 -B selector-coq/replay.py --extension Frontier --negative
python3 -B selector-coq/replay.py --extension Sensor --negative
python3 -B selector-budget/grid.py
python3 -B selector-budget/sensor.py
```

The Lean run rebuilds the finite probability and information imports
and every local supplement in temporary storage, checking the compiler,
source hashes, package revisions, printed types and axiom inventory.
Compiled third-party Mathlib objects are trusted inputs. Coq loads the
same basis for each extension in a fresh process. Add `--separate` to
inspect each proof's assumptions individually. jsCoq may evaluate by
call-by-value when virtual machine reduction is unavailable. The checks
do not establish a machine-verified translation or change the catalogue.

The [rational check](grid.py) intersects the equal-margin plane with
edges of the primal box and tests its corners. It compares this
independent optimum with the dual envelope across 1,944 ordered profiles
and 13,896 budgets. The grid includes 444 blocked profiles, six all-flat
positive profiles and 1,494 finite cutoffs. Of these cutoffs, 210 are
negative, 504 are zero and 780 are positive. The counts describe a
finite grid with freely chosen offsets. They do not estimate frequencies
in physical models.

For the optional browser checks, install Playwright and Chromium in a
separate environment and run [check_budget_page.py](check_budget_page.py)
and [check_sensor_page.py](check_sensor_page.py) with that interpreter.
Both pages run offline. The tests include exact buttons, numeric values
on both sides of the boundaries and narrow screens.
