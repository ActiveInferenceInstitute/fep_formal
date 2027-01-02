# When a grouped forecast is enough for average-cost control

Suppose a controller prices several actions using a latent-state model.
Scoring the full state space is expensive. It groups states into cells
and may choose a different grouping for each action. How much can that
decision cost over time?

[ResolutionControl.lean](ResolutionControl.lean) connects the
[finite state resolution bound](../../src/fep_formal/formal/state_resolution.lean)
to the [average-cost recursion](../../src/fep_formal/formal/compositions/average_control.lean).
It imports these two modules directly. The belief and control types can
be infinite. The experiment, report and grouping alphabets are finite.

## Read the assumptions first

- An action at a belief selects a finite experiment, a policy in that
  experiment, a stochastic grouping and fallback laws for empty cells.
  Every outcome with positive predicted probability needs positive preference.
- The exact stage cost is expected free energy plus a fee. The fee can
  depend on belief and action. Both scores use the same fee, next-belief
  dynamics, report distribution and supplied bias. Only the forecast
  used to score expected free energy is grouped.

## Certify control without solving the Bellman equation

A trial function can come from an approximate solver. Choose any
$v:B\to\mathbb R$ with $L\le v(b)\le R$. Write $Q_v$ for the fine stage cost
plus expected trial value, and $S_v$ for the grouped score. The uncertainty
$H$ is predicted state entropy minus the mutual information of state
and cell. By `score_interval`, $S_v-H\le Q_v\le S_v$. Only $S_v$ and $H$
are needed to check the bounds. The `Band` structure records two tests for a policy $\pi$.

$$
\begin{aligned}
\ell+v(b)&\le S_v(b,a)-H(b,a) &&\text{for every belief and action},\\
S_v(b,\pi(h,b))&\le u+v(b) &&\text{for every history and belief}.
\end{aligned}
$$

The lower test protects against actions the controller never takes.
For example, pooling a uniform binary state into one cell can change a
revealing experiment's score from zero to $\log 2$. Another action that
keeps both cells and charges $(\log 2)/2$ then looks preferable. Omitting
$H$ from the lower test would incorrectly certify zero regret.

Write $J_n$ for expected total cost from the same initial belief. For
any history-dependent rival $\sigma$, `band_totals` proves

$$
n\ell+v(b)-R\le J_n^\sigma(b),\qquad
J_n^\pi(b)\le nu+v(b)-L.
$$

Thus `band_regret` charges the span **once**. Subtract the two inequalities
and the common initial value cancels.

$$
J_n^\pi(b)-J_n^\sigma(b)\le n(u-\ell)+(R-L).
$$

A two-belief example attains equality for every $n\ge1$. Assign trial
values $0$ and $s\ge0$. One action resets the belief to the first state
and charges $v(b)+w$ with $w\ge0$. The other resets it to the second
and charges $v(b)-s$. Both have a singleton experiment, so the grouping
error is zero. Repeating the first action instead of the second costs
exactly $nw+s$ extra. Shifting both trial values by a constant leaves the
bound unchanged.

Strict separation of the action intervals (`strict_step`) proves only
a one-step ranking. With zero trial value, staying at a belief for a
cost of one beats paying two to enter an absorbing belief
where staying is free. After three steps their totals are three and two.
The [exact tests](test_residual_control.py) replay all three examples.

### From local bounds to a common long-run cost

Assume there is at least one initial belief. The trial functions and
policies may vary from one band to the next. `bands_overlap` compares
the lower test of any band against the upper policy of any other band.
It follows that the supremum $g$ of the certified lower endpoints lies
in every band (`gain_bracket`). No convergence of the proposed endpoints
has to be assumed.

For each $\varepsilon>0$ suppose there is a band of width less than
$\varepsilon$. Each trial is bounded. No common span bound is required.
First choose one band, then take the horizon large enough to absorb its
span. The threshold may depend on the band.

| Lean result | What follows |
| --- | --- |
| `eventual_band` and `band_accuracy` | A single threshold works for every starting belief and every competing policy. |
| `uniform_value` | The infimum over policies of expected cost divided by horizon converges to $g$ uniformly in the initial belief. The policy may change with the horizon. |
| `gain_isGLB` | $g$ is the greatest lower bound of the targets that one policy can eventually beat from every starting belief. The witness policy may depend on the target. |
| `policy_gain` | If the **same policy** witnesses arbitrarily narrow bands, its own expected average converges to $g$. |

These are expected-cost statements for finite report alphabets. They
do not imply sample-path convergence or certify a controller that only
tests a finite sample of beliefs.

### An unattained minimum on a continuous action space

The example `cashModel` has one belief, one report and all positive real
payments $a>0$ as actions. The fee offsets the fixed experiment so the
true stage cost is $a$. There is no discount in the average-cost recursion.

- `cashBand` gives the constant payer a band $[0,a]$ with zero trial.
  Taking $a=\varepsilon/2$ proves `cash_narrow` and `cash_gain` identifies
  the certified gain as zero.
- `cash_value` and `cash_unattained` prove that zero is the infimum of
  expected average costs and that no policy attains it at any positive
  finite horizon.
- `cash_stationary` proves that the average under any stationary feedback
  is its constant positive action at every positive horizon.
  `cash_no_solution` rules out a solution
  of the optimality equation **with an attaining feedback selector**.
  Halving any payment always improves it. The equation using an infimum
  alone still holds at gain zero with constant bias.
- The single history policy `halving` pays $2^{-(t+1)}$ at time $t$.
  `halving_bill` bounds its remaining total by $2^{-t}$. Its expected
  average converges to zero by `halving_optimal`.

Why prove the geometric bound separately? Any trial is constant on
the single belief, so it cancels out of both tests. The first payment
forces $u\ge 1/2$ and the lower test forces $\ell\le0$. The halving policy
cannot itself satisfy the sufficient hypothesis of `policy_gain`.

This separates three questions. A finite-horizon minimum may fail to
exist. A stationary optimizer may fail to exist. A history-dependent
strategy can still attain the optimal long-run cost.

## When a fine optimality solution is available

- A solution of the fine average-cost optimality equation supplies gain
  $g$, bounded bias $v$ and optimal action $f(b)$. The proof does not
  assume a contraction or construct that solution.
- A deterministic policy may depend on its entire report and action
  history. Its grouped score must be within $\varepsilon(b)$ of the
  grouped score of $f(b)$ at each history. Approximate minimization over
  all actions is one way to meet this condition.

## Follow the bounds

Let $H(b,a)$ be predicted state entropy minus the mutual information of
state and cell. This is the residual state uncertainty for the grouping
chosen at $(b,a)$. Write $Q_v$ for the fine stage cost plus expected bias
and $\widehat Q_v$ for its grouped counterpart.

| Lean theorem | Consequence |
| --- | --- |
| `score_interval` | $Q_v \leq \widehat Q_v \leq Q_v + H$. |
| `adaptive_gap` | The decision's Bellman gap lies between zero and $H(b,f(b))+\varepsilon(b)$. Only the benchmark's uncertainty enters. |
| `strict_choice` | If every other fine action has a strictly larger gap than this allowance, the controller must select $f(b)$. A tie is insufficient. |
| `finite_regret` | Against any adaptive rival, excess expected cost through step $n$ is at most the expected sum of the allowances along the controller's trajectory plus $2C$, where $C$ bounds absolute bias. |
| `sublinear_budget` | If the expected sum divided by $n$ tends to zero, the controller's expected average cost converges to $g$. |

For example, suppose the benchmark's uncertainty plus solver error is
at most $0.02$ per step and $C=3$. At 500 decisions the excess expected
cost bound is $500\cdot0.02+6=16$. A fixed positive allowance does not
by itself establish the zero-budget limit. The final theorem applies
when the expected cumulative allowance grows sublinearly.

These conclusions compare expected costs. They do not establish
sample-path convergence or allow a lossy change in the actual belief
update. For the crosswalk and its interpretation see the
[joined review](README.md#join-the-two-reviews).

## Check the proofs

After [building the library](../../CONTRIBUTING.md#check-tiers), run
from the FEP_Formal project root.

```bash
(cd lean && lake env lean -DwarningAsError=true \
  -R ../specs/ontology-gnn ../specs/ontology-gnn/ResolutionControl.lean)
uv run python -B specs/ontology-gnn/verify_trace.py
uv run python -m pytest -q --no-cov specs/ontology-gnn/test_residual_control.py
```

The second command checks the source trace and the downstream control
results. The third replays the examples with rational arithmetic.
The library declaration audit and these downstream checks have
different inventories.
