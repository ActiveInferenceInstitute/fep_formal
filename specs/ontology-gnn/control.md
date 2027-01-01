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
```

The second command checks the source trace and the downstream control
results. The library declaration audit and these downstream checks have
different inventories.
