# One perturbation for two expected free energy comparisons

[Coq source](Selector.v) · [Replay](replay.py) · [Checked types](signatures.json)

A selected transition succeeds when its one-step expected free energy (EFE)
is below that of each fixed intervention **at the same preference vector**.
The selected law may come from a state-dependent rule. First integrate over
the rule, then score the result. The three fixed expected ambiguities may
differ even for identical predictive laws.

## What the proofs establish

Each row of the list stores one outcome's three masses in the order selected,
action 0, action 1. Every perturbation must cover the complete list.
The budget is nonnegative. The coordinate box includes both endpoints.

| Declaration | Scope |
| --- | --- |
| `finite_minimax` | Arbitrary scalar baselines and finite real coefficients. The best joint margin equals the least weighted support. Both are attained. |
| `grid_attainment` | Every minimizer on the finite grid of endpoints and in-range crossings yields a common witness. |
| `support_tv`, `tv_minimax` | Equal total mass converts support to the weighted baseline plus budget times half the sum of absolute differences. |
| `possible`, `boundary` | Positive optimum iff a strict joint win exists. At zero a weak win exists and every weak win ties at least one comparator. |
| `uniform` | A strict win throughout the box is equivalent to positivity of the smaller of the two worst margins. |
| `box_span`, `translate_span` | A common translation maps a span-bounded change into the box and preserves both margins for equal masses. |
| `cost_difference`, `selector_efe` | The shared normalizer cancels in each cost difference. The same optimum is attained over all span-bounded logit changes for normalized laws. |
| `hidden_window` | When the selected law **and** ambiguity mix with the same interior weight, the strict interval uses the weighted entropy gap. |
| `example_bound`, `example_joint`, `separate_failure` | The three-outcome example has exact joint optimum $b+L/6$. For $-1/3 < b < -1/6$ both separate tests pass at unit budget, every joint choice loses and budget two permits a strict joint win. |

For `selector_efe`, choose the shared function $Z(d)$ as the log-sum-exp of
the finite baseline logits plus increments. The comparison works for any
common normalizer. The score includes negative predictive entropy, the
negative expected logit, the shared normalizer and fixed expected ambiguity.
Zero mass nulls its own log term. Supply the laws and ambiguities computed
from the same observation kernel. The theorem takes these as inputs.
It makes no identification of conditioning on an action with intervention.
The bound on the physical example's logarithms is a separate computation.

## Why a finite search works

At two neighboring grid weights, no coordinate coefficient can change strict
sign. Hence a single box corner maximizes both weighted margins. At a grid
minimum the corner from the left has nonpositive margin difference. The
corner from the right has nonnegative difference. Interpolation on the
maximizing face yields a tie and attains the dual bound. At an endpoint
the one available sign already suffices. Weak duality proves optimality
over the entire interval. Repeated crossings, zero masses, coincident
laws, flat faces and zero budget require no generic-position assumption.
Division by zero in Coq's real field yields zero, duplicating the left
endpoint when the two action masses coincide. The optimizing weight has
no prescribed relationship to action frequency.

## Reproduce the independent proof

With Python 3.11 or later and jsCoq 0.17.1 on the executable path, run
the following from this directory. The script checks the digest of the
bundled real library and uses a temporary directory.

```sh
python3 -IB replay.py --negative
```

Each theorem is closed with `Qed`. The replay checks the public signatures,
audits the union of dependencies across all proofs and reports the engine's
warnings. Use `--separate` for slower per-proof dependency queries.
The allowed principles are classical logic, dependent functional
extensionality and two classical Dedekind-real decisions. The engine can
report a fallback from virtual-machine reduction to call-by-value.
The negative controls change the cost orientation, remove interior crossings
and drop the second action's shared increment. They must fail during proof
checking.

The finite real-list derivation and the Lean development have separate
kernels. This replay checks no translation between their representations.
