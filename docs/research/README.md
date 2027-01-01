# Research and formal methods

Mathematical context, Lean formalization, and the evidence that supports current claims.

## Start with a question

- **When does an initial trade repay its fee?** [Follow two positions](portfolio-control.md), [try a cross-asset order](../../specs/filter-actions/portfolio.html) and [check a held-out forecast](portfolio-control.md#test-a-lagged-forecast-on-historical-data).
- **Can a fee change how an agent senses?** [Follow a round trip](market-control.md), [explore the policy boundary](../../specs/filter-actions/market.html) and [replay signed reports](market-control.md#replay-two-decisions).
- **Can a forecast change the best actuator?** [Control a continuous belief](belief-control.md) and [try a nonlinear sensor](../../specs/filter-actions/belief.html). Compare total and average costs.
- **Can long-run cost be optimal without a minimizing action?** [Compare constant and shrinking payments](belief-control.md#what-if-there-is-no-minimizing-action).
- **Can a longer horizon reverse a decision?** [Follow a multivariate observation into a continuous controller](active-series.md) and [compare policies offline](../../specs/filter-actions/discounted.html).
- **What can a sensor tell me?** [Compare two sensors on the same four states](../reference/python/methods.md#compare-two-equally-informative-sensors). Switch the loss and check both directions of simulation with exact fractions.
- **Which distribution should change?** [Reconstruct a two-step bridge](support-aware-variational-methods.md#reconstruct-a-bridge-by-hand). Compare conditioning, control with a fixed initial law, and matching both endpoint marginals.
- **Which proof supports this calculation?** [Find a mathematical result](mathematical-methods.md#find-a-mathematical-result) gives the qualified Lean names, assumptions and independent finite-decision checks.
- **How fine must an observation be?** [Try a policy reversal](../../specs/mathematical-foundations/workbench/README.md), [choose a grid for a discounted loss target](../../specs/mathematical-foundations/resolution-to-return.md) and [replay the Lean proof](../../specs/mathematical-foundations/replay/README.md).
- **Is an extra test worth its cost?** [Inspect the optimal margin at every budget](../../specs/mathematical-foundations/decision-design/README.md) and see [what changes as one posterior moves](../../specs/mathematical-foundations/decision-design/perturbed-line.md).
- **How should reports be chosen under a cap or uncertain conditions?** Follow the [finite report and decision program](finite-report-program.md), from [hard capacity](../../specs/mathematical-foundations/capacity-report.md) and [minimax lotteries](../../specs/mathematical-foundations/mixture-report.md) to [contamination](../../specs/mathematical-foundations/drift-report.md), [fixed-report-marginal contamination](../../specs/mathematical-foundations/safe-marginal-report.md), [asymmetric mismatch costs](../../specs/mathematical-foundations/safe-asymmetric-report.md), [their combined extension](../../specs/mathematical-foundations/safe-asymmetric-marginal-report.md), [source error](../../specs/mathematical-foundations/radius-report.md), and [observation loss](../../specs/mathematical-foundations/observation-loss.md), and try the [finite report lab](../../specs/mathematical-foundations/report-lab.html).
- **Can I vary the example?** Use the [mathematical foundations lab](../../specs/mathematical-foundations/README.md), then [check its five examples by hand](formal-kernel-methods.md#reproduce-a-result).

## Reading guide

| Document | Use |
| --- | --- |
| [FEP background and formalization boundary](fep-background.md) | Conceptual orientation to FEP with explicit formalization boundaries. |
| [Mathematical methods and the OpenAI mathematics context](mathematical-methods.md) | Portable contracts, topic assumptions, and mathematical transfer. |
| [Support-aware Gibbs laws and finite Markov paths](support-aware-variational-methods.md) | Sparse Gibbs optimization, finite-path marginals, and reversible KL drop. |
| [Finite decisions with partial information](../../specs/finite-map-information/README.md) | Compute Bayes risk from counts, choose whether to pay for another reading, or certify how closely one sensor can simulate another. |
| [Finite report and decision program](finite-report-program.md) | Unified map of hard capacity, minimax lotteries, shared uncertainty, switching, contamination, safe overrides, source-error radius, observation loss, and finite recovery links. |
| [Formal-kernel methods and validation](formal-kernel-methods.md) | Shared carriers, theorem scope, and numerical witness contracts. |
| [Lean 4 workspace](lean4.md) | Pinned Lean and Mathlib workflow, domain imports, and theorem development. |

## Related

- [Mathematical positioning explorer](../mathematical-positioning/README.md)
- [Formalism coverage report](../formalism-coverage.md)
- [Interactive formalism atlas](../formalism-atlas.html)
- [Theorem maturity audit](../theorem-maturity-audit.md)
- [Lean module landscape](../lean-landscape.md)
- [Numerical witness dashboard](../formal-kernel-dashboard.html)
- [Research horizons and prospective designs](../design/README.md)

[Documentation map](../README.md)
