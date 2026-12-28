# Finite stochastic report-channel composition, data processing, and stability

[StochasticComposition.lean](StochasticComposition.lean) extends
[finite stochastic report sufficiency](stochastic-report-sufficiency.md) by
composing two finite integer-scaled report channels with aligned middle
carriers. It proves exact compositional sufficiency, the finite tower property,
a deterministic post-processing no-rescue theorem, and an additive discrepancy
bound, all in exact natural-number arithmetic.

## Composition model

A `FiniteChannel Y X` supplies duplicate-free finite outcome and report lists,
nonnegative integer row weights, a positive common denominator `scale`, and row
sums equal to `scale`. For

```text
r : FiniteChannel Y X          -- upstream channel, outcomes Y, reports X
g : FiniteChannel X Z          -- downstream channel, outcomes X, reports Z
hmid : r.reports = g.outcomes  -- aligned middle carrier
```

the composite `compose r g hmid : FiniteChannel Y Z` has

```text
outcomes = r.outcomes
reports  = g.reports
channel y z = sum_{x in g.outcomes} r.channel y x * g.channel x z
scale = r.scale * g.scale.
```

`conditionalScore_compose` proves the finite conditional-expectation identity

```text
conditionalScore (compose r g hmid) u y
  = sum_{x in g.outcomes} r.channel y x * conditionalScore g u x.
```

Composing channels therefore composes their conditional-expectation operators.
Taking `scale = 1` with 0/1 rows recovers deterministic report functions;
integer-scaled rows represent rational stochastic channels.

## Exact sufficiency composes

`compose_preserves_score` proves that if

```text
∀ y ∈ r.outcomes, conditionalScore r v y = r.scale * s y
∀ x ∈ g.outcomes, conditionalScore g u x = g.scale * v x
```

then for every policy weight `w`,

```text
reportedScore (compose r g hmid) w u
  = originalScore (compose r g hmid) w s.
```

The theorem is stated at the score level with composite scale
`r.scale * g.scale`; it is not a real-valued probability-measure or continuous
kernel result.

## Finite tower property and deterministic no-rescue

When the downstream channel satisfies
`conditionalScore g u x = g.scale * v x` for every `x` in its outcomes,
`compose_sufficiency_iff` gives

```text
(∀ y ∈ r.outcomes,
  conditionalScore (compose r g hmid) u y = (r.scale * g.scale) * s y)
↔
(∀ y ∈ r.outcomes, conditionalScore r v y = r.scale * s y).
```

The forward direction is `compose_sufficiency_left_of_right`: cancellation by
the positive denominator `g.scale` recovers upstream sufficiency. This finite
tower property says sufficient stochastic post-processing cannot create
sufficiency upstream; it can only preserve an already sufficient upstream
preference when the intermediate preference is itself preserved downstream.

The identity channel `identityChannel` on a duplicate-free list satisfies
`identity_channel_preserves` and `identity_channel_sufficient` for every
preference. A deterministic post-processing channel induced by `q : X → Z`
satisfies `deterministic_channel_preserves`, with conditional score `v (q x)`
at outcome `x`. Consequently `deterministic_postprocessing_cannot_rescue`
proves that if no preference `v : X → Nat` makes `r` sufficient for `s`, then
no deterministic post-processing `q` can make
`compose r (deterministicChannel q ...) ...` sufficient for `s` through any
`u : Z → Nat`.

This is a finite conditional-expectation data-processing statement. It does
not prove a Blackwell-order theorem for all real-valued stochastic kernels, nor
a behavioral Axiom-of-Choice dependency.

## Additive discrepancy under composition

Suppose the upstream channel has conditional-score discrepancy at most `δr`
from `r.scale * s`, and the downstream channel has discrepancy at most `δg`
from `g.scale * v`:

```lean
∀ y ∈ r.outcomes,
  natAbsDiff (conditionalScore r v y) (r.scale * s y) ≤ δr
∀ x ∈ g.outcomes,
  natAbsDiff (conditionalScore g u x) (g.scale * v x) ≤ δg
```

Then `compose_stability_bound` proves

```text
natAbsDiff (conditionalScore (compose r g hmid) u y)
  ((r.scale * g.scale) * s y)
≤ δg * r.scale + δr * g.scale
```

for every `y ∈ r.outcomes`. The two terms are the row-sum amplification of the
downstream error and the denominator scaling of the upstream error. The
score-level corollary `compose_score_stability_bound` gives both directions of

```text
reportedScore composite w u
  ≤ originalScore composite w s + (δg * r.scale + δr * g.scale) * totalWeight composite w
originalScore composite w s
  ≤ reportedScore composite w u + (δg * r.scale + δr * g.scale) * totalWeight composite w.
```

This is a compositional extension of the single-channel `δ * totalWeight`
stability bound; it does not assert a `(δ * W)` strict-argmin margin for
arbitrary composition families.

## Axiom report and scope

[StochasticCompositionChecks.lean](StochasticCompositionChecks.lean) requests
the axioms of all 15 public theorems, including the arithmetic helpers
`natAbsDiff_le_iff`, `natAbsDiff_le_left`, `natAbsDiff_le_right`,
`natAbsDiff_triangle`, and `natAbsDiff_mul_left_le`. Every declaration reports
only `propext` and/or `Quot.sound`; `natAbsDiff_mul_left_le` reports only
`propext`, and no declaration reaches `Classical.choice` or `sorryAx`.

The module covers finite integer-scaled channels only. It does not formalize
normalized real-valued probability measures, continuous channels, production
Python refinement, or a behavioral Axiom-of-Choice dependency.

## Check

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh --group observations
```
