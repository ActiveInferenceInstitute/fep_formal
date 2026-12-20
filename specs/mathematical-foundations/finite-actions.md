# Which reports can share an action?

Three reports can agree in pairs and still lose decision value when
combined. Take a uniformly distributed state in $\{0,1,2\}$, observe it
perfectly and choose one of three actions. Pay one unit if the action
equals the state and zero otherwise.

| Report | Joint risk of action 0 | Action 1 | Action 2 | Optimal actions |
| --- | ---: | ---: | ---: | --- |
| 0 | 1/3 | 0 | 0 | 1, 2 |
| 1 | 0 | 1/3 | 0 | 0, 2 |
| 2 | 0 | 0 | 1/3 | 0, 1 |

Any two rows share a zero-cost action. Combining all three rows forces
expected loss $1/3$, even if the agent can randomize. With the original
report, a rule that splits mass equally between the two safe actions
achieves zero. The [two-action criterion](joint-risk-margins.md) needs
a stronger test once a third action is available.

## Price an observation

Fix finite states $X$, reports $Y$, a nonempty finite action set $A$,
a prior $p$, a channel $K$ and real losses $L(x,a)$. For each report
compute the joint risk and its excess over the best choice.

$$
J_y(a)=\sum_x p(x) K(y\mid x)L(x,a),\qquad
r_y(a)=J_y(a)-\min_b J_y(b).
$$

A zero-probability report has zero joint risk for every action. Every
regret $r_y(a)$ is nonnegative. For a randomized decision rule $D$, the
excess over the optimal observed risk is exactly

$$
R(D)-\sum_y\min_b J_y(b)=\sum_y\sum_a D(a\mid y)r_y(a).
$$

This follows by summing the row minimum against the unit mass of each
row of $D$. Equality to zero requires every action used with positive
probability to minimize its row. In particular a deterministic minimizer
always exists.

The value $V(K)$ is the saving relative to the best constant action. Its
formula follows by applying the same identity to each constant rule.

$$
V(K)=\min_a\sum_y r_y(a).
$$

An observation bought for a fixed fee $c$ gives a strict improvement
exactly when **every** action has total regret above $c$. Equality with
the smallest total regret is a tie.

## Route the reports through another channel

Let $G(z\mid y)$ be a stochastic channel to a finite output alphabet.
At output $z$, the cost of using action $a$ in place of the original
report-dependent optimum is $\sum_y G(z\mid y)r_y(a)$. Minimize this
quantity separately at each output to obtain

$$
V(K)-V(GK)=\sum_z\min_a\sum_y G(z\mid y)r_y(a).
$$

Each term is nonnegative. Thus the channel preserves value precisely
when **for each output there is one action optimal for all reports
feeding that output with positive weight**. The action can depend on
the output. A report can feed several outputs. In the opening example
the three sets of minimizers have empty intersection, which explains
the loss under erasure.

## Approximate reconstruction

For a second channel $H$ on the original report alphabet, assume
$\ell_x\le L(x,a)\le u_x$ for every action. Then

$$
V(K)-V(H) \le
\sum_x p(x) (u_x-\ell_x)\,
\frac{1}{2}\sum_y |K(y\mid x)-H(y\mid x)|.
$$

Use an optimal rule for $K$ under both experiments. The resulting risk
under $H$ is at least the optimal risk under $H$. Subtract the midpoint
$(u_x+\ell_x)/2$ from every loss in state $x$. The difference of risks
is unchanged because both channel rows sum to one. Bounding each centered
loss by half the range gives the inequality. For a fair bit and zero-one
prediction loss, perfect observation versus constant output attains
$1/2$ on both sides.

Take $H=RGK$ for any decoder $R$. Because $V(H)\le V(GK)$, the same
bound controls the loss from passing through $G$. Exact reconstruction
on states of positive prior mass suffices for equality of the values for
every finite action set and loss table. A single table with a common
minimizer can preserve value even when reconstruction fails. The
[decision tests](DecisionSufficiency.lean) use several tables to examine
that converse.

## Proof and replay

[FiniteActions.lean](FiniteActions.lean) uses the existing finite laws
and kernels in namespace `FEP.FiniteActions`. The claims concern one
decision after one observation, with fixed losses and prior.

| Claim | Declaration |
| --- | --- |
| Null reports and exact regret | `jointRisk_null`, `regret_nonneg`, `regret_zero_iff` |
| Randomized rules and deterministic attainment | `ruleRisk_excess`, `ruleRisk_eq_iff`, `observedRisk_minimum` |
| Value and strict fee threshold | `value_eq`, `value_nonneg`, `worth_price_iff` |
| Loss through a channel and common optimal actions | `garbling_loss_eq`, `value_comp_le`, `garbling_preserves_iff` |
| Sensitivity and recovery on prior support | `value_sub_le_of_range`, `value_congr`, `value_eq_of_recovery` |
| Agreement with the binary formula | `binary_value_eq` |

The [import checks](FiniteActionsChecks.lean) prove the opening example,
the randomized optimum, an unused report, the binary reduction and the
attained range bound. They print the axioms for all 21 public theorems.
After building the [binary and joint risk modules](joint-risk-margins.md#proof-and-replay),
run from the repository root.

```bash
cd lean
lake env sh -ec '
  export LEAN_PATH="$PWD/../output/margins:$LEAN_PATH"
  D=../specs/mathematical-foundations
  lean -DwarningAsError=true -R "$D" \
    -o ../output/margins/FiniteActions.olean "$D/FiniteActions.lean"
  lean -DwarningAsError=true "$D/FiniteActionsChecks.lean"
'
```
