# What is the initial state worth?

[Sensor and fixed actions](../sensor.md) · [Preference budget](../README.md) · [Direct enumeration](audit.py) · [Lean proof](lean.md) · [Optimal channel at every price](optimizer/README.md) · [Strict cutoff](cutoff/ConstructiveCutoff.lean) · [Independent Coq derivation](coq/README.md)

At neutral preferences an independent coin can outperform both fixed actions
in the [three-state sensor](../sensor.md). It makes the marginal forecast
uniform. To isolate the value of **information**, compare a decision rule
with the best randomized action that cannot see the initial bit. Price
access to the bit in proportion to the information the action carries.

The answer has two parts. There is an exact upper bound on the gain across
all preference logits. There is also a strict threshold for the first
improvement as we move away from a strongly biased preference.

## Which cost is being minimized?

Let the initial bit $S$ be fair. A channel chooses $A$ in $\{0,1\}$ given
$S$. A match emits $S$ and a mismatch emits a fresh fair bit. Write
$E=\mathbf{1}_{\{S\ne A\}}$, $e=P(E=1)$, $z=P(A=1)$ and $h=\ln 2$. The forecast mass
of outcome zero is $p=3/4-z/2$ and expected ambiguity is $h e$.

For a final logit difference $v$, let $q=1/(1+\exp(-v))$ and let $D$ denote
binary KL divergence in nats. Score the **marginal** outcome before
conditioning on the sampled action. Our information-regularized cost is

$$
C_\lambda=D(p\Vert q)+h e+\lambda I(S;A),\qquad \lambda>0.
$$

The first two terms are the sensor's one-step expected free energy.
The last is an explicit modeling choice. This analysis excludes action
priors, past variational inference, generalized free energy and planning
over several observations. An observer who scores a separate forecast
after seeing the action is asking a different question.

A blind channel has $e=1/2$ and $I=0$. It can choose any forecast mass in
$[1/4,3/4]$. Its optimum $p_*$ is $q$ clipped to that interval by
monotonicity of the divergence on either side of $q$. Write
$G=D(p_*\Vert q)+h/2-C_\lambda$ for the gain over this optimum.

## The best possible gain and its unique channel

Define $w=1/(1+\exp(h/\lambda))$. A zero-mass action contributes zero
in every sum below. With $e_a=P(E=1\mid A=a)$,

$$
G=V_\lambda-\lambda\sum_a P(A=a)D(e_a\Vert w)
 - \big[D(p\Vert q)-D(p_*\Vert q)\big],
\qquad V_\lambda=\frac h2+\lambda\ln\frac{1+\exp(-h/\lambda)}2 .
$$

Knowing the action, the error bit determines the initial state. Thus
$I(S;A)=h-H(E\mid A)$. Expanding the conditional divergence gives the
identity, including the endpoint cases. Both subtracted terms are
nonnegative. Equality requires error $w$ on every occupied action, so the
fair initial state and $w<1/2$ force a fair action. Then $p=1/2$, and the
second term vanishes only for $v=0$. Conversely, at $v=0$ the channel that
flips the state with probability $w$ attains the bound.

For example, at unit price the optimum error probability is $1/3$ and
the gain is about $0.058892$ nats. A perfectly informed selector pays
more than the information is worth in this example. The [Lean theorem
`priced_sensor`](InformationPrice.lean) proves the identity, both signs and
the exact equality condition. [Controls](Controls.lean) include actions
with no probability mass and the two deterministic state-dependent rules.

## How far must we move the logits to improve strictly?

Start at $x=4h$ with $L\ge 0$ and $|v-x|\le L$. Put $j=\ln 3$ and define

$$
s=\tanh(h/\lambda),\qquad K=\lambda\ln\cosh(h/\lambda),\qquad
v_c=j+2K.
$$

A strict improvement is possible exactly when $L>x-v_c$. The inequality
is open. At and above the critical logit $v_c$, only the rule that always picks action zero can tie the blind optimum. Every rule assigning positive mass to action one loses strictly. At unit price the budget infimum is $\ln(256/75)$, about $1.227689$.
This comparator and cost differ from the unpriced, fixed-action comparison.

Here is a direct proof. Since $0<K<h<1$ and $j<2h$, we have $j<v_c<x$.
For $v\ge j$ the blind optimum plays action zero. Write
$r_i=P(S=1\mid A=i)$, assigning arbitrary probabilities to null rows.
Expanding both divergences relative to the fixed-action forecast gives

$$
G=z(v_c-v)/2-D(p\Vert3/4)
 - \lambda z D(r_1\Vert(1+s)/2)
 - \lambda(1-z)D(r_0\Vert1/2).
$$

In particular the ambiguity improvement is $hz(2r_1-1)$. Combining
that term with the information penalty on action one gives
$zK-\lambda zD(r_1\Vert(1+s)/2)$. If $L\le x-v_c$, every reachable
$v$ is at least $v_c$ and the gain cannot be positive.

Otherwise take $\epsilon=\min(K,L-(x-v_c))$ and $v=v_c-\epsilon$.
This is feasible and above $j$. For $0<z<1/2$ choose probabilities of
action one, conditional on the two states, equal to $z(1-s)$ and
$z(1+s)$. Then $r_1=(1+s)/2$ and $r_0=1/2-zs/[2(1-z)]$.
The inequality $D(u\Vert t)\le (u-t)^2/[t(1-t)]$ follows from
$\ln y\le y-1$ with the zero terms handled by continuity. It bounds the
remaining two losses by $4z^2/3$ and $\lambda z^2/(1-z)$ respectively.
For $C=4/3+2\lambda$ take $z=\epsilon/(4C)$. The gain is at least
$z\epsilon/2-Cz^2=z\epsilon/4>0$. This construction works however little
room there is above the threshold.

## Proof boundaries and independent checks

The [Lean cutoff theorem](cutoff/ConstructiveCutoff.lean) starts from the
same gain function as the global bound. It proves both directions for
every positive price and every real budget. A negative budget has no
feasible logits. The [boundary checks](cutoff/ThresholdChecks.lean)
establish the unique tie, failure at the infimum, success for every
positive increment and the exact unit-price formula.

The [earlier Coq argument](conditional/Threshold.v) takes the analytic
bounds as hypotheses. The [independent derivation](coq/README.md)
starts with the binary channel and proves global optimality,
uniqueness and the strict budget criterion from the cost. Both
development paths include equality at the cutoff in the blind regime.
There is no checked translation between proof assistants or certified
refinement of the numerical solver. Catalogue status is unchanged.

Run from the repository root with the pinned Lean workspace already
built and the [pinned jsCoq real library](../../selector-coq/README.md)
available. The optional Lean output directory receives the full type and
axiom reports.

```sh
study=specs/mathematical-foundations/selector-budget/information
python3 -IB "$study/verify_lean.py" --lean-root lean --output output/selector-information
python3 -IB "$study/cutoff/verify_cutoff.py" --lean-root lean --output output/selector-cutoff
python3 -IB "$study/conditional/replay.py"
python3 -IB "$study/coq/replay.py"
python3 -IB "$study/coq/controls.py"
python3 -IB "$study/audit.py"
python3 -IB "$study/optimizer/verify_optimizer.py" --lean-root lean --output output/selector-optimizer
python3 -IB "$study/optimizer/verify.py"
```

The independent decimal check starts with the four state-action cells,
then constructs the three next-state masses and marginal observation.
Its two inputs are probabilities of action one. Lean uses their complements.
The check uses 70-digit arithmetic, eight prices and 50,000 grid cases
plus 48 positive witnesses approaching the boundary. The finite grid
alone can miss strict improvements arbitrarily near the infimum.

## Which channel attains the best gain?

The [optimal channel](optimizer/README.md) follows from one scalar
equation. Inside the strict gain region the solution uses both actions.
At either boundary one action disappears and the optimal gain is zero.
The proof covers all finite logits and positive prices. Its uniqueness
claim concerns the conditional probabilities of actions given the state.
The numerical search is checked separately. The conditional Coq result
above establishes the budget argument under its hypotheses only.
