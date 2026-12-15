# Same forecast, different choices

[Move the preference budget](sensor.html) · [Compute the costs](sensor.py) · [Lean proofs](../SelectorSensor.lean) · [Coq proofs](../selector-coq/Sensor.v)

Two rules choose between the same two actions. They produce the same distribution of observations. One can strictly outperform both fixed actions. The other cannot do so at any preference budget. The difference comes from the entropy of the observation conditional on the next state.

This is a realizable example for [FEP Formal #402](https://github.com/ActiveInferenceInstitute/fep_formal/issues/402). It uses the [one-step expected free energy of #401](https://github.com/ActiveInferenceInstitute/fep_formal/blob/a1088835807114d014fa5dc8752d8747805d4485/specs/mathematical-foundations/selector-margin.md). The comparison assumes that the selector can act on the initial state. It charges no extra price for this information. It leaves out any policy prior, past variational term, generalized free energy and multi-step planning objective.

## A sensor with three possible next states

The initial states have probability ½ each. In the two middle columns each entry names a next state. D₀ and D₁ deterministically emit 0 and 1 respectively. U emits either with probability ½. Let $h=\ln 2$. All logarithms are natural.

| Rule | Initial 0 | Initial 1 | Outcome law | Expected ambiguity |
|---|---|---|---|---:|
| Always action 0 | D₀ | U | (¾, ¼) | $h/2$ |
| Always action 1 | U | D₁ | (¼, ¾) | $h/2$ |
| Clear, use the initial state as the action | D₀ | D₁ | (½, ½) | 0 |
| Noisy, use the opposite action | U | U | (½, ½) | $h$ |

Both state-dependent rules use each action half the time. Drawing an independent fair action at either state would also give a fair forecast, with ambiguity $h/2$. That third experiment coincides with neither state-dependent rule.

## The cost and attained optimum

For next-state law $x$, sensor rows $A_s$, forecast $p=xA$ and logits $u$, minimize

$$
C(x,u)=D_{\rm KL}(p\,\|\,\operatorname{softmax}(u))+\sum_s x_s H(A_s).
$$

Start with logits $(4h,0)$. Let $d=(d_0,d_1)$ be the common change, $\delta=d_1-d_0$ and $|\delta|\le L$. Positive fixed-minus-selected margins favor a selector. The common log partition cancels. The difference in negative forecast entropy between each fixed law and the selected law is

$$
J=H(1/2,1/2)-H(3/4,1/4)=\tfrac34\ln3-\ln2,\quad 0<J<h/2.
$$

These signs follow from $16<27<64$. Let $s=+1$ for clear and $s=-1$ for noisy. The two margins are

$$
m_0=J+s\,h/2-(4h-\delta)/4,\qquad m_1=J+s\,h/2+(4h-\delta)/4.
$$

Their minimum loses $|4h-\delta|/4$ relative to $J+s\,h/2$. The closest feasible $\delta$ to $4h$ is $\min(L,4h)$. Hence $d=(0,\min(L,4h))$ attains the optimum. Adding the same constant to both logits has no effect.

$$
M_s(L)=\max_{|\delta|\le L}\min(m_0,m_1)
=J+s\,h/2-\tfrac14\max(4h-L,0).
$$

* Clear wins strictly exactly when $L>2h-4J=3\ln(4/3)$, approximately 0.8630462174. At equality the best perturbation ties action 0 and beats action 1. Spending only that amount at a larger budget still produces a tie.
* Both optima rise with slope ¼ until $L=4h=\ln 16$, about 2.7725887222. Their plateaus are about 0.4773856262 and −0.2157615543 nats. The difference is exactly $\ln 2$ at every budget. Noisy cannot beat both fixed choices.
* The midpoint of the two fixed forecasts is the only matching mixture. It provides the flat upper bound. Its level depends on ambiguity, so matching the forecast alone does not determine whether a strict win is possible.

## A control that changes the answer

At $L=1$ the best clear margin is about **+0.03423845** nats. Omitting the negative forecast entropy term removes $J$ and gives **−0.09657359**. That calculation would predict a strict threshold of $2\ln2$ and the opposite result at this budget. The change of sign is a useful regression test for the exact energy functional.

## Independent checks

The [Lean model](../SelectorSensor.lean) and [Coq model](../selector-coq/Sensor.v)
derive the forecasts and ambiguities from the prior, action table and
sensor. Coq's shared log partition may be any common function because
it cancels in both margins. Both developments characterize the
maximizing difference of increments. The [public Coq statements](../selector-coq/Sensor.json)
include uniqueness of the matching mixture and the exact tie.

The midpoint is the sole matching mixture, even though many weights
can be optimal. At the first plateau budget every weight from ½ through
1 on fixed action 0 minimizes the dual. Thereafter the midpoint alone
remains optimal.

The [direct calculation](sensor.py) constructs the normalized preferences
and evaluates KL plus expected ambiguity at the endpoints and every
feasible crossing. It checks 4,201 slider positions and the two analytic
boundaries at 75-digit precision. A rational series independently
brackets the log thresholds. The displayed tie uses the exact expression,
so decimal rounding cannot turn it into a win.

See the [replay instructions](README.md#reproduce-the-proof-and-arithmetic-checks)
for both proof systems and browser checks.
