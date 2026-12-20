# Randomizing again after each observation

The [mixture theorem](mixture-recovery.md) samples a plan once.
What if policies reconsider their next action on every step?
For the same loss in $[0,1]$, a fresh overlap calculation at each
history bounds the difference in expected terminal loss. It can be
strictly tighter than charging the full future error on every action.

## Who observes what

Use finite state, action, fine report and coarse report spaces.
At history $h$ of action/report pairs the original policy samples from
$P_h$ and the replacement samples from $Q_h$. Each reads **its own**
history. Neither sees the true state. After action $a$, both use the
same transition $T_a$ on the true state and the same sensor $K_a$
on the resulting state. The first policy receives the fine report.
The second receives a reconstruction from the garbling $G_a$ and the
[decoder](adaptive-recovery.md) computed from its nominal fine filter.

In detail, with nominal belief $p$, let $q_a=pT_a$ and $w_a=q_a K_a$.
Write $p_{ay}$ for the fine posterior from $q_a$ given $y$ and
$r_{az}$ for the coarse one given $z$. Use $q_a$ on a null conditioning
event. Given $z$, the reconstruction law is proportional to
$w_a(y)G_a(z|y)$ when its mass is positive and equals $w_a$ otherwise.
Both filters update by $p_{ay}$ on their respective reported $y$.
The actual conditional state of the replacement can differ from that
belief. Random actions may depend on the entire history and the
initial model. Private memory beyond history requires a separate model.

## Recursive bound

Let $m_{ha}=\\min(P_h(a),Q_h(a))$ and $v_h=1-\\sum_a m_{ha}$.
Set $B_0(h,p)=0$. For $n$ future decisions after this one, put

$$
c_a(p)=\\sum_{y,z} w_a(y)G_a(z|y)
             \\operatorname{TV}(p_{ay},r_{az}),
$$

$$
B_{n+1}(h,p)= v_h+\\sum_a m_{ha}
 \\min\\left(1,c_a(p)+\\sum_y w_a(y) B_n(h(a,y),p_{ay})\\right).
$$

Start both processes from the same law $p$ at $h$ with nominal filter
$p$. For every terminal loss on the final history and state in $[0,1]$,
the absolute difference in expectations is at most $B_n(h,p)\\le 1$.
Taking event indicators gives the same upper bound on total variation
of the joint terminal laws. The Lean statement quantifies over losses.

**Proof.** At a fixed action, insert the value of the replacement
continuation with just the current report drawn from the fine sensor.
The one-step decoder inequality bounds the cost of this substitution
by $c_a$. In the remaining comparison both current reports are fine.
Condition on them, apply induction from each common $p_{ay}$, and
average under $w_a$. Both action values are in $[0,1]$, so cap their
difference by one. The mixture inequality now gives the recursion.
This argument never conditions the actual replacement on a history
and assumes its state law equals the nominal filter.

At depth one the result is the mixture inequality with a single
sensor charge per action. With one action, dropping each cap gives
the earlier additive tree budget. If policies agree and every reachable
fine posterior is recoverable at the current prediction, induction
gives zero. No lower bound on policy or report mass is needed.

## Why the order of the operations matters

Take a stationary fair bit, observed perfectly. Erase the report only
after action zero. Use $P=(3/4,1/4)$ and $Q=(1/4,3/4)$.
The one-step bound is $1/2+(1/4)(1/2)=5/8$, exactly the joint
total variation. Interchanging the policies preserves the budget but
reduces variation to $1/2$. The bound does not predict equality.

Now start with a common fair action. At step two copy the first
report, except that the replacement inverts it after action zero.
The shared first action zero incurs $1/2+1$ before clipping.
Action one incurs zero. Clipping within each action yields $1/2$,
attained by the joint laws. Clipping after the average gives $3/4$.

Finally, require actions zero then one. The first decoded report is
independent of the true bit. The nominal filter assigns probability one
to that report, yet with probability $1/2$ the second physical reading
contradicts it. The fallback repeats the first report. A simulator
that draws the true state from the nominal filter would miss this event.

## Verification

[Replanning.lean](Replanning.lean) proves the result for arbitrary
finite horizons, storing the newest pair first. Its
[checks](ReplanningChecks.lean) print the axiom dependencies.
The [rational checker](check_replanning.py) uses chronological histories
and independently propagates the full joint law. Across 800 cases at
depths zero to three it finds 268 zero budgets, 288 attained positive
bounds, 242 positive distances below the bound and two zero distances
with a positive bound. Forty cases visit a nominally impossible output.

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh
uv run python -IB specs/mathematical-foundations/check_replanning.py
```
