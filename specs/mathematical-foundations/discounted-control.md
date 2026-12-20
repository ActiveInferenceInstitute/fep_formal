# Discounted control under repeated replanning

Suppose a policy reconsiders its next action after every observation.
Can a small change to the sensors and the policy accumulate into a large
change in running loss? With a discount of $0.99$, even a one percent
chance of choosing a different action at each step can cost $99/199$
of the **normalized** infinite return. This can happen with complete
physical reset after every action and zero reconstruction cost.

## From terminal experiments to a running loss

Use the finite model in [online replanning](replanning.md). Start both
systems at history $h$ with hidden state law and nominal belief $p$.
Each policy draws from its own history of action and report pairs.
The original receives the fine sensor reading. The replacement receives
a reconstructed reading from the [Bayesian decoder](adaptive-recovery.md)
and updates the nominal fine filter. Its actual conditional state may
differ from this filter. The same policies and kernels are used across
all horizons.

After $n$ actions let $f_n,g_n$ be the two expectations of the same
loss $\ell_n(h_n,x_n)\in[0,1]$, allowing time dependence and the entire
history. The first term $n=0$ precedes the first new action. Write

$$
J_\beta(f)=\sum_{n=0}^\infty \beta^n f_n,\qquad
D=J_\beta(f)-J_\beta(g),\qquad 0\le\beta<1.
$$

Here each expectation uses a finite rollout. Geometric domination gives
absolute convergence, so this definition needs no probability measure on
infinite histories. The normalized discrepancy is $(1-\beta)|D|$.

At a common history let $m_a=\min(P_h(a),Q_h(a))$ and $o=\sum_a m_a$.
For action $a$, set $q_a=pT_a$, $w_a=q_aK_a$ and let $p_{ay}$ be the
fine posterior after reading $y$. The charge $c_a(p)$ is expected TV
between the fine and coarse posteriors under $q_a,K_a,G_a$. Use the
[finite budget](Replanning.lean) with $B_0=0$ and

$$
B_{n+1}(h,p)=1-o+\sum_a m_a
\min\left(1,c_a(p)+\sum_y w_a(y) B_n(h(a,y),p_{ay})\right).
$$

Each $B_n$ bounds $|f_n-g_n|$ at the common start. Thus the
[Lean theorem](DiscountedControl.lean) `discounted_bound` gives

$$
|D|\le J_\beta(B)
\le \sum_{n=0}^{N-1}\beta^n B_n+\frac{\beta^N}{1-\beta}.
$$

The last inequality is `truncation`. The signed difference of the two
$N$-term prefixes also approximates $D$ to within this **single** tail
(`gap_tail`). Both omitted sums belong to the same interval from zero
to $\beta^N/(1-\beta)$, so their difference has at most its width.
For example, 44 terms at $\beta=0.9$ leave less than $0.01$ of normalized
error. The statements include $\beta=0$ and $N=0$.

## A bound using only local information

Choose constants $0\le\rho\le1$ and $c\ge0$. A `Region` is a set of
history and nominal belief pairs containing the start for this application.
It must satisfy

$$
o\ge\rho,\qquad
\sum_a m_a c_a(p)\le o c,
$$

and contain each child with $m_a w_a(y)>0$. This allows an **average**
charge among matched actions. A disjoint action or a null fine report
carries no continuation assumption. The replacement can still encounter a
nominally impossible coarse reading, for which the decoder samples from
$w_a$.

Set $d=1-\rho+\rho c$, $E_0=0$ and $E_{n+1}=\min(1,d+\rho E_n)$.
Then `bound_le_envelope` proves $B_n\le E_n$ throughout the region.
For the induction step, discard the caps within the action sum to obtain
$1-o+o(c+E_n)$. When $c+E_n<1$ this decreases as $o$ increases,
so $o\ge\rho$ suffices. Otherwise use $B_{n+1}\le1$ directly.

Writing $V=J_\beta(E)$, shift the absolutely convergent sum by one
step to get $V\le\beta(d/(1-\beta)+\rho V)$. Also $E_0=0$ and
$E_n\le1$, so $(1-\beta)V\le\beta$. Together these give the Lean result
`uniform_discounted_bound`,

$$
(1-\beta)|D|\le (1-\beta)V\le
\min\left(\beta,\frac{\beta(1-\rho+\rho c)}{1-\beta\rho}\right).
$$

The policies may vary with history. No positive mass floor or contraction
of the state dynamics is needed. When $\rho=1$ this yields the smaller of $\beta$ and
$\beta c/(1-\beta)$. At $c=0$ the envelope is exactly $1-\rho^n$,
and `geometric_gap` evaluates its sum.

### Computing the tighter clipped value

The following finite formula is an analytical corollary checked in Python.
For $c>0$ let $k$ be the first positive integer with
$d\sum_{j=0}^{k-1}\rho^j\ge1$. Before clipping, this expression equals
$1-\rho^k+c\sum_{j=1}^k\rho^j\ge1-(1-kc)\rho^k$, so
$k\le\lceil1/c\rceil$. Once the cap binds it stays active.
Summing the increments $\beta^n(E_n-E_{n-1})$ for $1\le n\le k$ gives

$$
(1-\beta)V =
\beta d\sum_{j=0}^{k-2}(\beta\rho)^j
{}+\beta^k\left(1-d\sum_{j=0}^{k-2}\rho^j\right).
$$

Empty sums vanish. For $\rho=1,c=1/2,\beta=1/2$, the normalized
clipped value is $3/8$, improving the preceding upper bound of $1/2$.

## Why physical reset can leave history error intact

The [Lean examples](DiscountedControlChecks.lean) use two actions.
The original always chooses zero. At each step its replacement chooses
zero with probability $\rho$, independently of history. Every transition
sets the state to zero. Reports are constant. The hypotheses hold on
the entire space with $c=0$. Every state-only running loss has identical
expectations (`reset_gap`).

Now charge one when **all** actions so far were zero. The expectations
are $1$ and $\rho^n$ (`survival`). Thus `sharp_reset` proves

$$
(1-\beta)|D|=\frac{\beta(1-\rho)}{1-\beta\rho}.
$$

This attains the uniform bound for every $\rho$ at zero charge. Setting
$\rho=\beta=0.99$ gives the opening example. At $\rho=0$, all omitted
differences for $N\ge1$ equal one, attaining the tail bound as well.

A second example, analytical and checked in Python, lets action $a$
overwrite the state with $a$. Each fixed-action transition again forgets
its input completely. The policies disagree at the root, choosing zero
and one, then both follow the same rule of repeating the last action.
For state loss $x$, the absolute gap stays one after the first step,
giving normalized gap $\beta$. If both instead choose zero at every
later step, the normalized gap falls to $(1-\beta)\beta$. Any argument
for forgetting must account for the controller's memory and its effect
on future actions.

## Verification and scope

[DiscountedControl.lean](DiscountedControl.lean) proves the series,
truncation, regional envelope and uniform bounds. Its
[checks](DiscountedControlChecks.lean) include the first reset example and
print axiom dependencies for 21 public theorems across both files.
The results compare specified policies. They do not establish optimality,
convergence of policy learning or a limit theorem at discount one.

The [independent checker](check_discounted_control.py) uses exact fractions.
It propagates full physical state and chronological histories forward,
replays the decoder and separately computes the budget backward from
nominal joint tables. It checks 300 trees through depth four, including
40 with nominally null coarse readings. Four discounts yield 1,200 cases
and 7,200 prefix comparisons. The discounted sum of stage TVs attains
a positive budget 306 times and has strict slack 516 times. The local
constants measured on each finite tree certify only those tested depths.

A separate check compares the exact infinite memory value to 1,620
prefixes plus their analytical remainders. Of 100 scalar parameter
choices, 36 give a strict improvement from clipping. These computations
supplement the infinite-series proofs and check both reset examples.

From the repository root run

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh
python3 -IB specs/mathematical-foundations/check_discounted_control.py
```
