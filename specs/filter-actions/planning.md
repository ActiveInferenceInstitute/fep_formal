# When is information worth buying?

A hidden bit is true with probability $1/3$. In each period, either guess
the bit and pay one for a mistake, or pay $k$ to learn the bit instead.
A guess reveals nothing, including whether it was correct. The bit is
static. After learning it, all future guesses can be correct.

[Planning.lean](Planning.lean) proves the optimal cost for every horizon
$H$ and every nonnegative price,

$$
V_H(\mathrm{unknown}) = \min(H/3,k),\qquad
V_H(\mathrm{known}) = 0.
$$

At a positive horizon, buy if $k<H/3$ and guess false if $k>H/3$.
Both minimize at equality. At $k=1/2$, one period favors a guess and
two periods favor buying. At a positive price, either report selects its
own matching guess on the next decision. A fixed guess after buying
would throw away this benefit.

The proofs use the repository's [observation-dependent planning
recursion](../../lean/FepSketches/controlled_markov.lean).
Its stage score is an input. The example supplies a purchase price or an
expected mistake cost. It makes no identification of these costs with a
particular information-gain or preference decomposition of expected free
energy. The theorem names are `Sensing.known`, `unknown`, `buy`, `wait`,
`tie` and `follow_report`. A call to `sophisticatedEFEAction` at index $n$
has $H=n+1$ decisions remaining.

## Can the first choice survive a change of model?

Two planners $M,N$ share actions and observation labels. They may have
different belief spaces. Match current beliefs $b,c$ and consider action
$a$. Write $p,q$ for the models' respective observation laws, $b_y,c_y$
for their updates, and $v_y=V^M_n(b_y)$ for the reference continuation.
Both models can optimize again after seeing the report.

1. Bound the local drift
   $D=g^N_n(c,a)-g^M_n(b,a)+\sum_y(q_y-p_y)v_y$
   between $l$ and $u$. Here $g$ denotes the current stage score.
   If $v_y$ lies in $[m,M']$, the observation term has magnitude at most
   $(M'-m)\operatorname{TV}(p,q)$. A constant continuation costs zero
   under this test. The lemma `drift_bounds` proves the range estimate.
2. Initialize both terminal envelopes to zero. For a lower endpoint use

   $$
   L_a = Q^M_n(b,a)+l+\sum_y q_y\bigl(L_n(b_y,c_y)-v_y\bigr).
   $$

   Use $u,U_n$ for the upper endpoint $U_a$. Minimize the lower and
   upper endpoints **separately** over actions to form $L_{n+1},U_{n+1}$.
   The proof requires a matched pair at each child with $q_y>0$, even
   if $p_y=0$. Evaluate the reference update on such a branch using the
   supplied total model. Its contribution cancels for exact drift.
3. A candidate $a$ wins strictly if $U_a<L_r$ for every rival $r$.
   Discard a rival when $L_r>U_{n+1}$. Forcing $a$ now and then replanning
   costs at most $U_a-L_{n+1}$ above the optimum.

`Comparison` records the local bounds and reachable pairs. The proofs
`value_bounds`, `action_bounds`, `certify`, `exclude` and `regret` allow
future decisions to change. `exact_envelope` recovers the perturbed value
when both local endpoints are the exact drift. The backup needs $q$ and
the paired updates. A bound on TV alone does not specify these inputs.
For a family of perturbations the hypotheses must hold for each member.

## Independent checks

Run the [native replay](README.md#replay) and then, from the checkout root,

```sh
.venv/bin/python -IB specs/filter-actions/check_planning.py
```

The [rational checks](check_planning.py) compare the value formula to
all first-purchase times on 1,701 horizon and price pairs. Two further
experiments use a different timing convention. First pay to observe or
pass for free, then make one mandatory guess. All four report-to-guess
maps are enumerated.

- With a fair bit and a 75% accurate sensor, buying costs $k+1/4$
  including the expected mistake. Prices $3/16$, $1/4$ and $5/16$ give
  totals $7/16$, $1/2$ and $9/16$ against a passive cost of $1/2$.
- With a prior of $1/3$, change accuracy from $4/5$ to $1/5$.
  Both report-dependent guesses reverse. The observation law moves by
  $1/5$ in TV and the reference continuation spans $2/9$, giving a
  charge of $2/45$. For fees in $[1/128,3/128]$ the purchase interval
  $[137/1152,143/640]$ stays below the passive $1/3$. The checker
  compares 17 exact prices with that interval and the forced-pass bound.
