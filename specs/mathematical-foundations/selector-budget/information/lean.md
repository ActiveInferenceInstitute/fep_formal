# The value of observing a fair binary state

[Lean proof](InformationPrice.lean) · [Boundary controls](Controls.lean) · [Theorem signatures](lean-types.txt) · [Audit queries](Audit.lean) · [Offline verifier](verify_lean.py)

## Model and comparison

A fair bit $S$ is drawn before the controller chooses action $A$. A matching action
emits that bit with certainty. A mismatch emits a fair bit. Write
$a=P(A=0\mid S=0)$ and $b=P(A=0\mid S=1)$. Both range over the full closed
unit interval. With $p=P(A=0)=(a+b)/2$, the mismatch probability and the
probability of observing outcome zero are

$$
e=\frac{1-a+b}{2},\qquad r=\frac a2+\frac e2=\frac14+\frac p2.
$$

All logarithms are natural and $h=\ln 2$. For finite preference logits
$(v,0)$ let $q=\exp(v)/(1+\exp(v))$. Write $K(x,y)$ for the KL divergence
from Bernoulli $x$ to Bernoulli $y$. The priced cost for $t>0$ is

$$
C=K(r,q)+e h+t I(S;A).
$$

Each blind randomized controller uses $a=b$. It therefore pays zero
information cost, incurs ambiguity $h/2$, and can produce any forecast
in $[1/4,3/4]$. The theorem `blind_benchmark` proves that the least blind
cost is $B=K(r_*,q)+h/2$, where $r_*$ is $q$ clipped to this interval.
The proof constructs an attaining blind controller. In particular,
$D=K(r,q)-K(r_*,q)$ is nonnegative.

## The sharp information bound

Let $E$ indicate mismatch and let $x_i=P(E=1\mid A=i)$ on actions
of positive mass. The implementation assigns zero to an absent action's
conditional error. Its weighted contribution vanishes. The proof expands
the four joint cells of mutual information and proves
$I(S;A)=h-H(E\mid A)$, including at zero mass.

Define

$$
w=\frac{1}{1+\exp(h/t)},\qquad
V=\frac h2+t\ln\left(\frac{1+\exp(-h/t)}{2}\right).
$$

The theorem `row_identity` gives
$h(1/2-x)-t(h-H_{\mathrm{binary}}(x))=V-tK(x,w)$.
The theorem `row_bound` includes $x=0,1$ and gives equality exactly at $x=w$.
The theorem `priced_sensor` proves

$$
B-C = V - t\left[pK(x_0,w)+(1-p)K(x_1,w)\right]-D \le V.
$$

For a fair state, matching every supported error row to $w$ forces
$p=1/2$. Equality holds exactly for $v=0$, $a=1-w$ and $b=w$.
Theorems `value_pos`, `symmetric_gain` and `neutral_optimum` show
that this gain is positive and that the neutral optimum is unique.
At a nonzero logit the upper bound is strict. The proof leaves the exact
biased optimum open.

This is a one-step expected cost with a separate information price.
The benchmark uses a single randomized action distribution evaluated
through its forecast. A weighted average of two separately evaluated
pure-action costs would be a different comparison. The proof uses an
explicit two-state channel and does not establish a general theorem for
other sensors, unequal state priors or multiple time steps.

## Reproduce the Lean checks

Use Python 3.11 or later and Git with the repository's Lean 4.36.0
toolchain and all locked packages already installed and built. The
verifier uses only the Python standard library. From the repository root
run

```sh
python3 specs/mathematical-foundations/selector-budget/information/verify_lean.py
```

For a standalone copy, pass `--lean-root` pointing at the prepared
`fep_formal/lean` directory. The default toolchain lookup honors
`ELAN_HOME`. Use `--lake` for an installed Lake binary outside that
layout. An optional `--output` takes a new receipt directory outside
the Lean workspace.

Each proof file compiles in a fresh temporary directory shared across
the three sequential invocations of `lake env lean`. The verifier checks
the compiler commit, workspace pins, tracked package status, package
revisions, reviewed source digests and all 53 theorem signatures. It
requires axiom reports for the 84 explicitly named definitions, theorems
and structure in the two modules. Only `propext`, `Classical.choice`
and `Quot.sound` are allowed. Six of the 53 theorems are controls covering
both absent actions, both deterministic error endpoints, the strict
biased bound and positive neutral gain.

The audit trusts the installed compiler and prebuilt dependencies. It
checks these standalone files independently of the repository's generated
formal catalogue. It does not certify the numerical implementation.
