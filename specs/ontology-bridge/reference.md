# Compare two models at one report distribution

Can we decide which resolution has the smaller optimized conditional GFE
without running either optimizer? In this example the supplied trials tie.
A **single reference law on future reports** certifies that the finer model
has the lower minimum. The calculation uses integer powers of rational numbers.

Run from the FEP_Formal root after setup.

```sh
uv run --locked python -m specs.ontology-bridge.reference
```

Read a pair of fields as $\log(\mathrm{ratio})/\mathrm{denominator}$ in
nats. In the original comparison both endpoints are zero. After the swap
the lower ratio exceeds one. The [arithmetic](reference.py) replays all
absolute scores and checks the proposed laws independently of the iterative
solver. Both controls are separate from the eight pinned exchange models.

## A state shared by two cells

Use the following forecast $r$, grouping $C$, and two preference laws on
reports. The **future** sensor reports the state perfectly. The past
observation has evidence $1/2$ and posterior $r$. Its recognition law is
concentrated on state 1.

| State | Forecast | Cell 0 | Cell 1 | Original preference | Swapped preference |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 1/4 | 1 | 0 | 1/4 | 1/2 |
| 1 | 1/2 | 1/2 | 1/2 | 1/2 | 1/4 |
| 2 | 1/4 | 0 | 1 | 1/4 | 1/4 |

Both the predicted cell law $t$ and the projected recognition law are fair.
The predictive Bayes inverse $R$ has rows $(1/2,1/2,0)$ and $(0,1/2,1/2)$.
At a trial $b=(u,1-u)$, the expanded law is $(u/2,1/2,(1-u)/2)$.
The report distribution at the two resolutions agrees. Grouping discards
$\log 2$ of observed KL and adds $\log 2$ of ambiguity. The middle state
erases exactly half of the cell divergence, so the total change at the trial
is $D(b\Vert t)/2$. This holds for every strictly positive preference.

At $b=t$ the **difference** is zero under either preference. Each absolute
trial score rises from $\log 4$ to $\log 4+\tfrac14\log 2$ after the swap.
Freezing these two trials obscures what happens at the independent minima.

## The certificate

Use the [one-step objective](README.md#follow-the-three-costs). For a
prediction $r$, sensor $A$, preferences $c$ and reference reports $v$, set

$$
\ell_i = H(A_i)+\operatorname{CE}(A_i,c)-\operatorname{CE}(A_i,v),\qquad
Z=\sum_i r_i e^{-\ell_i},\qquad \alpha_i=r_i e^{-\ell_i}/Z.
$$

Use only occupied states and require $c$ and $v$ to be positive on reachable
reports. The future cost of any supported trial $a$ decomposes as

$$
D(a\Vert r) + G(a) = -\log Z + D(a\Vert\alpha) + D(aA\Vert v).
$$

The optimum is therefore at least $-\log Z$ and at most
$-\log Z+D(\alpha A\Vert v)$. Set the report law once. Apply these two
bounds to the fine model $(r,A)$ and coarse model $(t,RA)$ with $r=tR$.
Write $\alpha,\beta$ for the two tilts and $\delta=\log(Z_f/Z_c)$.
The optimized future penalty $y$ satisfies

$$
\delta-D(\alpha A\Vert v)\le y\le\delta+D(\beta RA\Vert v).
$$

To compare the total minima, subtract the lost observed KL from **both**
endpoints. For the future penalty alone, `futureLoss_nonneg` also lets
us raise a negative lower endpoint to zero before subtracting the lost
observed KL. Subtracting two lower bounds alone would miss the fine error.

For the swapped preferences choose $v=(200,225,144)/569$. Its entries
are proportional to $c_i/s_i^2$ for $s=(6,4,5)$. The resulting tilts are
$\alpha=(36,32,25)/93$ and $\beta=(6,5)/11$. Neither predicts $v$.
To check a proposal $a$ without transcendental functions, clear the sensor
denominators by $D$ and compare the products

$$
(a_i/r_i)^D\prod_{j:A_{ij}>0}\left(\frac{v_j}{A_{ij}c_j}\right)^{D A_{ij}}.
$$

They must all equal the same $Z^{-D}$ on the active states. The
[product checker](optimize.py) also handles the distinct case where
$v=aA$ and equal products certify a minimum. At an external reference law
the report error still matters.

Here $\delta-\log 2=\log(93/88)$. An elementary sign check uses
$\log(93/88)\ge 5/93>1/20$ and

$$
D(\alpha\Vert v)\le\sum_i(\alpha_i-v_i)^2/v_i
=350353/31136400<1/80.
$$

The exact logarithmic products give the sharper enclosure
$0.04954995555 < y-\log 2 < 0.07894244385$ nats.

## An independent check of both minima

For the swapped law write $g=(\sqrt2,\sqrt2,1)/(1+2\sqrt2)$ and
$h=(\sqrt[3]2,1)/(1+\sqrt[3]2)$. The fine and coarse future costs
complete to KL divergences. Specifically,

$$
\begin{aligned}
G_f(a)&=D(a\Vert r)+D(a\Vert c)\\
      &=2D(a\Vert g)-2\log((1+2\sqrt2)/4),\\
G_c(b)&=D(b\Vert t)+D(bR\Vert c)+\log 2\\
      &=\tfrac32 D(b\Vert h)+3\log 2-\tfrac32\log(1+\sqrt[3]2).
\end{aligned}
$$

The first identity uses $g_i$ proportional to $\sqrt{r_i c_i}$.
For the second, insert $bR=(u/2,1/2,(1-u)/2)$. Its report KL contributes
$\tfrac12\sum_j b_j\log b_j+(1-u/2)\log 2$. The same formulas hold at
the endpoints by the zero-mass convention.

Each model reaches its minimum when its remaining KL vanishes. Include
the observed terms $\log 4$ (fine) and $\log 2$ (coarse) to obtain

$$
y-\log 2=2\log((1+2\sqrt2)/2)-\tfrac32\log(1+\sqrt[3]2),
$$

about $0.075619$ nats. The [arithmetic test](../../tests/test_report_reference.py)
encloses both roots using integer powers and checks this expression
against the independent minimum intervals.

## Where the difference comes from

There is a closed form for **every** positive preference in this example.
Write the preference as $c=(2x^6,m^2,2z^6)/N$, where $N$ is the sum of
these weights. Real $x,m,z>0$ cover the whole interior of the simplex.
Integers give rational minimizers, useful for testing the solver.

Let $s=x^3+z^3$, $k=x^2+z^2$. The fine minimizer is
$g=(x^3,m,z^3)/(s+m)$ and the cell minimizer is $h=(x^2,z^2)/k$.
Write $T_f^*,T_c^*$ for the minimum **total** scores, including the past.
Substituting into the preceding KL calculation gives

$$
\begin{aligned}
T_f(p)&=T_f^*+2D(p\Vert g), & e^{T_f^*}&=\frac{8N}{(s+m)^2},\\
T_c(b)&=T_c^*+\tfrac32 D(b\Vert h), & e^{2T_c^*}&=\frac{8N^2}{m^2 k^3}.
\end{aligned}
$$

For example, the coefficient of $b_j\log b_j$ in the cell objective is
$1+1/2$. The exclusive report associated with cell $j$ has mass $b_j/2$.
Its contribution involving the preference is $-(b_j/2)\log c_{2j}$.
The shared report always has mass $1/2$. This makes $h_j$ proportional
to $c_{2j}^{1/3}$.

The difference separates into two nonnegative terms.

$$
T_c^*-T_f^* =
\log\frac{(s+m)^2}{4sm} + \tfrac12\log\frac{2s^2}{k^3}.
$$

The first term measures whether $g$ puts half its mass on the shared
state. Its numerator exceeds its denominator by $(s-m)^2$. The second
term measures the imbalance at the two ends. Indeed,

$$
2s^2-k^3=(x-z)^2(x^4+2x^3z+2xz^3+z^4).
$$

Both vanish exactly at $c=r$. To isolate the first contribution use
$(x,m,z)=(1,3,1)$. To isolate the second use $(1,9,2)$. The
[arithmetic test](../../tests/test_report_reference.py) also checks the
solver on either side of a near tie. For a returned law $p$ with known
minimizer $g$, it bounds the fine excess independently by
$2\sum_i(p_i-g_i)^2/g_i$ using $\log u\le u-1$. The cell calculation
uses the factor $3/2$ and $h$.

## A sharp bound from any cell trial

The [closed-form proof](ClosedForm.lean.in) gives a way to use a cell
trial even before finding the cell optimum. Suppose the fine optimum
$g$ is known. For any trial $b$, expand it to $bR$ and compute

$$
U(b) = 2D(bR\Vert g) + \tfrac12 D(b\Vert t).
$$

The first term is the cost of using the expanded law in place of $g$.
The second is the gap between the two models at that trial. Adding them
gives the cost of the cell trial above the fine **minimum**. Subtract
the cell trial's excess to obtain

$$
U(b) = T_c^* - T_f^* + \tfrac32 D(b\Vert h).
$$

Thus $U(b)$ bounds the optimized gap from above, with equality exactly
at $b=h$. In particular the fair trial gives $2D(r\Vert g)$ as an upper
bound. This bound is exact when the two exclusive preferences agree,
even if the preference of the shared state changes. All these statements
concern this overlapping model with its specified past and perfect future
sensor.

## When the bound is tight

With a common report reference the report KL cancels between a trial
and its expansion. Use $W$ and $L$ from the [grouping identity](README.md#change-the-resolution-of-the-state).
The [comparison lemmas](Reference.lean.in) establish

$$
\delta+D(b\Vert\beta)=W(b)+L(b,t,R)+D(bR\Vert\alpha).
$$

In particular $\delta\ge0$. If $\alpha A=v$, one coarse tilt gives
$\delta\le y\le2\delta-W(\beta)-L(\beta,t,R)$ by data processing.
The swapped example uses the more general two-residual bounds above.

For perfect reports, positive state, cell and preference masses and common
reverse-row entropy $h$, the [equality theorem](Minimum.lean) gives $y\ge h$.
Equality requires the preference-to-forecast ratio to be constant within each
reverse row. Connect two cells whenever they share a supported state.
The ratio must agree along any path in this graph. When the graph is
connected, normalization forces $c=r$, which also suffices.
In our model state 1 connects both cells and $h=\log 2$. Thus the **total**
optimized comparison ties exactly at the original preference and strictly
favors the fine model for every other positive preference.

## Check the proofs

```sh
uv run --locked python -m specs.ontology-bridge.reference_probe
uv run --locked pytest tests/test_report_reference.py -q -n 0 --no-cov
uv run --locked pytest tests/test_state_resolution.py -k "common_report or common_reference or cell_profile" -m serial_lean -n 1 --no-cov
```

The first command prints Lean source. The serial test compiles that source,
including the [specific overlap argument](Overlap.lean.in) and the
[exact solution](ClosedForm.lean.in), and audits the axioms of all 59
named statements. `MixedSwap.halfDivergence` proves that
the expansion halves cell KL against every positive reference on cells,
even at a point trial. `MixedSwap.trialGap`
proves the formula for every trial and positive preference. A second
serial test permutes the reference while preserving its mass and requires
Lean to reject both sets of row equations. A third keeps the correct
minimum and substitutes the fine coefficient of 2 for the cell coefficient
of 3/2. It requires a rejection inside the cell profile proof itself. The positive test also checks separately obtained
minimum intervals for the same experiments. The proof of
`MixedSwap.strictAtOneReference` uses the two fixed tilts and exact
products. It has no dependence on the optimizer intervals.

In `OntologyReplay.MixedSwap.ClosedForm`, `covers` proves that the
parameterization includes every positive preference. The theorem
`constant_product` turns a row equality at one law into an identity for
every competitor. The result of `solve` includes both infima, both
uniqueness statements and the equality criteria for each contribution.
Use `Weights.trial_identity` for the exact error of $U(b)$ and
`Weights.fair_bound` for the fair-trial criterion.
