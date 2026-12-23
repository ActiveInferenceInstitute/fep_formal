# Safe decisions under fixed-report-marginal contamination

[SafeReport](safe-report.md) replaces a fraction `t` of the whole joint law and
charges the largest departure rate once. Here the contaminant must preserve the
nominal report marginal. A fraction `t` of the law is replaced at each report
`y` in proportion to the nominal report mass `m y = μ(false, y) + μ(true, y)`,
using an arbitrary within-report state law `ρ y` on `{false, true}`:

$$
\nu(x,y) = (1-t)\,\mu(x,y) + t\,m(y)\,\rho(y)(x).
$$

The binary state and finite report space `Y` remain fixed. This is a different
budget from [source error and replacement](radius-report.md) and from the
arbitrary-joint replacement of [SafeReport](safe-report.md).

## Assumptions

- `Y` is finite; the sum formula does not actually need nonemptiness.
- `μ : Bool → Y → ℝ` is a nominal joint mass array. The linear identities hold
  for real arrays. The inequalities and maximin theorem assume the report
  margin `m y` is nonnegative, which holds for any probability law.
- `b : Y → Bool` is the fixed baseline, `q : FiniteKernel Y Bool` is a
  challenger, and `ρ : Y → FiniteLaw Bool` supplies the contaminant conditional
  law at each report.
- `0 ≤ t ≤ 1`. When `t = 0` the contaminant is absent; when `t = 1` only the
  report-proportional replacement remains.

## Theorems

All declarations live in `FEP.SafeMarginalReport` in
[SafeMarginalReport.lean](SafeMarginalReport.lean), importing the unmodified
[SafeReport.lean](SafeReport.lean) and [DriftReport.lean](DriftReport.lean).

| Claim | Lean declarations |
| --- | --- |
| Report margin and marginal contaminant | `margin`, `marginal`, `baselineLaw` |
| Exact saving formula | `saving_marginal` |
| Lower bound and point contaminant attainment | `saving_marginal_lower`, `saving_marginal_attack` |
| Protects iff over all `ρ` | `protects`, `protects_iff` |
| Per-report net edge and clipped upside | `balance`, `upside` |
| Exact guarantee identity and bound | `guarantee_eq`, `guarantee_le_upside` |
| Deterministic switching rate and attainment | `switchRule`, `switch_rate`, `switch_guarantee` |
| Exact maximin over randomized challengers | `maximin` |

## Derivation

Let `rate y = q(y, !(b y))` and `edge y = μ(!(b y), y) - μ(b y, y)`.

1. Expanding `saving` linearly and using
   `saving_eq` gives the exact identity

   $$
   \mathrm{saving}(\nu,b,q)
   = (1-t)\,\mathrm{saving}(\mu,b,q)
     + t\sum_y m(y)\,\mathrm{rate}(y)\,
       \bigl(\rho(y)(!(b y)) - \rho(y)(b y)\bigr).
   $$

2. For a binary `FiniteLaw`, `ρ(y)(!(b y)) - ρ(y)(b y) ≥ -1`, with equality at
   `ρ(y) = pointMass (b y)`. Since `m(y) ≥ 0` and `0 ≤ rate(y) ≤ 1`, the worst
   saving is

   $$
   (1-t)\,\mathrm{saving}(\mu,b,q) - t\sum_y m(y)\,\mathrm{rate}(y),
   $$

   and the choice `ρ(y) = pointMass (b y)` attains it.

3. Consequently `q` protects threshold `r` against every `ρ` exactly when

   $$
   r \le (1-t)\,\mathrm{saving}(\mu,b,q) - t\sum_y m(y)\,\mathrm{rate}(y).
   $$

4. Writing `balance(y) = (1-t)\,edge(y) - t\,m(y)`, the right side equals
   `∑_y rate(y) * balance(y)`. Because each `rate(y) = q(y, !(b y))` lies in
   `[0,1]`, the maximum over all kernels `q` is

   $$
   \sum_y \max\bigl((1-t)\,edge(y) - t\,m(y),\,0\bigr).
   $$

   It is attained by the deterministic rule that switches to `!(b y)` exactly
   where `(1-t) edge(y) > t m(y)`, and keeps `b y` otherwise.

## Boundaries and ties

- `t = 0`: the formula reduces to the nominal saving, and the maximin becomes
  `∑_y max(edge(y), 0)`, the SafeReport upside.
- `t = 1`: only the report-proportional contaminant remains. Every challenger
  has worst saving `-∑_y m(y) rate(y) ≤ 0`, and keeping the baseline attains
  the maximin value `0`.
- Zero report mass `m(y) = 0`: that report contributes neither to the
  contaminant charge nor to the clipped maximin term.
- Zero or negative `edge(y)`: the maximin term `max(balance(y), 0)` is zero,
  and a rule with `rate(y) > 0` there cannot improve the guarantee.
- Equality `(1-t) edge(y) = t m(y)`: both actions contribute zero. The
  deterministic witness `switchRule` keeps the baseline on ties; any mixture
  is also optimal at that row.
- Zero/negative `μ` arrays are outside the probabilistic reading; the `margin`
  nonnegativity hypothesis is explicit in the lower-bound and maximin theorems.

Try the [finite report lab](report-lab.html) offline to vary the replacement
budget, two report edges, and two report margins, and compare the nominal flip
rule's exact worst saving with the clipped per-report maximin and its ties.

## Reproduction

From the repository root with the pinned Lean toolchain and Mathlib cache, the
following compiles the local import closure warning-free and audits axioms:

~~~bash
cd lean
tmp="$(mktemp -d)"
base="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$tmp:$base"
for m in BinaryObservation JointRiskMargins FiniteActions SelectiveReport \
  SwitchReport DriftReport SafeReport SafeMarginalReport; do
  lake env lean -DwarningAsError=true -R ../specs/mathematical-foundations -o "$tmp/$m.olean" "../specs/mathematical-foundations/$m.lean"
done
printf 'import SafeMarginalReport\n#print axioms FEP.SafeMarginalReport.saving_marginal\n#print axioms FEP.SafeMarginalReport.saving_marginal_lower\n#print axioms FEP.SafeMarginalReport.saving_marginal_attack\n#print axioms FEP.SafeMarginalReport.protects_iff\n#print axioms FEP.SafeMarginalReport.switch_guarantee\n#print axioms FEP.SafeMarginalReport.maximin\n' > "$tmp/Audit.lean"
lake env lean -DwarningAsError=true -R "$tmp" "$tmp/Audit.lean"
~~~

The independent exhaustive checker uses only integer arithmetic:

~~~bash
uv run python -IB specs/mathematical-foundations/check_safe_marginal_report.py
~~~

It covers 35 nominal tables of four observations on two reports, four
baselines, 25 quarter-step challengers, 25 quarter-step contaminant laws and
five quarter-step budgets. All 437,500 direct contaminated-table comparisons
satisfy the exact formula and the lower bound; 700 maximin games agree with the
clipped sum and the deterministic switching witness, including ties, zero
report margins, zero and negative edges, and `t = 0` and `t = 1`. These counts
describe the finite grid only. The standard axioms reported for every new
theorem are `propext`, `Classical.choice` and `Quot.sound`.
