# How much freedom in a joint preference changes a ranking?

[Explore the thresholds](index.html) · [Exact brackets](thresholds.csv) · [Main theorem](NoiseRange.lean) · [Axiom audit](Audit.lean)

A hidden fair bit X and an independent fair bit Y produce the report pair (Y, Z). Z is the XOR of X and Y, flipped independently with probability e. Each report alone carries no information about X. A fair flip erases the pair’s information as well. The result below concerns the difference between the two separate costs and the joint cost in this model, in nats.

For a single report or pair W and positive preference f the one-step cost is
$B(W;f)=D_{\rm KL}(P_W\Vert f)+H(W\mid X)$, with unit weights.
We subtract the pair cost from the sum of the two single-report costs.
The [quarter-flip example](../preference-bounds.md) derives this convention.
The bounds concern a fixed forecast with independent flips.

## The result for every real flip probability

The separate report preferences are fair. The four ratios of the joint preference to uniform must sum to four and lie in `[1/U, U]`, with U ≥ 1. In the free family either margin of the joint preference can change. In the fixed family both must remain fair.

Write s(e) = ln 2 + e ln e + (1 − e) ln(1 − e), taking 0 ln 0 = 0. For either family let P(U) be the minimum product of the four allowed ratios. The exact attainable interval of separate cost minus joint cost is

**[s(e) + ln P(U) / 4, s(e)].**

Its lower end crosses zero once, at a threshold T between 1 and 8. Some law gives a tie exactly when U ≥ T. Some law reverses the ranking exactly when U > T. Both thresholds are symmetric about e = 1/2 and fall strictly as e increases from zero to one half. At one half both equal one. At every other flip probability the free threshold is strictly lower. Thus every U strictly between the thresholds allows a reversal under free margins while every admissible fixed-margin preference preserves a positive gap.

At e = 1/4 the free threshold is about 1.822607 and the fixed threshold is about 1.922305. At U = 1.9 the constraints alone change which conclusions are possible. These statements quantify over the preference families. They do not assert that all joint preferences reverse the ranking.

## How wide is the interval where preserving margins matters?

The [width calculation](width.md) measures the separating interval using
the smallest allowed ratio as the coordinate. It peaks at flip probabilities
near 0.03265135 and 0.96734865. The [second chart](index.html#width)
explains why the widest interval for this coordinate occurs between grid points.

[Three measurements of the same interval](coordinates.md) explains why
the upper-bound span and multiplicative change instead peak at deterministic
flips. The [comparison chart](coordinates.html) includes both analytic peaks
and the full 129-point grid.

## Proof map

| Module | Result |
| --- | --- |
| [VariableChannel](VariableChannel.lean) | Constructs both conditional laws, proves the uniform forecast and exact cost identity, and recovers the original quarter-flip channel. |
| [ProductComparison](ProductComparison.lean) | Proves that the product minima decrease strictly, agree at one, and have a strict ordering above one. |
| [RangeCore](RangeCore.lean) | Translates the existing sharp range and joins the two continuous product branches at three. The intermediate value theorem gives a zero in [1,8]. |
| [NoiseRange](NoiseRange.lean) | Derives the signal bounds, uniqueness, the two equivalences, strict separation and exact agreement with both older analytic cutoffs. |
| [NoiseOrder](NoiseOrder.lean) | Proves symmetry and strict order of the thresholds using the convexity inequality for x ln x. |
| [NoiseWidth](NoiseWidth.lean) | Bounds the error in a cubic estimate on the first product branch. |
| [NoisePeak](NoisePeak.lean) | Establishes a sharp maximum and proves exactly two flip probabilities attain it. |
| [NoiseBoundary](NoiseBoundary.lean) | Recovers zero width at pure noise and refutes extrapolation of the cubic estimate to a deterministic channel. |
| [RatioCore](RatioCore.lean) | Proves the order of the ratio on both product branches and across the switch. |
| [Coordinate](Coordinate.lean) | Proves the maxima and minima of the upper-bound span and relative change, including exact values at the switch. |

## Numerical checks

The [table](thresholds.csv) brackets the first tie in the noisy XOR experiment for **129 exact flip probabilities** from 0 to 1 in steps of 1/128. Each flip has two rows. Free preferences may change both margins. Fixed preferences keep each margin fair. The table gives a **box parameter** U, where the four preference ratios sum to four and each lies in `[1/U, U]`.

| Flip probability e | Free onset U | Fixed onset U |
| --- | ---: | ---: |
| 0 or 1 | 3.7099255003 | 7.4641016151 |
| 1/8 or 7/8 | 2.4945497706 | 3.1720150910 |
| 1/4 or 3/4 | 1.8226073306 | 1.9223052188 |
| 3/8 or 5/8 | 1.3220503948 | 1.3287534385 |
| 1/2 | 1 exactly | 1 exactly |

On this grid the onset falls strictly as e rises to 1/2, and reflecting e to 1−e preserves both brackets exactly. At each of the other 128 flips, the column `reversal_witness` gives a rational U where some free preference has a negative gap and every fixed preference has a positive gap. At 1/2 the uniform law ties already at U = 1, so there is no separating witness. These finite checks accompany the general Lean results. They cover the noisy parity model with fair separate preferences.

## Exact sign calculation

For flip probability e = a/b in lowest terms, the minimum separate-minus-joint gap is D = ln 2 − H(e, 1−e) + (ln P)/4. Write r = 1−1/U. The minimum ratio product P is 1−2r² for free margins up to U = 3 and (1−r)³(1+3r) above 3. For fixed margins P = (1−r²)².

To find the sign, the script compares Pᵇ × 2⁴ᵇ × a^(4a) × (b−a)^(4(b−a)) with b^(4b) using integers after clearing the denominator of Pᵇ. A zero-mass term contributes one to this product. At both ends of each resulting bracket a second calculation enumerates feasible vertices and reconstructs the signal from the two conditional report laws.

We bisect [1, 8] 48 times for each nontrivial tie. Rational endpoints have signs +1 and −1 and differ by at most 7/2⁴⁸. Only the two exact unit ties have zero signs. Decimal midpoints are for display. Integer square roots enclose both historical quarter-noise cutoffs strictly inside the new brackets, including (54 + 3√66)/43 and 1/(1−√(1−4/√27)). At e = 0 and 1 the check also uses U⁴−64U+48 = 0 above 3 for free margins and U = 4+2√3 for fixed margins.

## Reproducing the calculations

Run these commands from the repository root after installing the project's
pinned Lean toolchain and Mathlib dependencies. The numerical check and its
tests need only Python 3.11 or newer.

```sh
python3 -B specs/mathematical-foundations/variable-noise/verify.py
python3 -I -B specs/mathematical-foundations/variable-noise/check.py
python3 -I -B specs/mathematical-foundations/variable-noise/peak.py
python3 -B specs/mathematical-foundations/variable-noise/compare.py
python3 -B specs/mathematical-foundations/variable-noise/test_noise.py
```

The [verification script](verify.py) builds the finite information dependency
in Lake, then compiles the four preference modules and these ten additions
into an empty temporary directory with warnings as errors. It checks all
67 public theorem names against [Audit.lean](Audit.lean) and permits only
`propext`, `Classical.choice` and `Quot.sound` in the dependency reports.
These are supplemental proofs outside the main catalogue.

The [numerical checker](check.py) rejects stale CSV bytes and chart data.
Add `--write` to regenerate both. Open [the interactive chart](index.html)
locally to inspect the rounded values. Lines interpolate the sampled points.
The exact endpoints in the table and the quantified Lean statements serve
different purposes. The [independent Coq argument](independent/README.md) derives
the channel information, constructs the unique radii and establishes
the [constrained minima and first ties](independent/decisions.md).
The [attainable interval](independent/attainment.md) includes the
entire range of gaps under either margin constraint.
