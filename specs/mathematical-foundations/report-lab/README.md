# Finite report lab

The [offline lab](../report-lab.html) is a companion to the finite report
results in [safe binary decisions](../safe-report.md),
[hard capacity](../capacity-report.md),
[two operating conditions](../mixture-report.md),
[source error and replacement](../radius-report.md),
[fixed-report-marginal contamination](../safe-marginal-report.md), and
[asymmetric mismatch costs](../safe-asymmetric-report.md). It runs six
experiments locally without a server or network access and links each
experiment to its Lean source file.

`model.mjs` exports pure functions for the six experiments: `safeReport`,
`safeRevise`, `capacityReport`, `mixtureLottery`, `sourceUncertainty`,
`radiusDeficit`, `sourceAttainable`, `marginalReport`, `asymmetricReport`, and
`asymmetricWorst`. The two new panels expose exact baseline-attack saving versus
the clipped per-report maximin under fixed report marginals, and exact
weighted-peak worst saving versus the closed-form asymmetric maximin with its
structured mixed-kernel witness.

## Files

| File | Role |
| --- | --- |
| [model.mjs](model.mjs) | Pure calculations for the safe override, capacity price certificate, two-world minimax lottery, two-budget source-uncertainty guarantee and attainability test, marginal contamination, and asymmetric mismatch costs. |
| [reader.mjs](reader.mjs) | Inline SVG plots, result rendering, and browser controls. |
| [pages.mjs](pages.mjs) | Experiment descriptions, controls, derivations, and boundary checks. |
| [build.mjs](build.mjs) | Deterministically inlines the modules into `report-lab.html`; `--check` refuses stale output. |
| [test.mjs](test.mjs) | Node tests over rational grids, exhaustive finite contaminant and challenger enumeration, subsets, boundaries, and invalid inputs. |

## Build and test

From the repository root:

```bash
node --test specs/mathematical-foundations/report-lab/test.mjs
node specs/mathematical-foundations/report-lab/build.mjs
node specs/mathematical-foundations/report-lab/build.mjs --check
```

Edit the model, pages, or reader and rebuild. The tests establish finite
arithmetic comparisons only; the linked Lean modules own the formal
statements and their hypotheses.
