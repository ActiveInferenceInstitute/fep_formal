# From a numerical experiment to a Lean proof

Download [research-workbench.html](../research-workbench.html) and open the file
in a modern browser. On GitHub, use **Download raw file**. All six experiments,
the exact decision tables, the proof index and the Lean sources travel together.
The file needs JavaScript. It works offline, including from a local directory
with spaces in its name. Only the links labeled GitHub open a website.

## Start with a decision that reverses

1. Open **Observation**. Policy A has prior odds 11 to 10. The model is
   symmetric under reflection, so the true continuous scores agree. Yet with
   twice as many bins on the right, the raw log odds at level 9 are about
   −0.07798. The raw score favors B. Correcting for cell volume gives +0.09531
   and restores A. Increase the level. The error after correction shrinks
   while the raw bias stays at $-\log(2)/4$.
2. Choose **Use this grid for a loss bound**. This carries over the widest
   cell and the precision. **Resolution** holds the per-step execution
   charge fixed and bounds the absolute difference in normalized discounted
   losses. With discount 0.99, zero charge and precision 1, level 13 is the
   first grid that certifies a 5% gap. **Execution bottleneck** raises the
   charge to 0.001. Even zero mesh now leaves a bound of 9.9%.
3. In **Scaling**, the effective horizon increases tenfold per step. With
   both exponents at one the limiting bound is 28%. Try **Faster decay**,
   then **Slow execution**. A limit of one means the guarantee becomes
   uninformative. It makes no claim about the realized gap in a particular
   system.
4. Select the theorem below the calculation. Inspect its assumptions, follow
   its imports and copy the replay command. **Return to experiment** keeps
   the settings. Use the arrow keys on a focused slider to take one step.
   **Reset** restores that experiment's defaults. Each preset starts from
   the defaults.

## What to try next

| Experiment | Try | What the linked mathematics establishes |
| --- | --- | --- |
| Observation | Give both halves the same width, then refine only the right half. | [Observation limits](../observation-limit.md) derive the log-odds bias and the corrected score limit under positivity and regularity conditions. |
| Resolution | Hold the discount fixed and vary the charge until refinement stops helping. | [Resolution to return](../resolution-to-return.md) inverts the upper bound and gives a sufficient grid condition for actual loss. |
| Scaling | Set one amplitude to zero. Its exponent no longer affects the limit. | [Long horizons](../resolution-to-return.md) characterize exactly when the certificate vanishes. |
| Memory | Compare identical actions with a 1% mismatch. Set the prefix length to zero or 500. | [Discounted control](../discounted-control.md) gives a sharp history-dependent example despite complete physical reset. |
| Test design | Compare three and four tests on the perturbed line. Open the details to read the exact fractions and a separating test for each pair. | [Decision certificates](../decision-certificates.md) prove a stopping rule and three complete budget curves. The [moving posterior](../decision-design/perturbed-line.md) has a separate analytical derivation. |
| Calibration | Compare a square with pure beliefs at the same mass ratio. Collapse the square to radius zero. | [Geometric calibration](../geometric-calibration.md) gives sharp factors four and three. The ratio is undefined when all beliefs coincide. |

The square in **Test design** uses three states. The one in **Calibration**
uses four. Changing between tabs does not identify the two models.

## Save, share and reproduce

**Copy settings** gives a URL fragment. Append it to another copy of the
workbench, replacing any old fragment. For example,
`#design?example=near-line&budget=4` selects the fourth-test redesign.
A fragment carries settings only. **Save JSON** includes the inputs, result,
related theorem and edition. **Open JSON** recomputes a saved result locally
before restoring it. Files over 100,000 bytes are refused by the browser.
If the edition changed, open the original HTML or rerun the calculation in
the new edition and keep the two records separate.

From this directory, with Node.js 22 or newer and the repository Python
interpreter available as `python3`, reproduce an exported example.

```bash
node check-case.mjs /path/to/fep-resolution.json
```

The `fep-workbench/v1` edition identifies the embedded inventory, Lean sources,
verified tables and the text of [model.mjs](model.mjs) and [study.mjs](study.mjs).
This allows a layout change to preserve compatibility. Settings must be on
their declared grids. Integers, rational strings, object keys and signs must
match. Floating results use a relative tolerance of $2\times10^{-12}$ with
an absolute tolerance of the same size for the difference of nearly equal
observation scores. The reader returns recomputed values. A matching case is
a numerical reproducibility check. A file can be edited and recomputed by
anyone.

## What the proof index means

The index covers the [decision replay](../replay/README.md), a supplement to
the main catalog. Search for `vanishing_iff` or `certificate β`, select a
proof group, or follow **Imported by** to a downstream module. Shared imports
explain why group sizes overlap. A link from an experiment identifies a
related proposition. Inspect its quantifiers and hypotheses before applying
it. The source excerpt is for navigation. **Complete module and SHA-256**
gives the embedded text and its digest. GitHub links follow the current
default branch, which can move ahead of the downloaded file.

Run these commands at the repository root after preparing the
[pinned Lean workspace](../../../lean/README.md). The first two commands
need only Python and Bash.

```bash
proofs=specs/mathematical-foundations/verify_decision_policy.sh
bash "$proofs" --list
bash "$proofs" --group design --numerical
bash "$proofs" --group resolution
bash "$proofs" --all --receipt output/decision-replay.json
bash "$proofs" --all --verify-receipt output/decision-replay.json
```

The combined command runs independent numerical checks and compiles the
selected Lean sources. The last command checks the local receipt against
current inputs. The browser never invokes Lean. The [exact solver and
independent verifier](../decision-design/README.md) cover every displayed
decision table. Only the named instances have dedicated Lean proofs.

## Maintain the workbench

Run from this directory with the same interpreter on `PATH`. No package
installation, server or JavaScript build framework is needed.

```bash
node --test test.mjs
node build.mjs
node build.mjs --check
```

| Change | Owner | Invariant to retain |
| --- | --- | --- |
| Formula | [model.mjs](model.mjs) | Return unrounded data. Evaluate small tails and near-boundary cases before any formatting. |
| Inputs and case schema | [study.mjs](study.mjs) | Supply defaults, valid ranges, presets, scope and qualified names. Every route uses the same validation. |
| Tables and Lean data | [tables.py](tables.py), [source.mjs](source.mjs) | Verify every exact frontier and check module hashes and declaration positions at build time. |
| Charts | [figures.mjs](figures.mjs) | Give plots labeled values and a table or equivalent text. Keep exact rational witnesses available. |
| Navigation and proof search | [reader.mjs](reader.mjs), [library.mjs](library.mjs) | Handle invalid fragments, browser history, keyboard input and offline use. Render Lean and user text as text. |
| Layout | [shell.html](shell.html), [styles.css](styles.css) | Check narrow screens, both color schemes and print with details open and closed. |
| Assembly | [build.mjs](build.mjs) | Rebuild the single HTML file after editing any input. Check the edition and regenerated bytes. |
| Regressions | [test.mjs](test.mjs) | Cover boundary cases, independent forward calculations, all presets, theorem links and altered exports. |

To add an experiment, first state the model and a falsifiable numerical
prediction. Implement it without browser state, register its controls and
related theorem, supply a text-equivalent figure and add boundary tests.
For a new Lean group, follow the [replay maintenance guide](../replay/README.md#maintaining-the-runner)
before rebuilding. Keep numerical examples and kernel results separately
reproducible.
