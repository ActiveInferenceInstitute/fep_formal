# Replaying the decision and observation proofs

Start in the repository root with the project Python interpreter on `PATH`.
The [supplement](../README.md) describes the claims and assumptions.
The replay uses only the Python standard library and repository helpers.
For the proof commands, first prepare the [pinned Lean workspace](../../../lean/README.md)
and its Mathlib checkout. The numerical commands and inventory work without Lean.

```bash
proofs=specs/mathematical-foundations/verify_decision_policy.sh
bash "$proofs" --list
bash "$proofs" --group resolution --json
bash "$proofs" --group observations --group resolution
bash "$proofs" --group design --numerical
bash "$proofs"
```

The last command compiles all groups and audits their axioms. Use `--numerical`
for the independent Python checks alone, or `--all` for both kinds of check.
Repeated `--group` options select the union, with each dependency built once.
The numerical programs belong to the named groups. Select `--group feedback`
explicitly to run its arithmetic checks alongside the resolution checks.

| Group | Starting point | Declarations in the Lean import closure | Numerical programs |
| --- | --- | ---: | ---: |
| `geometry` | [Sharp calibration](../sharp-calibration.md) and [four-report geometries](../geometric-calibration.md) | 132 | 2 |
| `design` | [Finite tests](../fixed-posterior-tests.md), [certificates](../decision-certificates.md) and [exact solver](../decision-design/README.md) | 171 | 7 |
| `feedback` | [Adaptive recovery](../adaptive-recovery.md), [replanning](../replanning.md) and [discounted control](../discounted-control.md) | 116 | 4 |
| `observations` | [Policy distortion](../policy-distortion.md), [lossless report selection](../report-selection.md), [report sufficiency](../report-sufficiency.md), [stochastic report channels](../stochastic-report-sufficiency.md), [stochastic composition](../stochastic-report-composition.md), [preference correction](../preference-correction.md), [cascades](../refinement-cascade.md) and [limits](../observation-limit.md) | 151 | 3 |
| `resolution` | [Observation resolution for a discounted return target](../ResolutionToReturn.lean) | 170 | 1 |
| `purchase` | [Joint margins](../joint-risk-margins.md) and [buying a second report](../selective-report.md) | 36 | 2 |
| `capacity` | [Batch limits](../capacity-report.md) and lotteries for [two](../mixture-report.md) or [many](../simplex-report.md) conditions | 89 | 3 |
| `robustness` | [Switching](../switch-report.md), [drift](../drift-report.md), [safe improvement](../safe-report.md), [fixed-report-marginal contamination](../safe-marginal-report.md), [asymmetric costs](../safe-asymmetric-report.md), [asymmetric marginal contamination](../safe-asymmetric-marginal-report.md) and [source uncertainty](../radius-report.md) | 225 | 7 |
| All groups | 80 Lean files | 685 | 28 |

The groups overlap. The union covers the 381 original declarations, 36
from the purchase group and 229 more from the report modules and
their check drivers. It also covers 13 from
[DecisionFrontier](../DecisionFrontier.lean) and 26 from
[ResolutionToReturn](../ResolutionToReturn.lean). The total includes 66
proofs inside check files. Two earlier imports, `BinaryObservation` and
`ObservationLoss`, compile as support. Their declarations stay outside
the count. The runner still validates the axiom reports emitted by
`ObservationLoss`.

For a short example, run `bash "$proofs" --group purchase --all`. Search
the [workbench](../research-workbench.html) for `fractional_budget`.
In the fair-bit example a revealing offer arrives one third of the time.
Accepting half those offers buys a report with probability 1/6 and
achieves error 5/12. The general budget certificate requires a policy
that attains the stated budget and is optimal at a nonnegative price.
The `purchase` and `design` groups share one numerical check. Selecting
both runs it once.

To check how a hard capacity limit affects the choice of reports, run
`bash "$proofs" --group capacity --all`. To check which changes to a
baseline still help under uncertainty, use `--group robustness --all`.
Both groups import the selective purchase proof. Add `--group purchase`
to include its worked examples and arithmetic checks in the same run.

## What gets checked

[Inventory selection](inventory.py) records group roots and shared check
drivers. The [source reader](lean_source.py) follows local imports in
dependency order and tracks the namespace, section and physical line of each
public theorem or lemma. It masks comments, including nested block comments,
and literals. This is a static reader for the supplement's conventions,
including one import or axiom request per line. Lean checks syntax, types and
proofs. Extend the reader and tests when introducing a new declaration form.

The [compiler](compiler.py) compares Lean and Lake versions against the repository
pin and checks the Mathlib revision and tracked working tree. It builds the
required `FepSketches` targets with Lake, then compiles the selected supplement
in a fresh temporary directory with `-DwarningAsError=true`. Set
`LEAN_NUM_THREADS` to override the default of two threads.

Each check driver must request exactly its assigned declarations. For example,
`--group resolution` imports `ObservationLimit` and `DiscountedControl` through
the proof. It does not import the examples inside their check drivers.
A second Lean file generated in the temporary directory imports the selected
drivers and asks for every audited declaration in their combined closure.
This catches dependencies whose usual drivers lie outside the selection.
The runner joins pretty-printer line wraps inside axiom lists, rejects missing,
extra, duplicate or malformed reports, and compares the two runs wherever both
report the same theorem. Allowed axioms are `propext`, `Classical.choice` and
`Quot.sound`. An axiom-free proof is valid.

## Static inventory

`--list` shows imports and programs. `--json` or `--list --json` emits
`fep-decision-inventory-v1` as UTF-8 JSON. Paths in this inventory are relative
to `specs/mathematical-foundations/`. Both commands inspect sources without
executing either suite. Neither command establishes a successful replay.

| Key | Contents |
| --- | --- |
| `groups` | Selected names in canonical order |
| `modules` | Topologically ordered records with `name`, `file`, `groups`, `imports`, `sha256`, expected `reports` and `role` (`support`, `proof` or `checks`). Imports include external Lake modules. |
| `theorems` | Fully qualified `name`, defining `module`, `file`, one-based `line` and every selected group that reaches the declaration |
| `numerical` | Program `file` and its selected `groups` |

## Recording and validating a run

```bash
proofs=specs/mathematical-foundations/verify_decision_policy.sh
receipt=output/decision-replay.json
bash "$proofs" --all --receipt "$receipt"
bash "$proofs" --all --verify-receipt "$receipt"
```

Repeat the original mode and group selection when verifying. The [receipt
reader](evidence.py) checks the selected scope, current source hashes, inventory
digest, result coverage and record checksum without rerunning the suites.
Use separate paths for concurrent runs. Give the writer a fresh path or a
previous decision replay receipt. It refuses an unrelated file or a symlink.

The [runner](runner.py) writes a `running` marker before source inspection.
A failed replay leaves `failed`, or `running` after an abrupt stop. A successful
run compares the inputs again and atomically publishes `passed`. Only a
matching `passed` record verifies. A subsequent edit to a bound input invalidates
the result, including edits to the replay implementation itself.

A `fep-decision-replay-v1` record binds the SHA-256 of the matching inventory JSON
and a map of repository-relative paths to source hashes. Lean runs include
the pins, transitive local `FepSketches` sources, tool identities and an axiom
list per declaration. Numerical runs include the chosen programs, solver inputs
when selected, zero exit statuses and hashes of combined child output.
The checksum detects changes to an unsigned local record. Anyone able to edit
the record can recompute it. Reproduce a claim from trusted sources by running
the checks. This supplement covers the stated Lean propositions and selected
numerical examples only. The repository's native verification and publication
gates remain separate.

## Maintaining the runner

```bash
python3 -IB specs/mathematical-foundations/replay/test_replay.py -v
```

The offline tests use disposable sources, actual Python subprocesses and the
repository inventory. They check the historical name set, source positions,
focused import order, deceptive comments and strings, report coverage, pin
mismatches, interrupted or failed reruns, input changes and receipt integrity.
When adding a group, register its drivers and numerical programs in
[inventory.py](inventory.py). Update the test roster and document any additional
input files read by a new program. Bind those files in [evidence.py](evidence.py).
