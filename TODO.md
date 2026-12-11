# fep_formal — canonical backlog

Rescoped on 2026-10-06. Only open work belongs here; completed delivery and
dated acceptance belong in [CHANGELOG.md](CHANGELOG.md) and retained history.
Each linked GitHub Issue contains its owner, detailed scope, dependencies,
positive acceptance, failure controls and claim boundary. Size means
implementation scope, not a version or schedule promise.

The [current assessment](ISA.md#current-assessment) owns the accepted
software/proof-component checkpoint and exact-source evidence;
[CHANGELOG.md](CHANGELOG.md) owns completed delivery and acceptance history.
The [complete issue review](specs/comprehensive-next-steps/open-issue-review-20261016.md)
retains scope-specific evidence and remaining acceptance. Rows below remain
open until their exact scope is accepted; software delivery supplies no
production-capture, primary scientific or optional-provider acceptance.

The table below is the estate's canonical six-column grammar. Every row is one
linked Issue, and the repo's own closure rule makes the Issue state the probe:
an item leaves this backlog only after its exact-current-source acceptance is
retained, which is when the Issue closes. The Issue body remains the full scope;
size and predecessors are carried in the columns below.

| ID | Outcome | Acceptance probe | Dependencies | Priority | Evidence source |
| --- | --- | --- | --- | --- | --- |
| DEP-1 | Adopt a released `pytest-xdist` version that restores `--dist loadgroup` with pytest 9.2, then lift the lock and Dependabot hold together. | The grouped dependency update passes `gate.sh remainder` without hand edits to the lock. | Upstream `pytest-xdist` release | P2 | [Issue #282](https://github.com/ActiveInferenceInstitute/fep_formal/issues/282) · [Upstream release tracker](https://github.com/pytest-dev/pytest-xdist/issues/1407) |
| FORM-S16 | Qualify exact likelihood factor-axis order and resolve the remaining factorized conformance design questions. | Native Lean accepts the valid order, rejects duplicate and missing factors, and passes fresh W2 source custody. | Choice of ontology terms, absent habits, log preferences and partial likelihood representation | P2 | [Issue #283](https://github.com/ActiveInferenceInstitute/fep_formal/issues/283) · [Merged factorized implementation](https://github.com/ActiveInferenceInstitute/fep_formal/pull/284) |
| REL-2.2 | Qualify and publish FEP Formal 2.2.0 from exact `main`. | Retain exact-source wheel and sdist pairs, the native manuscript and offline companion, all required platform evidence, and verified tag and release asset digests. | Patched build floor, source-bound custody and the required release matrix | P1 | [Issue #308](https://github.com/ActiveInferenceInstitute/fep_formal/issues/308) · [Release procedure](docs/release.md) |
| MATH | Track the five pure mathematics workstreams and their exact proof boundaries. | Reconcile all child decisions and link accepted proofs, counterexamples and retained evidence. | Child issues listed in the roadmap | P1 | [Issue #338](https://github.com/ActiveInferenceInstitute/fep_formal/issues/338) |
| FEP-1 | Derive the EFE identity with only predictive support in the preference law. | Check sparse equality, nonnegativity, zero characterization and native infinity. | Independent | P1 | [Issue #318](https://github.com/ActiveInferenceInstitute/fep_formal/issues/318) |
| FEP-2 | Relate cumulative Bayesian EFE to the joint information in an adaptive transcript. | Show the transcript identity and the exact repeated-bit overcount. | FEP-1 | P1 | [Issue #319](https://github.com/ActiveInferenceInstitute/fep_formal/issues/319) |
| ENT-1 | Recover exactly the information lost under a finite channel. | Prove the posterior KL gap, recovery bound and equivalences with unused outputs. | Independent | P1 | [Issue #317](https://github.com/ActiveInferenceInstitute/fep_formal/issues/317) |
| ENT-2 | Derive the unique affine information projection and its Gibbs multipliers on feasible support. | Construct the optimizer from feasibility and prove the exact KL split on its face. | Independent | P1 | [Issue #320](https://github.com/ActiveInferenceInstitute/fep_formal/issues/320) |
| ENT-3 | Represent native extended KL by bounded measurable tests. | Prove the supremum for finite, singular and infinite absolutely continuous cases. | Independent | P2 | [Issue #321](https://github.com/ActiveInferenceInstitute/fep_formal/issues/321) |
| GEO-1 | Derive the Fisher metric and its inverse for all interior categorical laws. | Recover the existing two-atom example and a nonuniform three-atom lowering map. | Independent | P1 | [Issue #322](https://github.com/ActiveInferenceInstitute/fep_formal/issues/322) |
| GEO-2 | Classify continuous simplex metrics invariant under sufficient refinements. | Prove a single positive Fisher scale across dimensions, from rational splits to real laws. | GEO-1 | P2 | [Issue #323](https://github.com/ActiveInferenceInstitute/fep_formal/issues/323) |
| GEO-3 | Connect local Fisher equality, global KL equality and one reverse kernel. | Prove the equivalences for scalar exponential families and refute them for general smooth curves. | ENT-1 | P1 | [Issue #324](https://github.com/ActiveInferenceInstitute/fep_formal/issues/324) |
| PATH-1 | Factor a weighted finite path law by backward messages for all finite horizons. | Prove equality of whole path laws and fallback independence at every depth. | Independent | P1 | [Issue #325](https://github.com/ActiveInferenceInstitute/fep_formal/issues/325) |
| PATH-2 | Derive desirability, the optimal controller and the exact path objective gap. | Prove the fixed-initial optimum over all supported path laws and exhibit global-tilt failure. | PATH-1 | P1 | [Issue #326](https://github.com/ActiveInferenceInstitute/fep_formal/issues/326) |
| PATH-3 | Lift the optimal endpoint coupling to the unique minimizing path law. | Derive the static and dynamic minima, common bridge conditionals and Markov optimizer. | ENT-1, ENT-2, PATH-1 | P1 | [Issue #327](https://github.com/ActiveInferenceInstitute/fep_formal/issues/327) |
| PATH-4 | Prove convergence of finite Sinkhorn iterates and their conditional path lifts. | Show vanishing marginal defects and convergence of both parity subsequences to the same law. | PATH-3 | P2 | [Issue #328](https://github.com/ActiveInferenceInstitute/fep_formal/issues/328) |
| DYN-1 | Relate a finite generator to support and balance of all its exponential slices. | Prove both balance equivalences and positive-time reachability including a directed cycle. | Independent | P1 | [Issue #329](https://github.com/ActiveInferenceInstitute/fep_formal/issues/329) |
| DYN-2 | Differentiate relative entropy along a finite nonreversible Markov semigroup. | Prove dissipation and the strictness criterion including reducible and boundary laws. | DYN-1 | P1 | [Issue #330](https://github.com/ActiveInferenceInstitute/fep_formal/issues/330) |
| DYN-3 | Separate the KL drop from the contribution of broken detailed balance. | Prove the path decomposition and strict positive checks off stationarity and at stationarity. | Independent | P1 | [Issue #331](https://github.com/ActiveInferenceInstitute/fep_formal/issues/331) |
| DYN-4 | Pass from positive transition slices to a finite or divergent entropy-production rate. | Prove the support dichotomy and fixed-duration stationary grid limit. | DYN-1, DYN-2, DYN-3 | P2 | [Issue #332](https://github.com/ActiveInferenceInstitute/fep_formal/issues/332) |
| EXP-1 | Compose certified simulation upper bounds and prove the deficiency triangle inequality. | Replay a rectangular chain, strict slack and a counterexample to combining lower bounds. | Independent | P1 | [Issue #333](https://github.com/ActiveInferenceInstitute/fep_formal/issues/333) |
| EXP-2 | Construct a real dual reward attaining the optimal simulation error. | Prove the minimax identity and recover the 3/8 rectangular certificate and zero case. | Independent | P1 | [Issue #334](https://github.com/ActiveInferenceInstitute/fep_formal/issues/334) |
| EXP-3 | Derive the quantitative Blackwell comparison theorem for finite experiments. | Exhibit an attaining prior and loss and prove the all-decision-problems equivalence. | EXP-2 | P1 | [Issue #335](https://github.com/ActiveInferenceInstitute/fep_formal/issues/335) |
| EXP-4 | Optimize adaptive purchases over finite menus and prove the geometry of the value function. | Recover the fixed schedule and prove the 3/16 adaptive versus 5/16 preselected optimum. | Independent | P1 | [Issue #336](https://github.com/ActiveInferenceInstitute/fep_formal/issues/336) |
| EXP-5 | Characterize simulation by posterior convex order under a single full-support prior. | Prove both implications, a coupling construction and the equal-information counterexample. | EXP-3 | P2 | [Issue #337](https://github.com/ActiveInferenceInstitute/fep_formal/issues/337) |

The [mathematical work packages](specs/mathematical-foundations/README.md)
describe the first lemma and boundary case for each proposed proof. Start
with FEP-1 for sparse observations, ENT-1 for information recovery or PATH-1
for path laws. The [roadmap](https://github.com/ActiveInferenceInstitute/fep_formal/issues/338)
connects the issues through their prerequisites.

The current `pytest` and `pytest-xdist` lock and the Dependabot ignore rule
keep the supported grouping behavior while the upstream fix awaits a release.
The factorized payload, lawful joint implication, bound conformance predicate,
and Boolean exemplar landed in PR #284. Its native evidence records the
scope compiled for that change. Issue #283 tracks the remaining conformance
checks and design questions. [Native evidence](https://github.com/ActiveInferenceInstitute/fep_formal/pull/284#issuecomment-7259407138)

Issue #97 (FORM-S14) closed as completed. Issues #50, #55, #56 and #57
closed as not planned because their scope predates `v2.1.0`. The same scope
decision applies to issues #59, #66, #67, #70, #71, #72, #100 and #102. Issue #244
(CUSTODY-GNN-1) closed as completed with the 2026-11-16 pair-wide GNN source
re-freeze recorded in [CHANGELOG.md](CHANGELOG.md). A future item re-enters as
a new linked Issue and row.

## Release gate

The [release procedure](docs/release.md) requires one version and date across
the version-bearing files, a dated changelog section, and a successful hosted
`ci.yml` run on the exact `main` commit. The checker verifies the original
Linux, macOS and Windows installed-wheel matrix on the four supported CPython
versions. FEP Formal 2.1.0 is published. The 2.2.0 source is prepared and its
release qualification is tracked in [issue #308](https://github.com/ActiveInferenceInstitute/fep_formal/issues/308).

GitHub reports that `ci.yml` is disabled manually. An earlier hosted run at
`0cf22ab` stopped at the organization billing lock. Issue #308 describes a
runner-independent proposal with all 12 platform cells, the native and render
evidence, and exact-source attestation. The authored release checker still
requires hosted evidence. [Historical hosted run](https://github.com/ActiveInferenceInstitute/fep_formal/actions/runs/43258439685)

## Retired production-capture dependencies

The original #52/#53 contracts remain historical evidence, not satisfied
predecessors. Their retirement does not supply a package or scientific receipt.
Issue #54 closed its bounded exact-source software gate at accepted main
`e8cea5b87857df94038a104fdb72459efdb783a6` ([attempt 2](https://github.com/ActiveInferenceInstitute/fep_formal/actions/runs/39877928982/attempts/2)); later source changes require fresh qualification.
Issues #68/#75 closed their bounded primary-alignment and all-168 review/ranking
scopes without promoting dispositions or implementing every roadmap proof.
Issues #55–#57 keep current
export, three proof-role reviews, the frozen sole-primary and outcome/archive
requirements. #59 keeps its independent nine-criterion audit and must report
retired criteria honestly. #66/#67 retain actual custody, containment and
fresh/resumed capture acceptance; they cannot inherit a successful capture
from the retirement. Before activating one of these dependent lanes, review
its prospective source/package prerequisite explicitly. No original freeze,
seed, failed capture or historical receipt is changed by this scope decision.
Issues #55–#57, #59, #66 and #67 closed on 2026-11-16 as not planned; their
requirements are unaccepted, not satisfied, and reopening one is a new Issue.

## Upcoming minor, medium and major scopes

The [maintained research scopes](docs/design/fep-research-program/next-improvements.md)
retain the eleven existing detailed proposals; the additional bounded issues
cover configuration, accessibility, catalog review and general finite duality.
Use the [work-package contract](docs/design/fep-research-program/research-contract.md)
before activating an implementation. Demonstrate a concrete gap first for
configuration and visualization work. New owners require a coordinated source
roster refresh; new topics are not implicitly reserved by this plan.

### Finite decision theory follow-up scopes

The [count-table API](docs/reference/python/methods.md#value-of-information-under-a-loss-matrix)
and [finite decision theory slice](specs/finite-map-information/README.md)
supply starting points for [Issue #333](https://github.com/ActiveInferenceInstitute/fep_formal/issues/333)
and [Issue #336](https://github.com/ActiveInferenceInstitute/fep_formal/issues/336).
Select a reviewer for each before starting its implementation.

| Proposed work | Starting point | Closure probe |
| --- | --- | --- |
| Compose certified approximate simulations. | The [interval certificate](specs/finite-map-information/README.md#what-can-a-stopped-search-certify) bounds one source-to-target comparison. | Prove that composing supplied postprocessors bounds the end-to-end worst-row error by the sum of their upper bounds, capped at one. Replay a three-channel example with strict slack and exhibit why lower bounds need separate witnesses. |
| Choose between differently priced sensors after each history. | The [paid-reading policy](specs/finite-map-information/PaidReading.lean) optimizes stop or buy along a prescribed offer sequence. | Permit a finite menu at each history, prove attainment for the resulting Bellman recursion, and verify an example where the updated posterior changes which instrument to buy. |

## Local maintenance findings (2026-11-11)

Found during the documentation completion pass and the 2026-11-12 backlog
review. These are local follow-ups, not release blockers, and are not yet linked
to a GitHub Issue; file one when the owner wants the work scheduled.

- **Ruff findings under the declared floor — resolved 2026-11-12.** `#254`
  (`cf20b97`) moved the lock's `ruff` from 0.16.1 to 0.17.3, and the gate's own
  lint commands now pass under it: `ruff check .` prints `All checks passed!` and
  `ruff format --check src tests scripts docs specs/openai-math-methods
  specs/cascadia-experiments specs/gnn-runner-execution
  specs/publication-browser-acceptance specs/identity-cutover` prints `581 files
  already formatted`. The dev extra still declares only `ruff>=0.15.0`, so the
  lock, not the floor, decides which default rule set runs. One residue: a
  whole-tree `ruff format --check .` still lists
  `specs/ci-velocity-local-cache/lean_cache.py`,
  `specs/gnn-bridge-p3-certificates/certify.py`,
  `specs/gnn-bridge-w1-bridge-operations/bridge_status.py` and
  `specs/h3-reference-study/bundle_study.py`, all outside the arm's directory
  list; widening that list would turn the arm red.
- **Coverage-table mapping corrected.** The [original requirement
  coverage](#original-requirement-coverage-and-closure) table now separates
  historical dependencies, accepted scope, and remaining owners/evidence.
  Retired CUR-03 / C02 and CUR-05 / C03 are not successful acceptance.
  Correcting this mapping does not accept any of the nine original criteria;
  their exact-current-source closure rule remains unchanged.
- **Sidecar provenance release.** `.aii/config.yaml` now records
  `provenance.current_release: v2.1.0`, matching the published 2.1.0 software
  release. The sidecar declares no `provenance.releases_manifest` because the
  repository commits no release-manifest file; add one only if the sidecar
  validator requires it.

## Original requirement coverage and closure

The owner rows this table names (CUR-08, CUR-09, CUR-10, CUR-14 and the
software/release owners) no longer have open Issues: they closed on 2026-11-16
as not planned, not as accepted. None of the nine original criteria is accepted
by that closure; each remains unmet or historical exactly as stated below until
a new Issue retains its exact-current-source evidence.

| Original criterion | Historical dependency / accepted scope | Remaining owner and exact closure evidence |
| --- | --- | --- |
| 1 — truthful static status | CUR-06 / C04 is historical provenance, not an open gate. | CUR-14 / C06 consumes current installed process, byte and mtime evidence; retain inspection-versus-execution boundaries. |
| 2 — actual package support | CUR-06 / C04 and CUR-07 / C05 retain their accepted source epochs. Historical five-local-runtime and 15-cell receipts do not certify the current matrix. | Current software/distribution owner: packaging floor >=3.11; fresh installed CPython 3.11–3.14 on Ubuntu, macOS and Windows (12 cells), exact wheel/sdist/resource membership and console behavior. CUR-14 audits the retained current-source evidence. |
| 3 — docs and accepted render | Closed CUR-07 / C05 is historical accepted scope, not an open gate. | Current documentation/render/release owner: exact-source PDF/render receipt, font and renderer identities, source/artifact manifests and applicable hosted acceptance; CUR-14 audits the evidence. |
| 4 — strict capture/archive parity | CUR-03 / C02 and CUR-05 / C03 were retired, not successfully accepted. Preserve frozen membership and failed/historical evidence. | Owner decision and evidence gap: retain the original criterion as unmet, or explicitly approve a prospective replacement and its acceptance owner. Ordinary package release and issue closure do not satisfy this criterion. CUR-14 records the resulting disposition. |
| 5 — information identity/coarsening | Historical CUR-07 / C05 evidence remains scoped to its source epoch; accepted mathematics is not reopened. | CUR-14 / C06: exact FORM-1 semantic statements, native consumers and axiom witnesses at final source, without broader scientific promotion. |
| 6 — relative-support/native information | Historical CUR-07 / C05 evidence remains provenance. | CUR-14 / C06: exact FORM-2 relative-support/native witnesses and current source identity; retain singular and support conventions. |
| 7 — genuine finite rate-distortion | Historical CUR-07 / C05 evidence and completed finite results retain their bounded scope. | CUR-14 / C06: exact FORM-3 witnesses, distinguishing feasibility, value equality, attainment and weak-dual claims rather than treating them as interchangeable. |
| 8 — frozen H3 full chain | Preserve the original freeze, carriers, protocol and unopened primary. | H00 epoch decision then CUR-08 / H01 export and distinct proof-role reviews -> CUR-09 / H02 exact-runtime inputs-only admission and one primary with all 42 arrays -> CUR-10 / H03 outcome reviews, archive parity and installed reproduction. |
| 9 — all checks/source/remote evidence | Historical CUR-07 / C05 acceptance is not current-source or remote acceptance. | CUR-14 / C06 plus the current software/release owner: exact-source checks, custody and actual required hosted acceptance. Retain the documented billing blockage until observed resolved; local success is not a substitute. |

An item leaves this backlog and its Issue closes only after its own
exact-current-source acceptance is retained and recorded in changelog/release
notes or accepted history. Missing, historical, partial or indirect evidence
keeps it open. Scientific null/rejection/no-go outcomes remain evidence under
their protocol; they do not authorize retries, changed gates or unsupported
success claims. Source-only approval, installation, local runtime, hosted
acceptance and live publication are separate states. Never close a broad
requirement on a subset.
