# Release procedure

A versioned release is a tagged, hosted-CI-green `main` commit with one
consistent version. The gate is short on purpose: it checks what a release
actually ships, and it is fully checked by
[`docs/release_check.py`](../release_check.py).

## Release gate

| Requirement | Checked by |
| --- | --- |
| One version across `pyproject.toml`, `compat/fep-lean/pyproject.toml` (including its dependency/extras), `src/fep_formal/__init__.py`, `CITATION.cff`, `docs/manuscript/config.yaml`, `config/settings.yaml`, `.aii/config.yaml`, `uv.lock` and the release-bundle constants | `release_check.py` |
| The build requirements in both distribution manifests include `setuptools>=84.1.0` as specified by the release bundle | `release_check.py` |
| One release date across `CITATION.cff`, `docs/manuscript/config.yaml`, `.aii/config.yaml` and the release-bundle constants | `release_check.py` |
| A `## X.Y.Z — YYYY-MM-DD — title` section in `CHANGELOG.md` | `release_check.py` |
| The InstituteOS `provenance.current_release` matches the independently verified published tag | `release_check.py --published-tag vX.Y.Z` |
| Clean working tree; `HEAD` matches the live `refs/heads/main` advertised by `origin` and the canonical `ActiveInferenceInstitute/fep_formal` GitHub `refs/heads/main` commit. | `release_check.py --hosted` |
| The newest hosted `ci.yml` run triggered by a `main` push on that exact commit completed successfully. Its latest attempt has exactly one successful `python`, `static`, `lean`, `render-deps` and `render` job and exactly one successful `distribution` job per workflow cell. Each required step must be present once and successful, including both installed test suites in each distribution job. After job validation, the successful run and attempt, clean checkout and both live `main` refs must still agree. | `release_check.py --hosted` |

## Prepared 2.6.0 release

The version-gated files, manuscript title page, and InstituteOS sidecar carry
the 2.6.0 identity dated 2026-12-27. The manuscript is a preview without a DOI;
the published 2.2.0 scholarly record and its verification remain unchanged.
This release adds the [finite stochastic report-channel composition, tower
property, deterministic no-rescue, and additive discrepancy
bounds](../../specs/mathematical-foundations/stochastic-report-composition.md)
and its replay coverage, extending the 2.5.0 finite stochastic channel
characterization. The [v2.6.0 software release](https://github.com/ActiveInferenceInstitute/fep_formal/releases/tag/v2.6.0)
was published on 2026-12-28 from `c2af660bcfb8f92966c7e985ae95a96df45c8539`.
The result is a finite integer-scaled characterization. Independent review,
a software DOI and a scholarly deposit each require separate evidence.

## Prepared 2.5.0 release

The version-gated files, manuscript title page, and InstituteOS sidecar carry
the 2.5.0 identity dated 2026-12-27. The manuscript is a preview without a DOI;
the published 2.2.0 scholarly record and its verification remain unchanged.
This release adds the [finite stochastic report-channel sufficiency and
stability theorem](../../specs/mathematical-foundations/stochastic-report-sufficiency.md)
and its replay coverage, extending the deterministic 2.4.0 finite report
sufficiency characterization. The result is a finite integer-scaled
characterization; independent review, a published 2.5.0 tag, software DOI, and
scholarly deposit require separate owner-approved publication evidence after the
hosted release gate.

## Prepared 2.4.0 release

The version-gated files, manuscript title page, and InstituteOS sidecar carry
the 2.4.0 identity dated 2026-12-26. The manuscript is a preview without a DOI;
the published 2.2.0 scholarly record and its verification remain unchanged.
This release adds the [finite-fibre characterization of exact report-score
preservation](../../specs/mathematical-foundations/report-sufficiency.md) and
upstream replay coverage for the report-sufficiency module. The result is a
finite exact characterization; independent review, a published 2.4.0 tag,
software DOI, and scholarly deposit require separate owner-approved publication
evidence after the hosted release gate.

## Prepared 2.3.0 release

The version-gated files, manuscript title page, and InstituteOS sidecar carry
the 2.3.0 identity dated 2026-12-26. The manuscript is a preview without a DOI;
the published 2.2.0 scholarly record and its verification remain unchanged.
This release adds the finite lossless report-selection bridge and its replay
coverage. A published 2.3.0 tag, software DOI, and scholarly deposit require
separate owner-approved publication evidence after the hosted release gate.

## Prepared 2.2.0 pair release

Keep `meta.updated` fixed across documentation edits. The release checker
and the archive identity check both compare it with the prepared release
date. A later change to this field requires a coordinated release update.

At the 2.2.0 checkpoint the version-gated files, manuscript title page and
InstituteOS sidecar carried the identity dated 2026-12-01.
The sidecar's `provenance.current_release` then pointed to
[published FEP_Formal 2.2.0](https://github.com/ActiveInferenceInstitute/fep_formal/releases/tag/v2.2.0),
released on 2026-12-24 from source `1a4f47f3deec6cbd653a2a8e6e03dd3bfefbc2fb`.
Its software archive is [10.5281/zenodo.25609060](https://doi.org/10.5281/zenodo.25609060).
The scholarly deposit in Step 8 was published on 2026-12-24 as
[10.5281/zenodo.25614386](https://doi.org/10.5281/zenodo.25614386).

The initial preparation recorded GNN 5.4.1 checkpoint
`3f507ea140987e07da39f7b25aef9d3d29d8423f`. The
[published GNN 5.4.1 reciprocal pin](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/blob/1b21e17a2f0b70857d8dfbdd65ee5fe7f015ae91/.github/fep-lean-pair.json)
records the FEP source for that release.

[FEP #307](https://github.com/ActiveInferenceInstitute/fep_formal/pull/307)
qualified the merged FEP source against the frozen
[GNN 6.0.0 source and manuscript checkpoint](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/commit/034c41ba4347bda17a7908d5b7870559f9ce6772).
That review applies only to its recorded pair. GNN's versioned distribution
has its own release checks and names the accepted FEP source in its reciprocal
pin.

The [stored W2 source pin](../../specs/gnn-bridge-w2-source-custody/source-pin.json)
owns both commit references and both owner inventories. See the
[2.6.0 snapshot](../design/gnn-bridge/README.md#source-pin-and-conformance-job)
for the change in FEP ownership. Matching the live source bytes requires
the [W2 custody checks](../../specs/gnn-bridge-w2-source-custody/README.md#decisions).
Before treating a release candidate as a qualified pair, require matching W2
custody for the exact selected sources, officially adopted Q7 projections,
and a fresh native Q7 receipt compiled and independently verified against that
same pair. Neither the stored pin nor a Q7 qualification substitutes for the
release's separate hosted gate.

The [Q7 rewritten history renewal](../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#rewritten-history-renewal-2026-12-25)
records hosted Lean run 51875888436 for the earlier pair with FEP
`0e32b259fee25c537d9a9d9d49ad995cee2163a8`. Its qualification does not
extend to the later W2 owner inventory. The
[manuscript citation renewal](../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#manuscript-citation-renewal-2026-12-24)
and the
[release candidate source renewal](../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#release-candidate-source-renewal-2026-12-23)
record earlier pairs, and the earlier
[Q7 GNN dependency review](../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#gnn-dependency-review)
records the projection checks for its predecessor pair.
The [Q7 manuscript identity review](../../specs/gnn-bridge-q7-continuous-ou-proof/README.md#manuscript-identity-review)
records local compilation and axiom checks for the earlier FEP
`2ba462405ad5d7c973a5578a09c3952ac3561f36` / GNN
`aaf21d3273f60a667bf3f11fd14bc461f253823a` pair. That review does not
qualify the pair in the stored W2 pin, certify JAX execution, or establish
publication.
The [earlier dependency receipt](../../specs/gnn-bridge-q7-continuous-ou-proof/native_receipt_20261213_fep37c0742_gnn325dc92.json),
the [verifier receipt](../../specs/gnn-bridge-q7-continuous-ou-proof/native_receipt_20261213_fepa2e373b_gnn6afbe61.json),
the [earlier December 13 receipt](../../specs/gnn-bridge-q7-continuous-ou-proof/native_receipt_20261213_fepfab3336_gnn6afbe61.json)
and [December 12 receipt](../../specs/gnn-bridge-q7-continuous-ou-proof/native_receipt_20261212_fep68cf757_gnnaaa1976.json)
remain evidence for their original source pairs. Keep versioned releases and
their source manifests tied to their own revisions.

## Manuscript edition checks

The software version, its citation and the paper have separate owners.

| Record | Identity for this source |
| --- | --- |
| Software | The top-level fields of [CITATION.cff](../../CITATION.cff) identify the prepared version and the [software concept](https://doi.org/10.5281/zenodo.23196891). |
| Current preview | [config.yaml](../manuscript/config.yaml) declares version 2.6.0 dated 2026-12-27 and `publication.status: preview`. The cover and front matter omit a DOI. |
| Published paper | The preferred citation pairs the final 2.2.0 edition with its [verified scholarly record](../fep_2_2_0_manuscript_archive.json) and DOI [10.5281/zenodo.25614386](https://doi.org/10.5281/zenodo.25614386), a version of the [scholarly concept](https://doi.org/10.5281/zenodo.19699233). |

The PDF and offline companion attached to the `v2.2.0` GitHub release are the
earlier preview. The release keeps those bytes. The scholarly deposit holds the
final edition, rendered from the later commit that sets the DOI, together with
the unchanged distributions and source archive of the tag.

`FINAL_MANUSCRIPT_VERSION` and `FINAL_MANUSCRIPT_DOI` in
[publication_metadata.py](../../src/fep_formal/output/publication_metadata.py)
fix the only pair a final edition may declare. The version bump returns the
manuscript to a preview without a DOI.

When preparing a preview, keep `doi`, `doi_status` and `reserved_doi` out of
the render configuration. The pinned template can print both a linked
identifier and plain status text on the cover. The version bump updates
the subtitle and PDF subject while preserving the published citation.
Validate the [render](../../scripts/README.md#local-render-runbook) from a
clean commit. Check the title page, PDF properties, HTML heading and
description. Extract the companion and verify its PDF digest, source
links and preview label. Retain the commit and checksums with the review.

An actual reservation requires a separate reviewed change. Confirm the
new scholarly record, parent concept and exact edition with the owner
before introducing a reservation field or changing the preview checks.
Keep a reserved identifier distinct from a resolvable public citation.
After an authorized deposit, verify the edition, archived file hashes
and DOI resolution before updating the preferred citation. Create a new
verification record for that edition and preserve the historical records.
A local preview grants no tag, release or deposit approval.

## Published coordinated 2.1.0 checkpoint

At 2.1.0 the InstituteOS sidecar (`.aii/config.yaml`) recorded the same release
identity the manuscript rendered: `provenance.current_release: v2.1.0`,
`meta.updated: 2026-10-24`, and concept DOI `10.5281/zenodo.19699233`
(`provenance.citation.doi` in the sidecar, and the scholarly concept in
[`CITATION.cff`](../../CITATION.cff) and [the manuscript](../manuscript/config.yaml)).
The release gate checks the version and date across the sidecar, citation and
manuscript files; the concept DOI names the scholarly corpus, not a version
record.
Unlike the generic sidecar edit-date guidance, this repository keeps `meta.updated`
at the release date even for metadata-only edits; `_license_metadata_errors` in
`src/fep_formal/output/release_bundle/_identity.py` enforces that identity.

[FEP_Formal 2.1.0](https://github.com/ActiveInferenceInstitute/fep_formal/releases/tag/v2.1.0)
and [GNN 5.0.1](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/releases/tag/v5.0.1)
are published; [GEO-INFER 0.4.0](https://github.com/ActiveInferenceInstitute/GEO_INFER/releases/tag/v0.4.0)
links those exact releases. FEP's accepted source remains
`96bf714d91c088e79b9dea54af0f9151f70de64f`, tree
`15af656a15fc86b6d89804277ea030502a4f9168`, annotated tag object
`6bc61ffa58428190055245781328820c7c86abac`.

A later joint candidate still requires current-source bridge/Q7 refresh,
fresh native qualification for its actual source pair, GNN's final companion
pin and repository gates. Numerical audits, source custody and native proof
retain separate scopes. Do not relabel a published receipt for a later source;
preserve historical DOI, tag and artifact identities.

## What does not block a release

Research and evidence lanes stay in [`TODO.md`](../../TODO.md) with their own
acceptance probes. They are reported honestly in release notes, never claimed:

- the frozen H3 study (export, single primary run, outcome reviews);
- full seven-stage publication capture and two-archive parity;
- additional runtime investigations and read-only status controls beyond the
  required installed-wheel matrix;
- Q7 generated-runner execution and GNN bridge research beyond the
  prepared pair's source-custody and static Q7 qualification;
- optional provider (Hermes/OpenGauss) runs;
- the nine-criterion closure audit.

A release changes no scientific claim. Unrun lanes stay described as unrun.

## Independent distribution observations

Use [`docs/distribution_matrix.py`](../distribution_matrix.py) on independent
runners to observe installed-package compatibility for the exact candidate
source. On each runner, start from a clean checkout at that full commit SHA.
The collector compares every tracked file's raw bytes with the commit and
checks the executable bit on platforms that support it. Use a checkout
without transforming filters or line-ending conversion (for example, clone
with `--config core.autocrlf=false`); CRLF substitution is rejected even when
Git reports a clean checkout.
Run one collection per operating system and Python minor in the
[hosted distribution matrix](../../.github/workflows/ci.yml), which covers
CPython 3.11--3.15. For example, on Ubuntu for Python 3.15:

```bash
python docs/distribution_matrix.py collect --root CLEAN_CHECKOUT --python 3.15 --output CELLS_DIR/ubuntu-py315
```

Choose a new output directory for each cell. Its parent must already exist,
and neither it nor the review's cell directory may be inside the source
checkout, even through a symlinked ancestor or case alias. The collector
runs both existing installed test suites, the package distribution
tests and the portable mathematical methods tests. Keep the cell record and
raw test evidence together. Both suite transcripts and JUnit reports carry
a binding to the collection ID, source commit and tree, observed host,
target Python, and suite. The installed-wheel probe in each suite reports its
own Python implementation, patch version, platform, machine, and full build
string. Review requires the same CPython identity from both probes and checks
that their platform and machine match the observed host. Matching patch
versions alone are not enough; the parent validator and the two temporary
environment paths are not target identities. Transfer each cell directory
unchanged as a unique immediate child of `CELLS_DIR` for review; do not merge
evidence from different runs into one cell or nest cells under another
directory. Collect fresh evidence if an older cell lacks these bindings or
complete runtime records. From a clean checkout of the same candidate,
review the collected set:

```bash
python docs/distribution_matrix.py review --root CLEAN_CHECKOUT --cells CELLS_DIR
```

An unusable checkout root or evidence path, including a symlink loop, returns
an `invalid` JSON result. The review report lists missing cells and returns
nonzero for an incomplete matrix. Missing means unobserved, not passed: collect those exact
cells for the same source before claiming full coverage. Reject duplicates,
mixed source SHAs, platform or interpreter mismatches, and invalid or altered
evidence. For each cell, review the source identity, OS and target
interpreter, both test results and the sealed logs and test reports. Both
suites must exercise the installed environment on that interpreter and pass
without skips. Review the underlying evidence, not just the aggregate result.

A complete report checks consistency of supplied local evidence. The bindings
and digests detect mismatched artifacts, not fabrication. They do not
authenticate the runner or prove that the recorded commands actually ran.
Independently establish who controlled each runner, how the checkout and
environment were identified, and how the raw outputs were obtained and
transferred, through direct observation or an evidence channel approved by
the repository owner. The report does not establish that uploaded bytes were
tested, replace the hosted gate or owner approval, or grant release authority.

## Steps

1. Bump with
   `uv run python docs/release_check.py --bump X.Y.Z --date YYYY-MM-DD`. It
   rewrites the version and date in every file listed above plus the
   InstituteOS sidecar description and `meta.updated`. Keep the citation
   abstract version-neutral. Leave `provenance.current_release` at the
   independently verified last published tag throughout preparation.
   Then add the dated `CHANGELOG.md` section
   and run the printed `uv lock` (the bump never touches `uv.lock` or the
   changelog).
2. `uv run python docs/release_check.py` — fix every reported mismatch.
3. Run the local suite and audits (see [development](../development/development.md)), commit
   and push to `main`.
4. Wait for the `main` push CI on that commit. Record the full `HEAD` SHA,
   then run:

   ```bash
   uv run python docs/release_check.py --hosted --json --notes output/release-notes.md
   ```

   The gate compares `HEAD` with the live `origin` and canonical GitHub
   `refs/heads/main`, not a local tracking ref. A pull request or manual run
   on that commit does not substitute for the push run. If qualifying a
   candidate after a CI rerun, rerun all jobs: if attempt 2 is the latest,
   all required jobs must be bound to that run, attempt 2 and the exact
   head SHA. Attempt 1 cannot supply missing jobs. The gate looks up the
   newest push run again after validating its jobs and refuses a changed or
   no-longer-successful run or attempt or a changed checkout or live `main`
   ref. If hosted evidence is unavailable, the release gate has not passed.

   Require a successful exit and save the JSON report and generated notes.
   Record `hosted.sha`, `hosted.run_id`, and `hosted.run_attempt` together
   as the verified hosted evidence. Confirm `hosted.sha` equals the full
   SHA recorded before the gate and the unchanged `HEAD` after it. Use
   this saved source SHA for the build and tag; do not derive it from
   `main` or `HEAD` later.
5. Build both distributions from a clean checkout of that saved source SHA
   into an empty `dist/` directory. The canonical wheel owns the implementation,
   import adapter and both commands; the deprecated compatibility wheel owns
   metadata only. The version gate checks their versions and exact
   dependency/extras pins together.

   ```bash
   uv build
   (cd compat/fep-lean && uv build --out-dir ../../dist)
   ```

   The [reproducible builds guide](../development/reproducible-builds.md)
   documents the deterministic sdist backend, local clean-export verification
   of both wheel/sdist pairs, and their scope limits. Reproducible local bytes
   do not replace the hosted gate or owner approval.

   Record the exact upload inventory as a mapping from unique asset filenames
   to their SHA-256 digests, including any assets beyond the distributions.
   A passing installed-wheel test on the same source does not identify these
   particular build bytes.
6. Only the repository owner may manually tag and publish the release. Before
   creating even the local annotated tag, the owner must approve the exact
   version and release title, the saved `hosted.sha`, `hosted.run_id`, and
   `hosted.run_attempt`, the exact release notes bytes and their SHA-256
   digest, and the complete asset filename-to-SHA-256 inventory. Retain the
   approval record separately from the working files.

   Immediately before creating the annotated tag **and again immediately
   before creating the GitHub release and uploading assets**:

   - Run `uv run python docs/release_check.py --hosted --json` **without**
     `--notes`; the reconfirmation must not rewrite the approved notes.
     Require a successful exit and exact matches to the approval record for
     the version and each of `hosted.sha`, `hosted.run_id`, and
     `hosted.run_attempt`. A different run or attempt on the same SHA is not
     the approved evidence.
   - Recompute SHA-256 from `output/release-notes.md` and from the exact
     files to be uploaded. Match the notes digest and the entire filename
     and digest inventory to the approval record. Reject missing, additional,
     renamed, or changed files. Keep these files under the owner's control
     and do not regenerate, replace, or edit them after verification.
   - If any evidence is missing, the gate fails, or anything differs, stop.
     Do not retarget or retry automatically, overwrite the approval record,
     or continue on newly successful CI. Review the candidate and get fresh
     owner approval before proceeding. Never move or replace an existing tag.

   After the first reconfirmation, manually create the annotated tag with
   the approved full SHA as the explicit target:
   `git tag -a vX.Y.Z "$SOURCE_SHA" -m "FEP_Formal vX.Y.Z"`, where
   `SOURCE_SHA` is the approved `hosted.sha`. Push only `refs/tags/vX.Y.Z`
   to `ActiveInferenceInstitute/fep_formal`. Use `origin` only if its push
   URL is canonical; otherwise use the explicit canonical Git URL
   `https://github.com/ActiveInferenceInstitute/fep_formal.git`. A fork or
   mirror with the same `main` commit is not a release destination.

   Before creating the release, query the canonical Git URL with
   `git ls-remote` for `refs/tags/vX.Y.Z` and `refs/tags/vX.Y.Z^{}`.
   Manually compare both results: the first must match the local annotated
   tag object ID, and the peeled entry must match the approved source SHA.
   A missing entry or mismatch blocks publication. After this readback and
   the second reconfirmation, create the release only against that existing
   tag. Use `gh release create` with
   `--repo ActiveInferenceInstitute/fep_formal --verify-tag`, the approved
   title, `--notes-file output/release-notes.md`, and the explicit approved
   file paths, not a wildcard. Never let release creation implicitly create
   the tag.

   After publication, read back both tag refs again and use
   `gh release view vX.Y.Z --repo ActiveInferenceInstitute/fep_formal` to
   confirm the release is published under the approved tag, with the
   approved title and notes. Compare the published asset names with the
   approved inventory, download all assets from the canonical release,
   and compare SHA-256 on every downloaded file against its approved
   digest. Do not accept the release as verified or continue to archival
   publication on any mismatch.

   After successful readback, update `provenance.current_release` in
   [the sidecar](../../.aii/config.yaml) to that published tag in a follow-up
   change. Preserve `meta.updated` and run
   `uv run python docs/release_check.py --published-tag vX.Y.Z` with the tag
   just verified. This comparison is offline and requires an independent
   observation of the canonical release.

7. Verify that the GitHub release was archived under the
   [software concept DOI](https://doi.org/10.5281/zenodo.23196891). The v1.5.0
   software version is [23196892](https://doi.org/10.5281/zenodo.23196892).
   The GitHub integration archives the tagged repository ZIP; it does not
   automatically include the PDF, wheel, sdist or release assets. Add the
   immutable software version DOI to the release notes only after checking
   the published record and its tagged source identity.
8. With separate owner approval, publish a new version of the
   [scholarly concept](https://doi.org/10.5281/zenodo.19699233) from its latest
   manuscript record in the owner's Zenodo account. Confirm the current parent record and
   [edition](#manuscript-edition-checks). Preserve the version history. Upload the
   accepted PDF, offline companion, wheel, sdist, exact tagged source archive
   and SHA-256 checksums. The offline companion must preserve the PDF's
   relative explorer link. With `pdf/fep_lean_combined.pdf`, the current
   `../manuscript/assets/mathematical-map.html` link resolves to
   `manuscript/assets/mathematical-map.html` in the extracted archive.
   Include its referenced assets and retain the documented
   `docs/manuscript/assets/` copy for readers using that path.
   Keep current workstation paths, account information and private execution
   logs out of new generated public artifacts. An exact tagged source archive
   retains already-public historical custody records unchanged; compare those
   bytes with the prior public release rather than silently scrubbing history.
   Link the scholarly and software records, then verify
   the published version, author, ORCID, license, file bytes and DOI resolution.

`CITATION.cff` distinguishes software citation from its preferred scholarly
citation. The manuscript DOI identifies its exact scholarly version under the
scholarly concept. For v1.6.0 the published version is
`10.5281/zenodo.23220027`. Keep the scholarly concept, scholarly version and
software concept distinct; do not describe the two histories as one version chain.
The [2.2.0 scholarly record](https://doi.org/10.5281/zenodo.25614386)
was published and independently checked on 2026-12-24. All 11 public files
(92,498,911 bytes) match the accepted payload, and DOI resolution, version
metadata and the checksum inventory passed. The 412-page PDF has SHA-256
`64dbad3f3cc9ac4712eb9daac8617f4194d853816e2e5bf2e9fdb54bf4589118`.
The [2.2.0 archive verification](../fep_2_2_0_manuscript_archive.json)
records all filenames, sizes and SHA-256 hashes. Its software source archive is
[10.5281/zenodo.25609060](https://doi.org/10.5281/zenodo.25609060).

The [2.1.0 scholarly record](https://doi.org/10.5281/zenodo.23607007)
was published and independently checked on 2026-10-26. All nine public files
(57,016,395 bytes) match the accepted source `96bf714` payload; DOI resolution,
version metadata, the checksum inventory and metadata bookends also passed.
The accepted 390-page PDF has SHA-256
`ba7594ee91f1bc9adf3830ae32e915da9f956436965758381615129d90378953`.
The [public archive verification](../fep_2_1_0_manuscript_archive.json)
records all filenames, sizes and SHA-256 hashes.
This completes the separate scholarly deposit; it does not add a new proof,
provider run or execution claim. Its software source archive remains
[10.5281/zenodo.23631895](https://doi.org/10.5281/zenodo.23631895).
Preserve the earlier 1.6.0 scholarly record and its original PDF bytes.

## Deferred

Publication is a maintainer action: there is intentionally no publishing
workflow. Automating tag, GitHub release and Zenodo upload is deferred until a
maintainer decides to delegate that authority.
