# Manuscript sources

The [opening figures](../publication/mathematical-abstracts.md) connect a catalogue map to Gaussian descent, score projection, path reversal and expected free energy. The guide links the mathematical sources and independent checks.

## Read the mathematical argument

Start with the [abstract](01_abstract.md) and the
[research questions](02a_introduction.md). The [methodology](03_methodology.md)
separates hypotheses, mathematical statements and evidence of execution.
For a short reading group, open the [finite lab](../../specs/mathematical-foundations/README.md#six-experiments)
and pair one of its figures with a passage below. The identifiers in the
left column are stable chapter filenames, independent of page numbering.

| Chapter | What to look for | Question to test |
| --- | --- | --- |
| [02b](02b_background.md) | Variational, expected and generalized free energy | What is observed, which law varies, and what offset converts a maximized score to a cost? |
| [04b](04b_framework_active_inference.md) | [State grouping and joint inference](../../specs/ontology-bridge/README.md) | How can two policies exchange rank while their predicted report laws stay fixed? |
| [04g](04g_finite_active_inference_kernel.md) | A common reverse channel and a decision tree with a free group observation | Can the same sensor minimize every loss? What changes if the group arrives first? |
| [04h](04h_expanded_formalism_program.md) | Moment constraints, fixed-initial path control and alternating endpoint fits | Which mass does a single global normalizer move? Which conditional law survives both endpoint fits? |
| [04i](04i_formalism_catalogue_155.md) | Transcript information, Fisher preservation and stationary currents | Do equal one-time laws imply equal path laws? Which experiment reverses the transition rule? |
| [04j](04j_horizon2_smooth_stochastic_kernel.md) | Relative entropy as a supremum over bounded tests | Can the supremum be finite when no bounded test attains it? |
| [08b](08b_mathematical_positioning_supplement.md) | Refinement of a simplex, posterior order and decision loss | How does a single prior hide a worst-case simulation error? |

Use the [theorem locator](../research/mathematical-methods.md#find-a-mathematical-result)
to check the corresponding Lean statement. The [limitations](05e_broader_impact_limitations.md)
and [conclusion](06_conclusion.md) specify what would still be needed for
an application. The generated catalogue appendix is a reference for the
reviewed topic bodies. The reusable kernel and separate finite-decision
proofs have their own [source map](../../specs/mathematical-foundations/README.md#implementation-matrix).

## Build and identify the manuscript

This checkout renders a **preview**. Use the source commit printed in
the front matter to reproduce the calculations. The archived
[2.2.0 paper](../fep_2_2_0_manuscript_archive.json) has its own PDF and DOI
[10.5281/zenodo.25614386](https://doi.org/10.5281/zenodo.25614386). The
`preferred-citation` in [CITATION.cff](../../CITATION.cff) identifies that
published paper. The PDF attached to the `v2.2.0` GitHub release is the
earlier preview without a DOI.

In [config.yaml](config.yaml), `publication.status` selects the edition.
Only a final edition carries `publication.doi`. The PDF subject in
[preamble.md](preamble.md) repeats the subtitle. The renderer checks the
projected cover and the release bundle checks the separate citation.
The InstituteOS sidecar keeps the prepared date in `meta.updated` and the
last published tag in `provenance.current_release`. Follow the
[edition checks](../publication/release.md#manuscript-edition-checks)
before changing publication status.

Run `uv run fep-formal catalogue` to generate `manuscript_vars.yaml` and
`09z_unified_formalism_catalogue.md`. `uv run python scripts/render_manuscript.py
--check` validates those inputs, the native receipt, and the chapter references.
The [local render runbook](../../scripts/README.md#local-render-runbook) covers
hydrating the chapters into `output/manuscript/`, building the combined
publication with Pandoc and XeLaTeX, and verifying the render receipt.
For a draft with unavailable native evidence, use
`uv run python scripts/render_manuscript.py --check --allow-unavailable-evidence`
after generating the catalog. The default publication check requires a
claim-ready native receipt.

`config.yaml` contains static metadata. Runtime values are emitted by
`src/fep_formal/output/manuscript.py`; rendering is source-preserving and any
unresolved `{{...}}` expression fails before output is written. The generated
appendix is derived from the validated catalog and contains one Lean block
and one equation group for every topic.

The renderer reads the cover author's name, affiliation, email, and ORCID
from the root [`CITATION.cff`](../../CITATION.cff) and adds the `authors`
record to `output/manuscript/config.yaml`. The projected record carries the
bare ORCID ID, which the template uses to construct the link.
`autoEqnLabels: true` in the first chapter's metadata numbers every displayed
equation across the combined edition. Give every authored display a unique,
descriptive anchor on its closing line, such as `$$ {#eq:policy-vfe-posterior-gap}`.
Refer to it with `[@eq:policy-vfe-posterior-gap]`. Keep the anchor when moving
the equation so that links survive changes in the printed number. Run
`uv run python docs/xref_audit.py` to catch missing and duplicate display
labels before rendering. Inline mathematics and fenced code need no label.

In the HTML edition, each chapter uses the combined article's display
numbers. The publication script checks the labels and formulas in reading
order before copying each numbered span. A missing, extra or mismatched
equation stops publication. Chapter references link to their equation,
section, figure, table or bibliography entry in the combined article.
Citation groups keep the locators that citeproc rendered.

Distribute the `output/web/` directory as a unit. It includes the article,
standalone chapters and the local images they reference under `assets/`.
The template loads MathJax from its pinned CDN to typeset browser formulas.
The publication script derives MathJax definitions for named operators,
blackboard letters and the variational free energy symbol from the
[print preamble](preamble.md). The PDF is self-contained.

Acceptance checks the actual LaTeX for unnumbered display environments and
records that gate in receipt version 2. The receipt also binds the cover
configuration and bibliography, as well as chapters and the preamble.

Authored chapters may reference the canonical formalism atlas and numerical
formal-kernel dashboard in the parent `docs/` directory. The renderer validates those
references before creating a build and rewrites them to build-local `assets/`
copies, so an exported manuscript never depends on the checkout-relative
preview path. The atlas visualizes authored relations and import dependencies;
the dashboard supplies deterministic numerical witnesses, not proof evidence.

The discussion chapters include `05b_execution_integrity.md`, which documents
the real compiler, HTTP, and SQLite execution contract.

The formal development is read in order: `04g_finite_active_inference_kernel.md`
introduces the reusable kernel, `04h_expanded_formalism_program.md` documents
the first ten seven-topic expansion families, and
`04i_formalism_catalogue_155.md` documents the five families that extend the
roster from 120 to 155 (`fep-121` to `fep-155`, the second expansion; the
third-expansion rows `fep-156` to `fep-168` bring the live catalog to 168
topics and are outside that chapter). Keep that last chapter source-grounded: the retained
native, declaration, Python, and browser receipts bind the frozen v1.1.0
release snapshot only — the accepted post-v1.1.0 Horizon 1/Horizon 2 source
wave invalidated their current-source binding; the coordinated refresh
completed deterministically on 2026-09-12 and is recorded in
[CHANGELOG.md](../../CHANGELOG.md). The
retained 50-topic provider receipt remains historical.
`04j_horizon2_smooth_stochastic_kernel.md` completes the ordered sequence,
carrying the kernel onto the Horizon-2 smooth and stochastic foundations.

## Read and reproduce the finite decision examples

| Question | Worked passage and companion |
| --- | --- |
| How much is a reading worth under a specified loss? | The [finite-kernel chapter](04g_finite_active_inference_kernel.md) derives Bayes risk from counts, compares independent readings with copies, and solves a finite stopping problem with reading fees. Vary the prior, erasures and fees in the [offline price explorer](../../specs/finite-map-information/paid-readings.html). |
| Can one sensor stand in for another across decision problems? | The [mathematical supplement](08b_mathematical_positioning_supplement.md) works through exact channel simulation and directed deficiency. Compare the [exact certificate](../../specs/finite-map-information/rectangular-deficiency.json) and the [strict interval certificate](../../specs/finite-map-information/rectangular-deficiency-interval.json) with their human calculations in the section on decision losses. |

The [illustrated decision-risk reading copy](../../specs/finite-map-information/decision-risk-excerpt.pdf)
contains the two chapters' worked decision passages and figures. It can be
reviewed on its own. The full manuscript and its publication receipt have a
separate build. Run these commands from the repository root to reproduce
the reading copy and compare it to the submitted PDF.

```sh
uv run --locked python specs/finite-map-information/render_decision_excerpt.py
cmp output/finite-map-information/decision-risk-excerpt.pdf specs/finite-map-information/decision-risk-excerpt.pdf
```

The builder reads the marked passages and their tracked SVGs. The proof guide
gives the pinned Lean checks, serialization and replay commands, and the
requirements for reproducing the PDF bytes. [Proofs and executable checks](../../specs/finite-map-information/README.md#proofs-and-executable-checks) · [Excerpt build and dependencies](../../specs/finite-map-information/README.md#build-the-illustrated-manuscript-excerpt)

## Mathematical positioning supplement

`08b_mathematical_positioning_supplement.md` places the catalog and maintained
foundations within probability, topology, statistical geometry, inference,
control, and stochastic mechanics. It compares selected result families from
the pinned OpenAI mathematics corpus and distinguishes editorial affinities
from checked relations. Its reproducible inventory, mathematical profiles,
and boundary diagnostics live in the
[modular methods slice](../../specs/openai-math-methods/README.md).

Supplement A develops nine worked result passports, eight proposed
mathematical packets, and Lean-to-language analysis. Its positioning figures
include a common FEP/OpenAI feature embedding. The
[portable guide](../mathematical-methods.md) explains the installed API and
[offline explorer](../mathematical-positioning/mathematical-map.html).
Prepare the visual source and cited PNGs before rendering:

```bash
uv run fep-formal --project-root . methods export --output-root docs/mathematical-positioning
uv run python scripts/build_manuscript_figures.py
uv run python scripts/build_manuscript_figures.py --check
```

The figure roster owns those PNGs. The seven logical explorer views retain a
combined relation overview; three separate relation panels provide legible
publication figures. The export contains 19 products, including thirteen SVGs.
The renderer stages the SVG companions and the explorer's three local
downloads in the manuscript assets. Keep the visual model, the original
[ontology exchange and theorem trace](../../specs/ontology-bridge/portable.md)
beside the HTML so the relative links work offline.
Current-source native proof, publication
render acceptance and hosted version release still require their own checks.

Inline Mermaid figures require the installed Mermaid CLI and a browser that
the pinned template can resolve. Use the CLI version installed by the
[publication workflow](../../.github/workflows/ci.yml) and put its `mmdc` on
the render invocation's `PATH`.
For a local macOS render, set
`CHROME_EXECUTABLE_PATH` to the installed browser executable for that
invocation when automatic resolution does not find the application bundle.
The publication acceptance gate rejects a diagram rendered as raw source.
