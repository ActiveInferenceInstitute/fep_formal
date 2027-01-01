# FEP_Formal Lean workspace

This is the Lake workspace for the `FepSketches` library. Lean is pinned by
[lean-toolchain](lean-toolchain); the Mathlib requirement and exact dependency
revision are owned by [lakefile.lean](lakefile.lean) and
[lake-manifest.json](lake-manifest.json). Read those files for current pins.

The repository qualifies stable Lean/Mathlib pairs together. The
[root check inventory](../AGENTS.md#required-checks) includes the pin audit;
a pair upgrade requires a reviewed migration and refreshed evidence.

## Use the time series results

Import `FepSketches.composed` and open `FEPComposed`. The
[composition guide](../docs/research/active-series.md) traces the assumptions
through each module. The [two-state consumer](../specs/filter-actions/examples/ActiveSeries.lean)
constructs an exact Bayesian chart and checks a downstream controller.
The [continuous belief guide](../docs/research/belief-control.md)
connects the full simplex and compact action space to the average-cost
equation. [JointForecast](../specs/filter-actions/integration/JointForecast.lean)
combines two consumers of the same aggregate.

The [market guide](../docs/research/market-control.md) joins the same
sensor to inventory, proportional fees and authenticated reports.
[MarketFrontier](../specs/filter-actions/integration/MarketFrontier.lean)
proves the limiting thresholds. [MarketPackets](../specs/filter-actions/integration/MarketPackets.lean)
checks a binary wire fixture against the posterior equations.

The [portfolio guide](../docs/research/portfolio-control.md) follows a
shared cash account through the same receiver.
[PortfolioStream](../specs/filter-actions/examples/PortfolioStream.lean)
tracks the physical book and expected cost.
[PortfolioPanel](../specs/filter-actions/examples/PortfolioPanel.lean)
checks both historical Brier comparisons from dated integer observations.

## Setup and maintenance

Run explicit dependency setup from the project root:

```bash
uv run fep-formal setup
```

Setup validates declared pins and the resolved Mathlib revision, acquires the
exact cache and builds under the `FEP_FORMAL_SETUP_TIMEOUT_SEC` deadline. It
preserves dependency pins and never runs `lake update`. Ordinary validation
acquires nothing.

## Build and check

The aggregate build is the baseline check for this workspace. Run it from the
repository root:

```bash
(cd lean && lake build FepSketches)
```

The build must run over this workspace, not just an editor buffer. A file that
compiles in the editor can still fail this build when its imports, module
header or declaration visibility differ from the projection. See
[AGENTS.md](AGENTS.md#traps) for the remaining failure modes.

Topic bodies are authored in the
[body registry](../src/fep_formal/catalogue/AGENTS.md). Reusable Lean resources are
authored under the [formal package](../src/fep_formal/formal/AGENTS.md) and selected
by its typed manifest. `FepSketches/` contains generated projections of those
owners. Change an owner, regenerate its projection and inspect the diff;
never repair a workspace copy by hand.

The [required checks](../AGENTS.md#required-checks) distinguish aggregate build,
orphan compilation, serial probes, exact-roster native verification and the
declaration/axiom audit. A successful aggregate build alone is insufficient to
claim every current source or a full provider workflow was accepted.

## Executable and timeout configuration

`FEP_FORMAL_LAKE_EXE` and `FEP_FORMAL_LEAN_EXE` select explicit binaries.
`ELAN_HOME` is respected for toolchain discovery and child execution; when
unset, the compiler child's writable home is a per-user temporary directory.
[`_toolchain.py`](../src/fep_formal/verification/_toolchain.py) owns resolution and
the allowlisted child environment. `FEP_FORMAL_VERIFY_TIMEOUT` configures the
per-topic compilation deadline; its default is owned by
[`lean_verifier.py`](../src/fep_formal/verification/lean_verifier.py).

See [AGENTS.md](AGENTS.md) for the workspace contract and
[Lean operations](../docs/lean4.md) for detailed usage.
