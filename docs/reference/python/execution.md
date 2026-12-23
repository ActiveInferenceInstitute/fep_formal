# Pipeline and operator API

Run a pipeline or CLI entry point and handle provider results and operational errors.

[Python API index](README.md)

## Pipeline

```python
from fep_formal.pipeline import FEPPipeline, run_pipeline, run_single_topic

offline = run_pipeline(mode="catalogue")
native_candidate = FEPPipeline(project_root).run(
    mode="full",
    topic_filter=["fep-001"],
    workflow="verify",
)
single = run_single_topic("fep-001", mode="full")
```

The main signatures are:

```python
FEPPipeline.run(
    *,
    mode: Literal["catalogue", "full"] = "full",
    topic_filter: list[str] | None = None,
    area_filter: str | None = None,
    workflow: str = "verify",
) -> PipelineResult

run_pipeline(
    *,
    mode: Literal["catalogue", "full"] = "full",
    interactive: bool = False,
    area_filter: str | None = None,
    topic_filter: list[str] | None = None,
    workflow: str = "verify",
    output_root: Path | None = None,
) -> PipelineResult

run_single_topic(
    topic_id: str,
    *,
    mode: Literal["catalogue", "full"] = "full",
    interactive: bool = False,
    workflow: str = "verify",
    output_root: Path | None = None,
) -> PipelineResult
```

`PipelineResult` records `status`, `mode`, `complete`, selected and verified
counts, capability flags, failure reason, stages, topic rows, run directory,
and duration. Catalog mode can be complete while `verified_topics` remains
zero. Full mode is incomplete if a required capability or selected topic
fails, emits a Lean warning, retains `sorry`, or does not complete a requested
review stage.

Unknown areas, explicit empty topic lists and filters whose intersection is
empty fail during catalog loading, before capability checks, provider calls
or artifact writes. Omitting both filters selects the full catalog.

The explicit `output_root` argument takes precedence over a nonblank
`FEP_FORMAL_OUTPUT_ROOT`, then `output.root` settings, then `project_root/output`.
The [configuration guide](../configuration.md) defines relative-path semantics.
Validation, figures, reports and run-bound manuscript evidence use that same
selected root; the paired authored projections remain under `docs/manuscript/`.

## Hermes and session state

`fep_formal.llm` exports `HermesConfig`, `HermesExplainer`, `HermesResult`, and
`HermesAPIError`. Configuration is loaded from environment and the canonical
settings file; model names and fallbacks should be read from live configuration
rather than copied into API documentation.

`fep_formal.gauss` exports `OpenGaussClient`, `SessionRecord`, `GaussRunner`, and
`TopicRunResult`. The client owns SQLite sessions, turns, artifacts, structured
events, and Hermes-result caching. The runner owns one topic's Hermes, Lean,
and session lifecycle and always records whether the verified sketch was native
or Hermes-derived.

Provider-backed calls occur only in full mode with valid credentials. Imports,
catalog mode, native verification, and receipt validation do not call a
provider.

## Operational errors

`FepLeanError` is publicly importable from `fep_formal`. All 24 package-defined
exception types share that base. Their existing standard-library ancestry is
preserved: for example, `ContinuousArtifactError` remains a `ValueError`, while
`ArtifactProofError` remains an `Exception` without becoming a `ValueError`.

The primary CLI emits an operational refusal as one JSON object on stdout and
returns 1. Its three fields are `status` (`"error"`), `failure_reason` (a string),
and `details` (an object). Command-specific evidence remains inside `details`;
workflow reports use `details.result`, and native verification also preserves
the original compiler `exit_code`. Successful structured payloads are unchanged.
Argument-parser help and invalid syntax retain argparse's exit codes 0 and 2.
The command boundary handles package errors, OS errors, value errors and
subprocess errors; it does not broadly catch arbitrary programming exceptions.
Existing bridge/custody input-refusal adapters retain their narrower local
validation behavior.

`CatalogueVerification.to_json()` and `.exit_code` remain direct library values;
`.emit_cli()` applies the CLI envelope and exit-1 contract. Direct
`setup_workspace(root)` and catalog drift checks retain their historical text
and exit behavior unless the caller explicitly supplies a failure callback.
CLI setup sends progress and child diagnostics to stderr, leaving a late failure
as one parseable JSON object on stdout. Its final success line is unchanged.

## Command-line API

The installed console script is `fep-formal`. The
[CLI reference](../cli-reference.md) owns the command inventory and command-specific
write, exit-status and evidence boundaries, including bridge, custody, methods
and publication capture. Use `fep-formal --help` for the installed parser surface.

The wheel provides imports, packaged catalog and manifested formal resources,
and CLI help independently. The portable `methods` commands use installed
resources or numerical inputs; other substantive operator commands require a
complete source checkout because configuration, the Lean workspace, manuscript inputs, and output
ownership are intentionally not duplicated into the wheel. Invoke
`fep-formal --project-root /path/to/fep_formal COMMAND` outside that checkout.
`review` is a two-turn workflow: refinement, compilation, then prose-only
review of the exact compiled source; either provider turn can fail the result.

There is no separate `fep-formal-preflight` entry point. Use `fep-formal preflight`
so every operator command shares the same project-root and logging contract.
`fep-formal status` is read-only: it composes the existing fail-closed checks
into one evidence-currency report and exits 0 whenever the report composes.
See the status section in [CLI reference](../cli-reference.md) for each
section's capability boundary.
The [operator support table](../cli-reference.md#operator-support-and-exit-contracts)
separates required inputs, persistent writes, subprocesses, platform support and
exit interpretation for the inspection and execution paths.
