# Troubleshooting

## The catalog completed with zero verified topics

Check the command's `mode`, `complete` and `run_dir` fields. In `catalogue`
mode, a complete report with zero verified topics means the offline data
checks and artifact generation succeeded. To examine its stages, open
`index.md` in that run directory. To check a theorem with the compiler,
follow the [one-topic native check](quickref.md#compile-a-theorem-locally).

## Topic inspection reports that the source changed

`methods inspect` and `methods analyze` read and hash their source inputs.
If they report `source changed during methods analysis`, finish any active
edit or generator that writes those inputs and rerun the same command.
For a checkout you are editing, pass `--project-root .` before `methods`
from the checkout root so the result identifies its origin as `checkout`.

## Preflight fails

Run `uv run fep-formal preflight`. The JSON lists the exact missing capability.
Use `uv run fep-formal setup` only when the failure is a missing Lean/Mathlib
build. Configure Hermes credentials separately; the former upstream OpenGauss
CLI is no longer installed or required.

## Catalog artifacts are stale

Run `uv run fep-formal catalogue`. The command validates the YAML first and then
regenerates manuscript variables, the unified appendix, figures, and a report.

## A full run fails

Inspect the structured `failure_reason` and the failed capability checks. Full
mode does not create a successful report when any topic or integration fails.
Check `GAUSS_HOME`, `FEP_FORMAL_VERIFY_TIMEOUT`, `FEP_FORMAL_LAKE_EXE`,
`FEP_FORMAL_LEAN_EXE`, and the configured Hermes endpoint.

## Hermes HTTP 403

Check that the API key belongs to the configured provider and can use the
selected model. For OpenRouter, review the key and its access at the
[OpenRouter key settings](https://openrouter.ai/settings/keys). For Anthropic,
set the Anthropic endpoint and key together. The [Hermes guide](../integrations/hermes.md)
documents the credential and endpoint settings. Run preflight again before
resuming full mode.

## Documentation checks fail

Run the documentation and generated-projection commands in the
[root required-check inventory](../../AGENTS.md#required-checks) from the project
root. Materialize generated manuscript inputs before `xref_audit.py`; regenerate the atlas and dashboard
only from their canonical builders when their drift checks identify stale
outputs.
