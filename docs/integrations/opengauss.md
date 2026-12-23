# Session state and SQLite

The upstream OpenGauss CLI is no longer a dependency and is not installed or
probed. `OpenGaussClient` is this repository's local SQLite persistence layer
for sessions, turns, response cache entries, artifacts, and operation logs; it
uses only the standard-library `sqlite3` module.

Full mode requires a writable session-state directory, Hermes credentials, the
pinned Lean toolchain and a complete Mathlib build. These remain separate
required checks. The former `gauss --version` availability probe has been
removed with the upstream integration.

State is stored under `GAUSS_HOME` (default `~/.gauss`). Artifact publication is
atomic and database rows include the exported file hash. Use a temporary
`GAUSS_HOME` for isolated development and inspect `get_stats()` before cleanup.
