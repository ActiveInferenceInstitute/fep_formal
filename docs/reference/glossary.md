# Glossary

- **Catalog mode** — deterministic offline validation and artifact generation;
  it reports zero verified topics.
- **Full mode** — strict Hermes, Lean, SQLite session, and artifact execution.
- **Formal kernel** — manifested reusable foundations and leaf cross-topic
  compositions plus their import-only aggregate; the Lake projection is
  generated.
- **Formalism audit** — native declaration-resolution and `#print axioms`
  evidence for reviewed topic and maintained-kernel declarations.
- **Hermes** — configured HTTP explanation and Lean-refinement client.
- **Lean clean** — Lean compilation succeeds and the source contains no proof
  holes outside comments.
- **Numerical witness** — a deterministic finite example used to expose a
  theorem's qualitative behavior; it is not deductive or empirical evidence.
- **Session state** — this project's SQLite session client under `GAUSS_HOME`;
  it is not a database server dependency and no longer includes an upstream
  `gauss` command.
- **Run manifest** — JSON record containing mode, capabilities, per-topic
  outcomes, source/configuration digests, and artifact hashes.

## Finite decision theory

- **Bayes risk** is the smallest expected loss attainable by a decision rule
  that uses the available observations. The expectation weights the possible
  truths by the specified prior. [Risk from a joint count table](../../specs/finite-map-information/README.md#from-counts-to-an-empirical-distribution)
- **Directed deficiency** measures how closely a source sensor can simulate
  a specified target sensor. For each stochastic postprocessor, take the
  largest total variation error over all input truths, then minimize over
  postprocessors. Swapping source and target can change the answer. [Approximate channel comparison](../../specs/finite-map-information/README.md#how-close-can-an-imperfect-simulation-get)
- **Stopping policy** chooses, at each observation history, whether to
  report or purchase another available reading. Its total expected loss
  includes the fees on the paths where a purchase occurs and the loss of
  the eventual report. [Worked purchase decision](../../specs/finite-map-information/README.md#when-is-another-reading-worth-buying)
