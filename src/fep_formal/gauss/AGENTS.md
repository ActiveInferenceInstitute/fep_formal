# `fep_formal.gauss` contract

- The upstream OpenGauss CLI is not a dependency. Do not reintroduce a probe,
  `doctor` call, or install path for it.
- `client.py` exclusively owns SQLite schema, transactions, sessions, turns,
  artifacts, logs, and cache rows.
- `runner.py` composes Hermes and `LeanVerifier` into per-topic results; it must
  close sessions and preserve error evidence on every exit path.

Full mode is strict: requested provider workflows must complete without silent
downgrades. Offline behavior belongs to pipeline `catalogue` mode. Provider success, original-body
fallback, refined-body compilation, native compilation, and full result
completion are separate facts.

```python
from fep_formal.gauss import (
    GaussRunner,
    OpenGaussClient,
    SessionRecord,
    TopicRunResult,
)
```

Use temporary `GAUSS_HOME` directories in tests. Never contact a provider or a
user database unless a live test or full run explicitly requests it.

See [README.md](README.md), [../llm/AGENTS.md](../llm/AGENTS.md), and
[../verification/AGENTS.md](../verification/AGENTS.md).
