# Development runtimes

Use the pinned validator and profile an installed wheel with a separate interpreter.

[Development guide](development.md)

## Profile an isolated runtime

The canonical validator stays Python 3.14. The installed-wheel matrix covers
CPython 3.11--3.15, and Q7 canonical scaffold serialization covers CPython
3.11--3.15; Python 3.15 profiling remains a separate, explicit performance
experiment that does not replace the required validation checks. Build an
installed wheel and target load_packaged_formalism_query explicitly to include
its resource and RECORD validation. The CLI uses the canonical builder; this
library workload also exercises the stricter installed-distribution gate.
This POSIX example keeps the profiling environment outside the checkout:

```bash
fep_profile_dir="$(mktemp -d)"
uv build --wheel --out-dir "$fep_profile_dir/dist"
uv venv --python 3.15 "$fep_profile_dir/venv"
uv pip install --python "$fep_profile_dir/venv/bin/python" "$fep_profile_dir"/dist/*.whl
uv pip freeze --python "$fep_profile_dir/venv/bin/python" > "$fep_profile_dir/installed.txt"
cat > "$fep_profile_dir/profile_query.py" <<'PY'
from fep_formal.methods import load_packaged_formalism_query
model = load_packaged_formalism_query()
print(model.as_dict()["counts"])
PY
(
  cd "$fep_profile_dir"
  env -u FEP_FORMAL_PROJECT_ROOT "$fep_profile_dir/venv/bin/python" -I \
    -m profiling.tracing -o methods.pstats profile_query.py
)
"$fep_profile_dir/venv/bin/python" -c \
  'import pstats, sys; pstats.Stats(sys.argv[1]).sort_stats("cumulative").print_stats(30)' \
  "$fep_profile_dir/methods.pstats"
```

Python 3.15 also provides `profiling.sampling` for statistical profiles and
flamegraphs. If the platform denies process-memory access, the tracing command
above remains usable. The [Python profiling documentation](https://docs.python.org/3.15/library/profiling.html)
explains the two modes and their interpretation.

Use profiles to locate work, then compare separate unprofiled runs. Record the
wheel/source hashes, interpreter, platform and exact resolved dependencies;
alternate fresh processes when comparing cold construction and report warm
queries separately. Keep query content and source-change/duplicate refusal
controls alongside any timing result. Source-text parsing caches must use exact
content and immutable results, remain bounded, and never replace current
source/RECORD checks. Native compiler timing and scientific acceptance retain
their own evidence boundaries.

## Interpreter contract

`requires-python = ">=3.11"` declares the packaging floor. CI tests fresh
installed wheels on CPython 3.11, 3.12, 3.13, 3.14, and 3.15 on Ubuntu, macOS,
and Windows. Each target environment resolves the wheel's declared runtime
dependencies, imports the public API and catalog, verifies every packaged
Lean/YAML resource against the built sources, and exercises the console script
outside the checkout. It has no editable install, parent site-packages,
`PYTHONPATH`, or `PYTHONHOME`. This matrix is a package compatibility gate;
its hosted results, rather than the declared floor, supply platform evidence.
Python versions after 3.15 and alternate interpreters remain untested.

Build distributions with `uv build --out-dir dist`. Its default route builds
a source distribution first, then a wheel from that fresh source distribution.
A direct `--wheel` build can retain deleted modules or Lean resources in an
existing setuptools `build/lib` tree. Acceptance compares the exact Python,
Lean and YAML member roster and bytes in both the archive and installed
namespace; merely finding the expected resources is insufficient. The private
cache regression retains orphan files and checks both build routes.
See the [uv build contract](https://docs.astral.sh/uv/concepts/projects/build/).
The [reproducible builds guide](reproducible-builds.md) documents the
deterministic sdist backend, its metadata policy, clean-export verification,
and scope limits.

The development and evidence harness remains pinned to CPython 3.14 by
`.python-version`; mypy also targets 3.14 in `pyproject.toml`.
Installed-package compatibility does not extend the validator contract.
Q7's `scaffold_digest` uses the reviewed canonical
AST serialization and accepts evidence validation only on CPython 3.14.
Unsupported validator interpreters refuse before parsing with a
`ContinuousArtifactError` naming the accepted set and running interpreter.
The installed-wheel matrix covers CPython 3.11--3.15 and exercises that
refusal on 3.11--3.13 and 3.15, while Q7 canonical scaffold serialization
accepts CPython 3.11--3.15 and retains byte parity across those reviewed
runtimes. See the
[serialization protocol](../../specs/gnn-bridge-q7-continuous-ou-proof/scaffold-serialization.md).
That static parity does not extend validator acceptance or replace the new
source-bound native/custody capture required by a serializer change. The retained
2026-10-02 isolated Q7 capture established five-runtime parity for the
56,968-byte scaffold and native acceptance at that source epoch; see the
[Q7 report](../../specs/gnn-bridge-q7-continuous-ou-proof/REPORT.md).
Its native receipt covers static coefficient statements and leaves runner
execution unverified. The separately reviewed
[2026-10-05 Q7 observation](../../specs/comprehensive-science-improvement/evidence/public-q7-current-source-20261005-r1/summary.json)
records the complete 2026-10-05 source-pair capture, including five fresh
parser/serializer probes, all 124 pure controls and its separate native
receipt for its recorded 291 inputs. This closed the later Q7 requirement for
that epoch; later owner or serializer changes require their own acceptance.
The public observation is not itself a native receipt or validation of this
checkout. Historical Q7 JSON, Q5/Q6 observations and failed attempts retain their
original epochs. No parser/serializer control establishes generated-runner
execution.

To exercise a target runtime locally while keeping the harness pinned:

```bash
FEP_DISTRIBUTION_PYTHON=3.11 \
  uv run --locked python -m pytest tests/test_distribution.py -q -s --no-cov
```

The target interpreter must be available to uv; runtime dependencies may be
acquired from the package index. No Lean compile or provider call occurs.

Installed-wheel observations retain their exact guarded source epochs. Each
local cell reports an actual installed target-runtime case separately from the
CPython 3.14 harness cases. The hosted run at `c99e933` passed all 15
Ubuntu/macOS/Windows Python 3.10–3.14 cells at that historical epoch. Later
source changes require fresh acceptance; POSIX controls alone do not establish
Windows behavior. The
[remaining acceptance](../../specs/comprehensive-science-improvement/NEXT.md)
owns current source freezes, actual collection, and package/render gates.
