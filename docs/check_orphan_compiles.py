#!/usr/bin/env python3
"""Classify the aggregate's imports and compile every canonical Lean source.

The Lake target builds the workspace copies. This gate first checks their
agreement with the formal manifest and the generated topic families. It
then follows local imports from fep_all through those family files. An
orphan is a canonical module outside that closure, even if a separate
aggregate such as composed imports it.

Direct compilation is intentionally independent of reachability. Every
canonical file, including nested compositions, is passed once to Lean.
This catches the import narrowing that broke posterior_convergence in
b5e6a9d and avoids losing probes when the aggregate imports another file.
Imported dependencies still use the prepared Lake workspace.

Run uv run python docs/check_orphan_compiles.py after building FepSketches.
Use --dry-run to validate the inputs and list the plan without invoking Lean.
"""

from __future__ import annotations

import argparse
import hashlib
import subprocess
import sys
from pathlib import Path

from fep_formal import _SOURCE_RUNTIME_SHA256, lean_source
from fep_formal.catalogue import generation, registry
from fep_formal.formal import manifest, projection

PROJECT_ROOT = Path(__file__).resolve().parent.parent
FORMAL_DIR = Path("src") / "fep_formal" / "formal"
FEP_ALL_PATH = Path("lean") / "FepSketches" / "fep_all.lean"
LEAN_DIR = Path("lean")
WORKSPACE_PREFIX = "FepSketches."


def _module(path: Path, root: Path) -> str:
    parts = path.relative_to(root).with_suffix("").parts
    if any(
        "." in part or not lean_source.is_lean_qualified_name(part) for part in parts
    ):
        raise ValueError(f"invalid Lean module path: {path}")
    return ".".join(parts)


def _workspace_imports(path: Path) -> tuple[str, ...]:
    return tuple(
        name.removeprefix(WORKSPACE_PREFIX)
        for name in lean_source.lean_import_modules(
            path.read_text(encoding="utf-8"), strict=True
        )
        if name.startswith(WORKSPACE_PREFIX)
    )


def import_closure(fep_all_path: Path, formal_dir: Path) -> frozenset[str]:
    """Return the canonical modules reachable via the generated topic families."""
    workspace = fep_all_path.parent
    canonical = {_module(p, formal_dir): p for p in formal_dir.rglob("*.lean")}
    generated = {"fep_all": fep_all_path}
    for path in (workspace / "families").rglob("*.lean"):
        generated[_module(path, workspace)] = path
    if not canonical or canonical.keys() & generated.keys():
        raise ValueError("empty or ambiguous canonical Lean inventory")
    # Reject dangling edges even in disconnected components. An arbitrary
    # file left in the workspace cannot replace a deleted canonical source.
    sources = {**canonical, **generated}
    graph: dict[str, tuple[str, ...]] = {}
    for name, source in sources.items():
        if not source.is_file() or source.is_symlink():
            raise ValueError(f"missing or redirected Lean input: {source}")
        graph[name] = _workspace_imports(source)
        for target in graph[name]:
            if target not in sources:
                raise ValueError(f"{source} imports unknown {WORKSPACE_PREFIX}{target}")

    visited: set[str] = set()
    stack = ["fep_all"]
    while stack:
        name = stack.pop()
        if name not in visited:
            visited.add(name)
            stack.extend(graph[name])
    return frozenset(visited.intersection(canonical))


def orphan_modules(project_root: Path) -> tuple[str, ...]:
    """List dotted canonical names outside the topic aggregate."""
    formal = project_root / FORMAL_DIR
    reached = import_closure(project_root / FEP_ALL_PATH, formal)
    names = {_module(p, formal) for p in formal.rglob("*.lean")}
    return tuple(sorted(names - reached))


def _checked_sources(root: Path) -> dict[str, Path]:
    """Bind the compile roster to both manifests, including missing files."""
    # The registry and manifest are cached. Compare the selected owners
    # against the package snapshot taken before submodule imports. Reading
    # __file__ again would miss an in-place edit in a long-running process.
    owners = (
        lean_source,
        generation,
        registry,
        manifest,
        projection,
        *(entry.module for entry in registry.BODY_MODULE_MANIFEST),
    )
    for owner in owners:
        relative = Path(*owner.__name__.split(".")[1:]).with_suffix(".py")
        path = root / "src" / "fep_formal" / relative
        if (
            path.resolve() != path
            or not path.is_file()
            or hashlib.sha256(path.read_bytes()).hexdigest()
            != _SOURCE_RUNTIME_SHA256.get(relative.as_posix())
        ):
            raise ValueError(f"missing or mismatched projection source: {path}")
    pairs = projection.formal_projection_pairs(root)
    for pair in pairs:
        for path in pair:
            if not path.is_file() or path.resolve() != path:
                raise ValueError(f"missing or redirected Lean source: {path}")
    drift = (
        *projection.formal_projection_drift(root),
        *projection.formal_aggregate_drift(root),
        *generation.fep_all_projection_drift(root),
    )
    if drift:
        raise ValueError("stale Lean inputs: " + ", ".join(map(str, drift)))
    return {_module(src, root / FORMAL_DIR): src for src, _ in pairs}


def _lake_env_lean(lean_dir: Path, source: Path) -> subprocess.CompletedProcess[str]:
    """Compile one canonical file from source; no olean is written."""
    return subprocess.run(
        ["lake", "env", "lean", str(source)],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        check=False,
    )


def _module_failed(result: subprocess.CompletedProcess[str]) -> bool:
    output = "\n".join(part for part in (result.stdout, result.stderr) if part)
    return result.returncode != 0 or "warning:" in output


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Trace fep_all imports and compile all canonical Lean files.",
    )
    parser.add_argument(
        "--root", type=Path, default=PROJECT_ROOT, help="repository root"
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="validate and list files without compiling",
    )
    args = parser.parse_args(argv)
    root = args.root.resolve()
    if not (root / FEP_ALL_PATH).is_file():
        print(f"fep_all aggregate not found: {root / FEP_ALL_PATH}", file=sys.stderr)
        return 1
    try:
        sources = _checked_sources(root)
        closure = import_closure(root / FEP_ALL_PATH, root / FORMAL_DIR)
    except (OSError, ValueError) as exc:
        print(f"invalid Lean inputs: {exc}", file=sys.stderr)
        return 1

    reached = sorted(closure)
    orphans = sorted(sources.keys() - closure)
    for group, names in (
        ("orphaned formal modules outside fep_all's import closure", orphans),
        ("formal modules imported by fep_all", reached),
    ):
        print(f"{group}: {len(names)}")
        for name in names:
            path = sources[name].relative_to(root).as_posix()
            print(f"  {WORKSPACE_PREFIX}{name} ({path})")
    if args.dry_run:
        return 0

    failures: list[tuple[str, str]] = []
    for name in sorted(sources):
        result = _lake_env_lean(root / LEAN_DIR, sources[name])
        if _module_failed(result):
            output = "\n".join(part for part in (result.stdout, result.stderr) if part)
            failures.append((name, output.strip()))
            print(f"FAIL {WORKSPACE_PREFIX}{name}", flush=True)
        else:
            print(f"ok   {WORKSPACE_PREFIX}{name}", flush=True)

    if failures:
        print(
            f"{len(failures)} of {len(sources)} canonical formal module(s) failed to compile:"
        )
        for name, output in failures:
            print(f"--- {WORKSPACE_PREFIX}{name} ---")
            print(output)
        return 1
    print(f"all {len(sources)} canonical formal module(s) compiled warning-free")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
