"""Project packaged formal Lean resources into the checkout Lake workspace."""

from __future__ import annotations

from pathlib import Path

from fep_formal.lean_source import lean_module_source
from fep_formal.output.fsutil import write_projection_bytes

from .manifest import (
    FORMAL_MODULES,
    FormalModuleRole,
    formal_module_imports,
    formal_resource_manifest_drift,
    formal_resource_paths,
)

_AGGREGATE_NOTE = """/-!
This file is generated from the formal module manifest. Scientific cross-topic
witnesses live in family-owned composition leaves; this aggregate intentionally
declares no theorems.
-/
"""


def render_formal_aggregate() -> str:
    """Render the import-only public composition aggregate."""
    imports = "\n".join(
        f"import {module}"
        for module in formal_module_imports(FormalModuleRole.COMPOSITION)
    )
    return lean_module_source(f"{imports}\n\n{_AGGREGATE_NOTE}")


def _aggregate_path(project_root: Path) -> Path:
    # Other manifested aggregates are stable import facades, not the generated
    # whole-composition entry point. Its identity remains explicit.
    paths = tuple(
        path
        for path in formal_resource_paths(
            FormalModuleRole.AGGREGATE, project_root=project_root
        )
        if path.relative_to(project_root / "src/fep_formal/formal").as_posix()
        == "composed.lean"
    )
    if len(paths) != 1:
        raise ValueError(
            "formal manifest must contain exactly one composed.lean aggregate module"
        )
    return paths[0]


def formal_aggregate_drift(project_root: Path) -> tuple[Path, ...]:
    """Return the canonical aggregate when it differs from its manifest."""
    path = _aggregate_path(Path(project_root))
    expected = render_formal_aggregate().encode("utf-8")
    return (
        ()
        if not path.is_symlink()
        and not path.parent.is_symlink()
        and path.is_file()
        and path.read_bytes() == expected
        else (path,)
    )


def write_formal_aggregate(project_root: Path) -> Path:
    """Materialize the canonical aggregate from the composition-leaf roster."""
    path = _aggregate_path(Path(project_root))
    write_projection_bytes(path, render_formal_aggregate().encode("utf-8"))
    return path


def formal_projection_pairs(project_root: Path) -> tuple[tuple[Path, Path], ...]:
    """Return canonical-resource/workspace-projection pairs in stable order."""
    root = Path(project_root)
    workspace = root / "lean" / "FepSketches"
    return tuple(
        (source, workspace / module.resource)
        for module, source in zip(
            FORMAL_MODULES,
            formal_resource_paths(project_root=root),
            strict=True,
        )
    )


def write_formal_projections(project_root: Path) -> tuple[Path, ...]:
    """Materialize exact resource bytes into the Lake workspace."""
    drift = formal_resource_manifest_drift(project_root)
    if drift:
        rendered = ", ".join(path.as_posix() for path in drift)
        raise ValueError(f"formal resource manifest is incomplete: {rendered}")
    pairs = formal_projection_pairs(project_root)
    for _, target in pairs:
        if target.is_symlink() or target.parent.is_symlink():
            raise ValueError(f"refusing symlinked projection: {target}")
    for source, target in pairs:
        write_projection_bytes(target, source.read_bytes())
    return tuple(target for _, target in pairs)


def formal_projection_drift(project_root: Path) -> tuple[Path, ...]:
    """Return missing or byte-stale workspace projections."""
    root = Path(project_root)
    manifest_drift = formal_resource_manifest_drift(root)
    projection_drift = tuple(
        target
        for source, target in formal_projection_pairs(root)
        if source.is_file()
        and (
            target.is_symlink()
            or target.parent.is_symlink()
            or not target.is_file()
            or target.read_bytes() != source.read_bytes()
        )
    )
    return (*manifest_drift, *projection_drift)
