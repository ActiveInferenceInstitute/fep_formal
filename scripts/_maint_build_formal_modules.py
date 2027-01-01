#!/usr/bin/env python3
"""Project packaged Lean modules or plan local dependencies without writing."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from fep_formal.catalogue.generation import check_or_write
from fep_formal.catalogue.registry import BODY_MODULE_MANIFEST
from fep_formal.formal import (
    formal_aggregate_drift,
    formal_module_imports,
    formal_projection_drift,
    formal_resource_relative_paths,
    write_formal_aggregate,
    write_formal_projections,
)
from fep_formal.lean_source import formal_import_graph


def _drift(root: Path) -> tuple[Path, ...]:
    return (*formal_aggregate_drift(root), *formal_projection_drift(root))


def _write(root: Path) -> tuple[Path, ...]:
    return (write_formal_aggregate(root), *write_formal_projections(root))


def _targets(modules: tuple[str, ...], selectors: list[str]) -> list[str]:
    """Resolve only exact roster spellings. Never open a user-supplied path."""
    aliases = {"lean/" + name.replace(".", "/") + ".lean": name for name in modules}
    for path, name in zip(
        formal_resource_relative_paths(), formal_module_imports(), strict=True
    ):
        aliases[path.as_posix()] = name
    for owner in BODY_MODULE_MANIFEST:
        name = aliases[owner.lean_projection_relative_path]
        aliases[owner.source_relative_path] = name
        aliases.update(dict.fromkeys(owner.bodies, name))
    return sorted({aliases.get(key, key) for key in selectors})


def _plan(
    root: Path, selectors: list[str], *, compact: bool = False
) -> dict[str, object]:
    graph = formal_import_graph(root)
    targets = _targets(graph.order, selectors)
    plan: dict[str, object] = {
        "targets": targets,
        "dependencies": graph.dependencies(targets),
        "affected": graph.affected(targets),
        "module_count": len(graph.order),
        "edge_count": sum(map(len, graph.direct.values())),
    }
    if not compact:
        plan.update(direct=dict(graph.direct), reverse=dict(graph.reverse))
    return plan


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="Check projection freshness")
    mode.add_argument(
        "--plan",
        action="extend",
        nargs="+",
        metavar="TARGET",
        help=(
            "Print a JSON dry run for FepSketches.MODULE names, exact repository-relative "
            "source or projection paths, or fep-NNN topic IDs. Topics select their "
            "family module. Both closures include the targets, prerequisites first. "
            "No projections are written and no Lean compilation runs."
        ),
    )
    parser.add_argument(
        "--compact", action="store_true", help="Omit the two adjacency maps from --plan"
    )
    args = parser.parse_args()
    if args.compact and args.plan is None:
        parser.error("--compact requires --plan")
    root = Path(__file__).resolve().parents[1]
    if args.plan is not None:
        try:
            plan = _plan(root, args.plan, compact=args.compact)
        except (OSError, ValueError) as error:
            parser.error(str(error))
        print(json.dumps(plan, sort_keys=True, indent=2))
        return 0
    return check_or_write(
        root,
        _drift,
        _write,
        "formal Lean workspace projections are current",
        check=args.check,
    )


if __name__ == "__main__":
    raise SystemExit(main())
