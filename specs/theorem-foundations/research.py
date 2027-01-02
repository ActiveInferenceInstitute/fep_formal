"""Compile independent research modules without writing into any source tree."""

from __future__ import annotations

import re
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from pathlib import Path

from fep_formal.lean_source import lean_import_modules
from fep_formal.verification._subprocess import run_process_group


def omission(path: Path) -> str | None:
    if path.as_posix() == "specs/theorem-foundations/Inventory.lean":
        return "inventory driver"
    if "done" in path.parts or "evidence" in path.parts or "output" in path.parts:
        return "archived evidence"
    if any(part.startswith("gnn_output") for part in path.parts):
        return "retained generator output"
    if path.name.endswith(".template.lean"):
        return "uninstantiated template"
    if "spikes" in path.parts and path.name.lower().startswith("reject"):
        return "expected rejection"
    return None


def modules(paths: list[Path]) -> dict[str, Path]:
    """Use actual local import names, isolating otherwise colliding consumers."""
    result = {}
    for p in sorted(paths):
        if omission(p):
            continue
        if p.parent.name in {"FepPolicy", "CascadiaGeo"}:
            name = f"{p.parent.name}.{p.stem}"
        elif (
            p.stem in {"Audit", "probe_asymmetric", "probe_symmetric"}
            or p.as_posix() == "specs/ontology-bridge/Controls.lean"
            or not p.stem.isidentifier()
        ):
            name = "Consumer_" + re.sub("[^A-Za-z0-9]", "_", str(p.with_suffix("")))
        else:
            name = p.stem
        if name in result:
            raise ValueError(f"duplicate research module {name}: {p}, {result[name]}")
        result[name] = p
    return result


def dependencies(paths: dict[str, Path]) -> dict[str, list[str]]:
    graph = {}
    for name, p in paths.items():
        local = []
        for i in lean_import_modules(p.read_text(encoding="utf-8"), strict=True):
            if i.split(".")[0] in {
                "FepSketches",
                "Lean",
                "Mathlib",
                "Init",
                "Std",
                "Batteries",
            }:
                continue
            if i not in paths:
                raise ValueError(f"unknown local import {i} in {p}")
            local.append(i)
        graph[name] = local
    return graph


def compile_research(
    paths: dict[str, Path], stage: Path, lean: str, env: dict[str, str]
) -> None:
    """Use separate module names for the standalone probes. Never modify their bytes."""
    graph = dependencies(paths)
    sorter = TopologicalSorter(graph)
    sorter.prepare()
    failed: set[str] = set()

    def build(name: str) -> str:
        p = paths[name]
        staged = Path(*name.split(".")).with_suffix(".lean")
        (stage / staged).parent.mkdir(parents=True, exist_ok=True)
        (stage / staged).write_bytes(p.read_bytes())
        result = run_process_group(
            [
                lean,
                "-DwarningAsError=true",
                "-o",
                str(staged.with_suffix(".olean")),
                str(staged),
            ],
            cwd=stage,
            env={**env, "LEAN_NUM_THREADS": "1"},
            timeout=300,
            check=False,
        )
        if result.returncode:
            return f"failed {name}\n{result.stdout}{result.stderr}"
        return ""

    # Each wave sees only completed prerequisites. Bound both memory use and
    # concurrency on a shared runner and emit diagnostics in stable order.
    completed = 0
    with ThreadPoolExecutor(max_workers=2) as pool:
        while sorter.is_active():
            wave = sorted(sorter.get_ready())
            ready = []
            for name in wave:
                if failed.intersection(graph[name]):
                    failed.add(name)
                    print(f"blocked {paths[name]}", flush=True)
                    completed += 1
                else:
                    ready.append(name)
            for name, error in zip(ready, pool.map(build, ready), strict=True):
                completed += 1
                print(f"[{completed}/{len(paths)}] {paths[name]}", flush=True)
                if error:
                    failed.add(name)
                    print(error, flush=True)
            sorter.done(*wave)
    if failed:
        raise ValueError(f"research compilation failed: {sorted(failed)}")
