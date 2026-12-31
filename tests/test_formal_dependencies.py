"""Source-only local build plans, including the generated family boundary."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from fep_formal.catalogue.registry import BODY_MODULE_MANIFEST
from fep_formal.formal import (
    FormalModuleRole,
    formal_module_imports,
    formal_projection_pairs,
    formal_resource_relative_paths,
)
from fep_formal.lean_source import (
    LeanImportGraph,
    formal_import_graph,
    lean_dependency_order,
    lean_import_modules,
)

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/_maint_build_formal_modules.py"
COMPOSED = "FepSketches.composed"
CATALOGUE = "FepSketches.fep_all"
PORTFOLIO = "FepSketches.compositions.portfolio_target"


def test_imports_mask_literals_follow_modifiers_and_preserve_first_use() -> None:
    assert lean_import_modules(
        "module\n"
        "-- import FepSketches.Line\n"
        "/- /- public import FepSketches.Nested -/\nimport FepSketches.Outer\n-/\n"
        'def demo := "first line\nimport FepSketches.String\nescaped: \\" here\n"\n'
        'def raw := r##"a quote "\nimport FepSketches.Raw\n"##\n'
        "def «import» := 42\n"
        "  public\tmeta\timport Lean.Tactic -- trailing comment\r\n"
        "/- prefix -/ public import FepSketches.Z\n"
        "import all FepSketches.Z\n"
        "meta import /- in command -/ FepSketches.M\n"
        "import all FepSketches.A\n"
        "import Mathlib.Data.Nat.Basic\n"
        "import FepSketchesRelated.other\n"
    ) == (
        "Lean.Tactic",
        "FepSketches.Z",
        "FepSketches.M",
        "FepSketches.A",
        "Mathlib.Data.Nat.Basic",
        "FepSketchesRelated.other",
    )


@pytest.mark.parametrize(
    "command",
    (
        "import",
        "public import all",
        "public import all FepSketches.A",
        "public meta import all FepSketches.A",
        "module import FepSketches.A",
        "public import FepSketches.Bad.Path.",
        "meta import FepSketches..Bad",
        "import FepSketches.one FepSketches.two",
        "import FepSketches/one.lean",
        "import «FepSketches».one",
        "import ../FepSketches.two",
        "private import FepSketches.A",
    ),
)
def test_unsupported_command_identifies_owner_and_line(command: str) -> None:
    with pytest.raises(
        ValueError, match="FepSketches.A: unsupported Lean import at line 2"
    ):
        LeanImportGraph.from_sources({"FepSketches.A": "module\n" + command})


def test_closed_inventory_fails_outside_selected_closure() -> None:
    with pytest.raises(ValueError, match="invalid local Lean module"):
        LeanImportGraph.from_sources({"FepSketches/Bad.lean": ""})
    with pytest.raises(
        ValueError, match="FepSketches.B: unknown local Lean import FepSketches.C"
    ):
        LeanImportGraph.from_sources(
            {"FepSketches.A": "", "FepSketches.B": "import all FepSketches.C"}
        )
    with pytest.raises(ValueError, match="unknown local Lean import FepSketches$"):
        LeanImportGraph.from_sources({"FepSketches.A": "public import FepSketches"})
    graph = LeanImportGraph.from_sources(
        {"FepSketches.A": "import FepSketchesRelated.X"}
    )
    assert graph.direct["FepSketches.A"] == ()
    for resolve in (graph.dependencies, graph.affected):
        with pytest.raises(ValueError, match="unknown Lean target: A, B"):
            resolve(["B", "FepSketches.A", "A", "B"])


@pytest.mark.parametrize("aggregate", [COMPOSED, CATALOGUE])
def test_whole_aggregates_are_targets_only(aggregate: str) -> None:
    sources = {aggregate: "", "FepSketches.A": f"public meta import {aggregate}"}
    with pytest.raises(
        ValueError, match=f"FepSketches.A: forbidden aggregate import {aggregate}"
    ):
        LeanImportGraph.from_sources(sources)


@pytest.mark.parametrize(
    ("direct", "path"),
    [
        ({"x": ["x"]}, "x -> x"),
        ({"d": ["a"], "a": ["z"], "z": ["m"], "m": ["a"]}, "a -> z -> m -> a"),
    ],
)
def test_cycle_path_follows_import_direction(
    direct: dict[str, list[str]], path: str
) -> None:
    with pytest.raises(ValueError) as error:
        lean_dependency_order(direct)
    assert str(error.value) == "cyclic formal Lean imports: " + path


def test_stack_safe_ten_thousand_chain_and_deep_cycle() -> None:
    names = [f"FepSketches.N{i:05}" for i in range(10_000)]
    sources = {
        name: f"public import {names[i + 1]}" if i + 1 < len(names) else ""
        for i, name in enumerate(names)
    }
    graph = LeanImportGraph.from_sources(sources)
    assert graph.order == tuple(reversed(names))
    assert graph.dependencies(names[0]) == graph.order == graph.affected(names[-1])
    assert graph.dependencies([names[-1]]) == (names[-1],)
    assert graph.affected([names[0]]) == (names[0],)
    sources[names[-1]] = f"import {names[0]}"
    with pytest.raises(ValueError) as error:
        LeanImportGraph.from_sources(sources)
    assert str(error.value) == "cyclic formal Lean imports: " + " -> ".join(
        [*names, names[0]]
    )


def test_ten_thousand_node_diamonds_deduplicate_paths() -> None:
    # 3333 successive diamonds have exponentially many paths but only 13332 edges.
    first = "FepSketches.Head"
    sources = {first: ""}
    prev = first
    for number in range(3333):
        left, right, join = (f"FepSketches.{letter}{number}" for letter in "LRJ")
        sources[left] = sources[right] = f"import {prev}"
        sources[join] = f"import {right}\npublic import {left}\nimport all {left}"
        prev = join
    graph = LeanImportGraph.from_sources(sources)
    assert len(graph.order) == len(set(graph.order)) == 10_000
    assert sum(map(len, graph.direct.values())) == 13_332
    assert graph.affected(first) == graph.order == graph.dependencies(prev)
    assert graph == LeanImportGraph.from_sources(dict(reversed(sources.items())))
    assert graph.direct[prev] == (left, right)
    assert graph.reverse[first] == ("FepSketches.L0", "FepSketches.R0")
    assert graph.affected([right, left, left]) == (left, right, prev)
    assert graph.dependencies([right, left]) == graph.order[:-1]
    assert graph.dependencies([]) == graph.affected([]) == ()


def test_real_graph_connects_manifest_to_every_generated_family() -> None:
    graph = formal_import_graph(ROOT)
    families = {
        ".".join(
            Path(entry.lean_projection_relative_path)
            .relative_to("lean")
            .with_suffix("")
            .parts
        )
        for entry in BODY_MODULE_MANIFEST
    }
    assert set(graph.order) == set(formal_module_imports()) | families | {CATALOGUE}
    assert set(graph.direct[CATALOGUE]) == families
    assert set(graph.direct[COMPOSED]) == set(
        formal_module_imports(FormalModuleRole.COMPOSITION)
    )
    assert not graph.reverse[COMPOSED] and not graph.reverse[CATALOGUE]
    rank = {name: index for index, name in enumerate(graph.order)}
    edges = {(name, dep) for name in graph.order for dep in graph.direct[name]}
    assert edges == {
        (user, name) for name in graph.order for user in graph.reverse[name]
    }
    assert all(rank[dep] < rank[name] for name, dep in edges)
    for name, imports in graph.direct.items():
        path = (ROOT / "lean").joinpath(*name.split(".")).with_suffix(".lean")
        actual = lean_import_modules(path.read_text(encoding="utf-8"))
        assert imports == tuple(
            sorted(dep for dep in actual if dep.startswith("FepSketches."))
        )
    assert "FepSketches.temporal_inference" in graph.dependencies(CATALOGUE)
    assert "FepSketches.families.temporal_inference" in graph.affected(
        "FepSketches.temporal_inference"
    )
    assert "FepSketches.finite_probability" in graph.dependencies(PORTFOLIO)
    assert CATALOGUE not in graph.dependencies(PORTFOLIO)
    assert graph.affected(PORTFOLIO) == (PORTFOLIO, COMPOSED)
    h3 = "FepSketches.compositions.h3_case_study"
    assert graph.direct[h3 + "_cost_feedback"].count(h3 + "_path_information") == 1
    assert h3 in graph.affected(h3 + "_model_control")


def test_plan_tracks_canonical_edits_before_regeneration(tmp_path: Path) -> None:
    for resource in formal_resource_relative_paths():
        target = tmp_path / resource
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((ROOT / resource).read_bytes())

    new_import = "FepSketches.compositions.portfolio_calibration"
    owner = tmp_path / "src/fep_formal/formal/compositions/portfolio_target.lean"
    updated = owner.read_text(encoding="utf-8").replace(
        "module\n", f"module\npublic import {new_import}\n", 1
    )
    owner.write_text(updated, encoding="utf-8")
    graph = formal_import_graph(tmp_path)
    assert new_import in graph.direct[PORTFOLIO]
    assert PORTFOLIO in graph.affected(new_import)
    assert PORTFOLIO in graph.dependencies(COMPOSED)
    assert not (tmp_path / "lean").exists()

    owner.unlink()
    with pytest.raises(ValueError, match=r"manifest drift: .*portfolio_target\.lean"):
        formal_import_graph(tmp_path)


def _run(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", str(SCRIPT), *args],
        cwd=ROOT,
        text=True,
        capture_output=True,
        timeout=60,
        check=False,
    )


def test_cli_plan_is_deterministic_and_does_not_touch_projections() -> None:
    def versions() -> dict[Path, int]:
        paths = [path for pair in formal_projection_pairs(ROOT) for path in pair]
        paths.extend(
            ROOT / entry.lean_projection_relative_path for entry in BODY_MODULE_MANIFEST
        )
        paths.append(ROOT / "lean/FepSketches/fep_all.lean")
        return {path: path.stat().st_mtime_ns for path in paths}

    before = versions()
    result = _run("--plan", PORTFOLIO, CATALOGUE, PORTFOLIO)
    repeat = _run(
        "--plan",
        "lean/FepSketches/fep_all.lean",
        "--plan",
        "src/fep_formal/formal/compositions/portfolio_target.lean",
    )
    assert result.returncode == 0, result.stderr
    assert repeat.returncode == 0, repeat.stderr
    assert repeat.stdout == result.stdout
    assert versions() == before
    plan = json.loads(result.stdout)
    assert plan["targets"] == sorted([PORTFOLIO, CATALOGUE])
    assert set(plan["affected"]) == {PORTFOLIO, COMPOSED, CATALOGUE}
    assert plan["module_count"] == len(plan["direct"]) == len(plan["reverse"])
    assert plan["edge_count"] == sum(map(len, plan["direct"].values()))
    assert "FepSketches.compositions.portfolio_control" in plan["direct"][PORTFOLIO]
    assert "FepSketches.finite_probability" in plan["dependencies"]
    assert COMPOSED not in plan["dependencies"]


def test_compact_plan_resolves_topic_family_and_formal_owners() -> None:
    result = _run(
        "--compact",
        "--plan",
        "fep-001",
        "fep-002",
        "src/fep_formal/catalogue/bodies/temporal_inference.py",
        "lean/FepSketches/families/controlled_markov.lean",
        "lean/FepSketches/compositions/portfolio_target.lean",
        "src/fep_formal/formal/composed.lean",
        "FepSketches.temporal_inference",
    )
    assert result.returncode == 0, result.stderr
    plan = json.loads(result.stdout)
    assert set(plan) == {
        "targets",
        "affected",
        "dependencies",
        "module_count",
        "edge_count",
    }
    assert plan["targets"] == sorted(
        [
            "FepSketches.families.core_free_energy",
            "FepSketches.families.temporal_inference",
            "FepSketches.families.controlled_markov",
            PORTFOLIO,
            COMPOSED,
            "FepSketches.temporal_inference",
        ]
    )
    assert CATALOGUE in plan["affected"]
    assert "FepSketches.controlled_markov" in plan["dependencies"]
    assert set(plan["targets"]) <= set(plan["dependencies"]) & set(plan["affected"])


def test_cli_never_falls_through_to_writing_on_bad_arguments() -> None:
    for args, diagnostic in (
        (("--compact",), "--compact requires --plan"),
        (("--compact", "--check"), "--compact requires --plan"),
        (("--plan",), "expected at least one argument"),
        (("--check", "--plan", CATALOGUE), "not allowed with argument"),
    ):
        result = _run(*args)
        assert result.returncode == 2
        assert diagnostic in result.stderr and not result.stdout

    invalid = [
        "FepSketches.Missing",
        "fep-999",
        "fep-1",
        str(ROOT / "lean/FepSketches/composed.lean"),
        "./lean/FepSketches/composed.lean",
        "lean/FepSketches/../FepSketches/composed.lean",
        "src/fep_formal/formal/manifest.py",
        "src/fep_formal/catalogue/bodies/not_a_family.py",
    ]
    result = _run("--plan", PORTFOLIO, *invalid, "--compact")
    assert result.returncode == 2
    assert not result.stdout
    assert "unknown Lean target: " + ", ".join(sorted(invalid)) in result.stderr
