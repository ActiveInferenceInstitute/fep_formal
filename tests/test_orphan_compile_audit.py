"""Check Lean reachability on small graphs and the real checkout.

The direct invocation tests record the compiler arguments without starting Lake.
"""

from __future__ import annotations

import importlib.util
import json
import shutil
import subprocess
import sys
from pathlib import Path
from types import ModuleType

import pytest

from fep_formal.catalogue.registry import BODIES, body_source_relative_paths
from fep_formal.formal import FORMAL_MODULES
from fep_formal.lean_source import (
    LEAN_IMPORT_RE,
    formal_import_graph,
    lean_code_without_comments,
    lean_import_modules,
    lean_module_source,
)
from tests._support.lake import lake_executable
from tests._support.lean_runner import run_lake_lean_probe

PROJECT_ROOT = Path(__file__).resolve().parent.parent


def _load_script() -> ModuleType:
    """Load ``docs/check_orphan_compiles.py`` as a fresh module."""
    spec = importlib.util.spec_from_file_location(
        "check_orphan_compiles",
        PROJECT_ROOT / "docs" / "check_orphan_compiles.py",
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def _write_module(root: Path, resource: str, imports: tuple[str, ...] = ()) -> Path:
    """Write one canonical formal module with the given import lines."""
    path = root / "src" / "fep_formal" / "formal" / resource
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(f"import {name}\n" for name in imports), encoding="utf-8")
    return path


def _write_fep_all(root: Path, imports: tuple[str, ...]) -> None:
    """Write the generated aggregate with the given import lines."""
    path = root / "lean" / "FepSketches" / "fep_all.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(f"import {name}\n" for name in imports), encoding="utf-8")


def _incident_fixture(root: Path) -> None:
    """The b5e6a9d/b85cfe0 shape: topic -> foundation chain plus orphans.

    ``posterior_convergence`` imports ``finite_posterior_learning`` (itself
    an orphan) which imports the manifested ``finite_probability``; nothing
    reachable from ``fep_all`` imports either of them, so both are orphans.
    """
    _write_fep_all(root, ("FepSketches.measure_bayes",))
    _write_module(
        root,
        "measure_bayes.lean",
        ("Mathlib.MeasureTheory.Measure.Probability", "FepSketches.finite_probability"),
    )
    _write_module(root, "finite_probability.lean", ("Mathlib.Tactic",))
    _write_module(
        root,
        "finite_posterior_learning.lean",
        ("FepSketches.finite_probability",),
    )
    _write_module(
        root,
        "posterior_convergence.lean",
        (
            "FepSketches.finite_posterior_learning",
            "Mathlib.Probability.Distributions.Gaussian.Fernique",
        ),
    )
    _write_module(root, "unrelated.lean")


def test_incident_shape_enumerates_posterior_convergence(tmp_path: Path) -> None:
    script = _load_script()
    _incident_fixture(tmp_path)

    assert script.orphan_modules(tmp_path) == (
        "finite_posterior_learning",
        "posterior_convergence",
        "unrelated",
    )


def test_closure_follows_multi_hop_foundation_chain(tmp_path: Path) -> None:
    script = _load_script()
    _write_fep_all(tmp_path, ("FepSketches.topic",))
    _write_module(tmp_path, "topic.lean", ("FepSketches.foundation",))
    _write_module(tmp_path, "foundation.lean", ("Mathlib.Tactic",))
    _write_module(tmp_path, "orphan.lean")

    assert script.orphan_modules(tmp_path) == ("orphan",)


def test_dotted_composition_import_traverses_subdirectory(tmp_path: Path) -> None:
    script = _load_script()
    _write_fep_all(tmp_path, ("FepSketches.aggregate",))
    _write_module(tmp_path, "aggregate.lean", ("FepSketches.compositions.core",))
    _write_module(tmp_path, "compositions/core.lean", ("FepSketches.fep_all",))
    _write_module(tmp_path, "composed.lean")

    # The cycle through the aggregate terminates and the nested leaf is reached.
    assert script.orphan_modules(tmp_path) == ("composed",)


def test_public_family_chain_and_nested_orphans(tmp_path: Path) -> None:
    script = _load_script()
    _write_fep_all(tmp_path, ())
    aggregate = tmp_path / script.FEP_ALL_PATH
    aggregate.write_text(
        "module\npublic import FepSketches.families.topic\n", encoding="utf-8"
    )
    families = aggregate.parent / "families"
    families.mkdir()
    (families / "topic.lean").write_text(
        "module\n"
        "/- block /- nested -/\npublic import FepSketches.shadow\n-/\n"
        "public\tmeta import FepSketches.left.core\n"
        "public import FepSketches.left.core\n"
        "import all FepSketches.foundation\n"
        "-- import FepSketches.right.core\n"
        'def s := "import FepSketches.orphan"\n',
        encoding="utf-8",
    )
    _write_module(
        tmp_path, "left/core.lean", ("FepSketches.fep_all", "FepSketches.deeper")
    )
    _write_module(tmp_path, "deeper.lean")
    _write_module(tmp_path, "foundation.lean")
    _write_module(tmp_path, "shadow.lean")
    _write_module(tmp_path, "right/core.lean")
    _write_module(tmp_path, "orphan.lean")
    assert script.import_closure(aggregate, tmp_path / script.FORMAL_DIR) == {
        "left.core",
        "deeper",
        "foundation",
    }
    assert script.orphan_modules(tmp_path) == ("orphan", "right.core", "shadow")


def test_unknown_import_is_fatal_even_outside_the_aggregate(tmp_path: Path) -> None:
    script = _load_script()
    _write_fep_all(tmp_path, ())
    _write_module(tmp_path, "isolated.lean", ("FepSketches.missing",))
    # No canonical source exists. An unowned workspace file cannot replace it.
    (tmp_path / "lean/FepSketches/missing.lean").write_text(
        "module\n", encoding="utf-8"
    )
    with pytest.raises(ValueError, match=r"unknown FepSketches\.missing"):
        script.orphan_modules(tmp_path)


def test_checkout_plan_lists_every_source_and_resolves_real_families(
    capsys: pytest.CaptureFixture[str],
) -> None:
    script = _load_script()
    assert script.main(["--root", str(PROJECT_ROOT), "--dry-run"]) == 0
    out = capsys.readouterr().out
    orphans = set(script.orphan_modules(PROJECT_ROOT))
    reachable = script.import_closure(
        PROJECT_ROOT / script.FEP_ALL_PATH, PROJECT_ROOT / script.FORMAL_DIR
    )
    # Independent snapshot from Lean's header parser. Review both counts
    # alongside the native comparison when the import graph changes.
    assert (len(reachable), len(orphans)) == (31, 86)
    planned = set(formal_import_graph(PROJECT_ROOT).dependencies("FepSketches.fep_all"))
    assert {m.lean_module for m in FORMAL_MODULES if m.lean_module in planned} == {
        f"FepSketches.{key}" for key in reachable
    }
    assert orphans.isdisjoint(reachable)
    assert "finite_probability" in reachable
    assert {
        "posterior_convergence",
        "compositions.h3_case_study",
        "compositions.finite_policy_action",
        "generalized_inference",
        "state_resolution",
        "compositions.portfolio_target",
    } <= orphans
    assert (
        f"orphaned formal modules outside fep_all's import closure: {len(orphans)}"
        in out
    )
    assert f"formal modules imported by fep_all: {len(reachable)}" in out
    assert "compiled warning-free" not in out
    assert {m.lean_module for m in FORMAL_MODULES} == {
        f"FepSketches.{key}" for key in reachable | orphans
    }
    for module in FORMAL_MODULES:
        label = f"{module.lean_module} (src/fep_formal/formal/{module.resource})"
        assert out.count(label) == 1


@pytest.mark.serial_lean
def test_import_inventory_matches_lean_headers(tmp_path: Path) -> None:
    """Compare all direct edges and visibility modes with the pinned parser."""
    root = PROJECT_ROOT / "lean"
    workspace = root / "FepSketches"
    paths = sorted(workspace.rglob("*.lean"))
    plan = formal_import_graph(PROJECT_ROOT)
    assert {workspace / m.resource for m in FORMAL_MODULES} <= set(paths)
    coverage = json.loads((PROJECT_ROOT / "docs/formalism-coverage.json").read_bytes())
    reported = {
        workspace / row["resource"]: row["imports"]
        for row in coverage["formal_modules"]
    }
    assert set(reported) == {workspace / m.resource for m in FORMAL_MODULES}
    assert len(coverage["formal_modules"]) == len(reported)
    topics = {r["id"]: r["imports"] for r in coverage["topics"]}
    assert len(coverage["topics"]) == len(topics)
    assert topics.keys() == BODIES.keys()
    for topic, body in BODIES.items():
        path = tmp_path / (topic + ".lean")
        path.write_text(lean_module_source(body), encoding="utf-8")
        paths.append(path)
        reported[path] = topics[topic]

    result = run_lake_lean_probe(
        ["env", "lean", "--deps-json", *map(str, paths)],
        cwd=root,
        executable=lake_executable(missing="raise", context="import header comparison"),
    )
    assert result.returncode == 0, result.stderr
    for path, parsed in zip(paths, json.loads(result.stdout)["imports"], strict=True):
        assert not parsed["errors"], (path, parsed["errors"])
        header = parsed["result"]
        assert header["isModule"], path
        imports = header["imports"]
        # Lean inserts an ordinary Init import and a meta Init import. Keep
        # any explicit Init commands after those two, e.g. in gnn_document.
        assert [(i["module"], i["isMeta"]) for i in imports[:2]] == [
            ("Init", False),
            ("Init", True),
        ], path
        source = path.read_text(encoding="utf-8")
        parsed_commands = [
            (i["module"], i["isExported"], i["isMeta"], i["importAll"])
            for i in imports[2:]
        ]
        commands = [
            (
                m[0].split()[-1],
                bool(m["public"]),
                bool(m["meta"]),
                m[0].split()[-2] == "all",
            )
            for m in LEAN_IMPORT_RE.finditer(lean_code_without_comments(source))
        ]
        assert commands == parsed_commands, path
        targets = tuple(dict.fromkeys(i["module"] for i in imports[2:]))
        assert lean_import_modules(source) == targets, path
        if path.is_relative_to(workspace):
            name = ".".join(path.relative_to(root).with_suffix("").parts)
            assert plan.direct[name] == tuple(
                sorted(
                    target for target in targets if target.startswith("FepSketches.")
                )
            ), path
        if path in reported:
            assert reported[path] == list(targets), path


def test_main_compiles_every_canonical_file_from_lean_dir(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    script = _load_script()
    recorded: list[tuple[Path, Path]] = []

    def fake_run(lean_dir: Path, source: Path) -> subprocess.CompletedProcess[str]:
        recorded.append((lean_dir, source))
        return subprocess.CompletedProcess(args=[], returncode=0, stdout="", stderr="")

    monkeypatch.setattr(script, "_lake_env_lean", fake_run)
    assert script.main(["--root", str(PROJECT_ROOT)]) == 0
    out = capsys.readouterr().out
    assert recorded == [
        (PROJECT_ROOT / "lean", PROJECT_ROOT / script.FORMAL_DIR / module.resource)
        for module in sorted(FORMAL_MODULES, key=lambda m: m.lean_module)
    ]
    assert (
        f"all {len(FORMAL_MODULES)} canonical formal module(s) compiled warning-free"
        in out
    )


def test_lake_invocation_uses_env_lean_from_lean_dir(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    script = _load_script()
    calls: list[tuple[tuple[object, ...], dict[str, object]]] = []

    def fake_subprocess_run(
        *args: object, **kwargs: object
    ) -> subprocess.CompletedProcess[str]:
        calls.append((args, kwargs))
        return subprocess.CompletedProcess(args=[], returncode=0, stdout="", stderr="")

    monkeypatch.setattr(script.subprocess, "run", fake_subprocess_run)

    result = script._lake_env_lean(tmp_path / "lean", tmp_path / "x.lean")

    assert result.returncode == 0
    argv, kwargs = calls[0]
    assert argv[0] == ["lake", "env", "lean", str(tmp_path / "x.lean")]
    assert kwargs["cwd"] == tmp_path / "lean"


@pytest.mark.parametrize(
    ("resource", "code", "stdout", "stderr"),
    [
        (
            "posterior_convergence.lean",
            1,
            "error: unknown identifier 'ProbabilityMeasure'",
            "",
        ),
        ("finite_probability.lean", 1, "error: reachable file failed", ""),
        ("finite_probability.lean", 0, "warning: unused lemma", ""),
        ("compositions/h3_case_study.lean", 0, "", "warning: unused variable"),
    ],
)
def test_main_fails_closed_on_any_canonical_diagnostic(
    resource: str,
    code: int,
    stdout: str,
    stderr: str,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    script = _load_script()

    def fake_run(lean_dir: Path, source: Path) -> subprocess.CompletedProcess[str]:
        if source == PROJECT_ROOT / script.FORMAL_DIR / resource:
            return subprocess.CompletedProcess([], code, stdout, stderr)
        return subprocess.CompletedProcess([], 0, "", "")

    monkeypatch.setattr(script, "_lake_env_lean", fake_run)
    assert script.main(["--root", str(PROJECT_ROOT)]) == 1
    out = capsys.readouterr().out
    name = resource.removesuffix(".lean").replace("/", ".")
    assert f"FAIL FepSketches.{name}" in out
    assert (
        f"1 of {len(FORMAL_MODULES)} canonical formal module(s) failed to compile"
        in out
    )
    assert (stdout or stderr) in out


def _copy_project_inputs(tmp_path: Path) -> None:
    # A real package copy allows a fresh subprocess to test module caching.
    shutil.copytree(
        PROJECT_ROOT / "src/fep_formal",
        tmp_path / "src/fep_formal",
        ignore=shutil.ignore_patterns("__pycache__", "*.pyc"),
    )
    workspace = Path("lean/FepSketches")
    shutil.copytree(PROJECT_ROOT / workspace, tmp_path / workspace)


def test_changed_owner_after_import_rejects_stale_family(tmp_path: Path) -> None:
    _copy_project_inputs(tmp_path)
    owner = tmp_path / body_source_relative_paths()[0]
    check = PROJECT_ROOT / "docs/check_orphan_compiles.py"
    probe = f"""
from pathlib import Path
import runpy, sys
sys.path.insert(0, {str(tmp_path / "src")!r})
main = runpy.run_path({str(check)!r})["main"]
args = ["--root", {str(tmp_path)!r}, "--dry-run"]
assert main(args) == 0
owner = Path({str(owner)!r})
owner.write_bytes(owner.read_bytes() + b"\\nraise RuntimeError('changed owner executed')\\n")
assert main(args) == 1
"""
    result = subprocess.run(
        [sys.executable, "-I", "-B", "-c", probe],
        cwd=tmp_path,
        capture_output=True,
        text=True,
        check=True,
        timeout=90,
    )
    assert f"mismatched projection source: {owner.resolve()}" in result.stderr


def test_dry_run_checks_generated_and_canonical_inputs(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    script = _load_script()
    _copy_project_inputs(tmp_path)
    workspace = Path("lean/FepSketches")
    args = ["--root", str(tmp_path), "--dry-run"]
    assert script.main(args) == 0
    capsys.readouterr()
    family = next((tmp_path / workspace / "families").glob("*.lean"))
    for path in (
        tmp_path / body_source_relative_paths()[0],
        tmp_path / "src/fep_formal/formal/manifest.py",
        family,
        tmp_path / script.FORMAL_DIR / "generalized_inference.lean",
        tmp_path / workspace / "compositions/h3_case_study.lean",
    ):
        original = path.read_bytes()
        path.unlink()
        assert script.main(args) == 1
        assert path.name in capsys.readouterr().err
        # The stale projection must fail even if only its Python owner changed.
        if path.suffix == ".py":
            path.write_bytes(
                original.replace(b"theorem ", b"lemma ", 1) + b"\n# changed\n"
            )
        else:
            path.write_bytes(original + b"\n-- changed\n")
        assert script.main(args) == 1
        assert path.name in capsys.readouterr().err
        path.write_bytes(original)


def test_main_fails_closed_without_fep_all(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    script = _load_script()
    (tmp_path / "src" / "fep_formal" / "formal").mkdir(parents=True)

    code = script.main(["--root", str(tmp_path)])
    captured = capsys.readouterr()

    assert code == 1
    assert "fep_all aggregate not found" in captured.err
