"""Failure paths for the native empirical-risk axiom audit and workspace selection."""

import subprocess
from pathlib import Path

import check_mathlib_bridge as bridge
import pytest


def test_audit_rejects_missing_records_and_extra_axioms() -> None:
    module = "MathlibBayesRisk"
    records = [
        f"'{name}' depends on axioms: [propext, Quot.sound]"
        for name in bridge.BRIDGES[module]
    ]
    bridge.audit(module, "\n".join(records))
    with pytest.raises(ValueError, match="missing axiom evidence"):
        bridge.audit(module, "\n".join(records[:-1]))
    with pytest.raises(ValueError, match="sorryAx"):
        bridge.audit(module, "\n".join(records).replace("propext", "sorryAx", 1))


def test_alternate_workspace_requires_matching_transitive_sources(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root, alternate = tmp_path / "current", tmp_path / "other"
    monkeypatch.setattr(bridge, "LEAN_ROOT", root)
    for directory in (root, alternate):
        owners = directory / "FepSketches"
        owners.mkdir(parents=True)
        (owners / "decision_risk.lean").write_text(
            "public import FepSketches.foundation\n"
        )
        (owners / "foundation.lean").write_text("def n := 1\n")
    (root / "FepSketches" / "unrelated.lean").write_text("def other := 1\n")
    imports = ("FepSketches.decision_risk",)
    bridge.check_project_sources(alternate, imports)
    (alternate / "FepSketches" / "foundation.lean").write_text("def n := 0\n")
    with pytest.raises(ValueError, match="foundation.lean"):
        bridge.check_project_sources(alternate, imports)


def test_package_allows_build_outputs_but_rejects_tracked_edits(tmp_path: Path) -> None:
    def git(*args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=tmp_path, text=True).strip()

    git("init", "--quiet")
    source = tmp_path / "Package.lean"
    source.write_text("def n := 1\n")
    git("add", "Package.lean")
    git(
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.invalid",
        "commit",
        "-qm",
        "Pin",
    )
    pin = git("rev-parse", "HEAD")
    (tmp_path / "Package.olean").touch()
    bridge.check_package(tmp_path, pin)
    source.write_text("def n := 2\n")
    with pytest.raises(ValueError, match="tracked changes"):
        bridge.check_package(tmp_path, pin)
    git("add", "Package.lean")
    with pytest.raises(ValueError, match="tracked changes"):
        bridge.check_package(tmp_path, pin)
