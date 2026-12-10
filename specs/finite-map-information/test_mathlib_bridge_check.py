"""Failure paths for the native empirical-risk axiom audit and workspace selection."""

from pathlib import Path

import check_mathlib_bridge as bridge
import pytest


def test_audit_rejects_missing_records_and_extra_axioms() -> None:
    module = "MathlibBayesRisk"
    records = [
        f"'FEP.EmpiricalDecision.{name}' depends on axioms: [propext, Quot.sound]"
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
    bridge.check_project_sources(alternate)
    (alternate / "FepSketches" / "foundation.lean").write_text("def n := 0\n")
    with pytest.raises(ValueError, match="foundation.lean"):
        bridge.check_project_sources(alternate)
