"""Run the decision bridge compiler in the project's prepared native CI lane."""

import runpy
from pathlib import Path

import pytest

from tests._support.lake import lake_executable

CHECKER = (
    Path(__file__).resolve().parents[1]
    / "specs"
    / "finite-map-information"
    / "check_mathlib_bridge.py"
)


@pytest.mark.serial_lean
def test_native_empirical_decision_bridge(monkeypatch: pytest.MonkeyPatch) -> None:
    lake = lake_executable(missing="raise", context="native empirical decision bridges")
    monkeypatch.setenv("FEP_FORMAL_LAKE_EXE", lake)
    runpy.run_path(str(CHECKER))["check"]()
