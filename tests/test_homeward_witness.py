"""Check Homeward's transcription in ordinary CI and its Lean proof in the serial lane."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from tests._support.lake import lake_executable
from tests._support.lean_runner import run_lean_compile_probe

ROOT = Path(__file__).resolve().parents[1]
SLICE = ROOT / "specs" / "cascadia-experiments"


def test_homeward_exact_transcription() -> None:
    result = subprocess.run(
        [sys.executable, str(SLICE / "verify_homeward.py")],
        cwd=ROOT,
        check=True,
        text=True,
        capture_output=True,
        timeout=30,
    )
    record = json.loads(result.stdout)
    assert record["compiled"] is False
    assert "Homeward.lean" in record["files"]


@pytest.mark.serial_lean
def test_homeward_native_theorems() -> None:
    result = run_lean_compile_probe(
        SLICE / "Homeward.lean",
        cwd=ROOT / "lean",
        timeout_s=180,
        executable=lake_executable(missing="raise", context="Homeward finite models"),
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert "warning:" not in (result.stdout + result.stderr).lower()
