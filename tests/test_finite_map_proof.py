"""Compile finite MAP and minimum-loss decision laws and audit their proof dependencies."""

from pathlib import Path

import pytest

from fep_formal.verification.formalism_audit import parse_axiom_output
from tests._support.lake import lake_executable
from tests._support.lean_runner import run_lake_lean_probe

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "specs" / "finite-map-information" / "FiniteMAP.lean"


@pytest.mark.serial_lean
def test_finite_map_laws_compile(tmp_path: Path) -> None:
    # Select the project toolchain with elan while keeping this Std-only probe
    # independent of the main workspace's Mathlib build products.
    (tmp_path / "lean-toolchain").write_bytes(
        (ROOT / "lean" / "lean-toolchain").read_bytes()
    )
    result = run_lake_lean_probe(
        ["env", "lean", "-DwarningAsError=true", str(SOURCE)],
        cwd=tmp_path,
        timeout_s=60,
        executable=lake_executable(missing="raise", context="finite MAP proof tests"),
    )
    assert result.returncode == 0, result.stdout + result.stderr
    axioms, errors = parse_axiom_output(
        result.stdout,
        expected=(
            "FEP.FiniteMAP.policy_le_observed",
            "FEP.FiniteMAP.erased_eq_observed_iff",
            "FEP.FiniteMAP.coarsened_le_fine",
            "FEP.FiniteMAP.coarsened_eq_fine_iff",
            "FEP.FiniteMAP.observedLoss_le_policy",
            "FEP.FiniteMAP.observedLoss_le_erasedLoss",
            "FEP.FiniteMAP.observedLoss_eq_fixedLoss_iff",
            "FEP.FiniteMAP.observedLoss_eq_erasedLoss_iff",
            "FEP.FiniteMAP.fineLoss_le_coarsenedLoss",
            "FEP.FiniteMAP.fineLoss_eq_coarsenedLoss_iff",
            "FEP.FiniteMAP.zeroOne_observedLoss_add_observedCorrect",
            "FEP.FiniteMAP.zeroOne_erasedLoss_add_erasedCorrect",
            "FEP.FiniteMAP.zeroOne_loss_reduction_eq_correct_gain",
            "FEP.FiniteMAP.zeroOne_common_action_iff",
        ),
    )
    assert not errors, errors
    for theorem, deps in axioms.items():
        assert set(deps) <= {"propext", "Quot.sound"}, (theorem, deps)
