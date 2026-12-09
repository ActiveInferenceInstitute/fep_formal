"""Compile the finite decision modules and audit the axioms of their main results."""

from pathlib import Path

import pytest

from fep_formal.verification.formalism_audit import parse_axiom_output
from tests._support.lake import lake_executable
from tests._support.lean_runner import run_lake_lean_probe

ROOT = Path(__file__).resolve().parents[1]
SOURCE_DIR = ROOT / "specs" / "finite-map-information"

# Compile the shared module before its importers. Each list is independent of
# the Lean source so a removed or renamed axiom query fails the audit.
AUDITED_MODULES = (
    (
        "FiniteMAP",
        (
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
    ),
    (
        "GroupedDecision",
        (
            "FEP.GroupedDecision.rowLoss_poolCounts",
            "FEP.GroupedDecision.poolBlocks_preserves_mass",
            "FEP.GroupedDecision.groupedLoss_eq_blockwise",
            "FEP.GroupedDecision.fixedLoss_poolBlocks",
            "FEP.GroupedDecision.fineLoss_le_groupedLoss",
            "FEP.GroupedDecision.groupedLoss_le_erasedLoss",
            "FEP.GroupedDecision.gains_telescope",
            "FEP.GroupedDecision.fineLoss_eq_groupedLoss_iff",
            "FEP.GroupedDecision.groupedLoss_eq_erasedLoss_iff",
        ),
    ),
    (
        "RandomizedDecision",
        (
            "FEP.FiniteMAP.channelCost_rowLoss",
            "FEP.FiniteMAP.fineLoss_le_channelLoss",
            "FEP.FiniteMAP.fineLoss_eq_channelLoss_iff",
            "FEP.FiniteMAP.BinaryFourToOne.optimalLoss",
        ),
    ),
    (
        "ChannelComposition",
        (
            "FEP.FiniteMAP.FiniteChannel.compose_row_sum",
            "FEP.FiniteMAP.FiniteChannel.channelCost_compose",
            "FEP.FiniteMAP.FiniteChannel.sequential_loss_bounds",
            "FEP.FiniteMAP.FiniteChannel.quarter_flip_twice",
        ),
    ),
)


@pytest.mark.serial_lean
def test_finite_map_laws_compile(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    (tmp_path / "lean-toolchain").write_bytes(
        (ROOT / "lean" / "lean-toolchain").read_bytes()
    )
    # The importers must see the freshly compiled shared module.
    monkeypatch.setenv("LEAN_PATH", str(tmp_path))
    lake = lake_executable(missing="raise", context="finite decision proof tests")
    for module, expected in AUDITED_MODULES:
        result = run_lake_lean_probe(
            [
                "env",
                "lean",
                "-DwarningAsError=true",
                "-R",
                str(SOURCE_DIR),
                "-o",
                str(tmp_path / f"{module}.olean"),
                str(SOURCE_DIR / f"{module}.lean"),
            ],
            cwd=tmp_path,
            timeout_s=60,
            executable=lake,
        )
        assert result.returncode == 0, result.stdout + result.stderr
        axioms, errors = parse_axiom_output(result.stdout, expected=expected)
        assert not errors, errors
        for theorem, deps in axioms.items():
            assert set(deps) <= {"propext", "Quot.sound"}, (theorem, deps)
