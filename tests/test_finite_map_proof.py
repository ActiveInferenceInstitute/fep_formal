"""Compile the finite decision modules and audit the axioms of their main results."""

from pathlib import Path

import pytest

from fep_formal.verification.formalism_audit import parse_axiom_output
from tests._support.lake import lake_executable
from tests._support.lean_runner import run_lake_lean_probe

ROOT = Path(__file__).resolve().parents[1]
SOURCE_DIR = ROOT / "specs" / "finite-map-information"

# Only these rational results have choice paths outside well-founded recursion.
RATIONAL_RESULTS = (
    "FEP.EmpiricalRisk.atomWeight_nonneg",
    "FEP.EmpiricalRisk.atomWeights_sum_one",
    "FEP.EmpiricalRisk.expectedRisk_eq_countRisk",
    "FEP.EmpiricalRisk.fixed_expectedRisk",
    "FEP.EmpiricalRisk.optimal_expectedRisk",
    "FEP.EmpiricalRisk.optimal_expectedRisk_le_policy",
    "FEP.EmpiricalRisk.ticket_scale_cancel",
    "FEP.EmpiricalRisk.fixedRisk_throughChannel",
    "FEP.EmpiricalRisk.optimalRisk_le_channelRisk",
)

PAID_RATIONAL_RESULTS = (
    "FEP.FiniteMAP.PaidReading.Examples.fair_eighth",
    "FEP.FiniteMAP.PaidReading.Examples.lookahead_reversal",
    "FEP.FiniteMAP.PaidReading.Examples.interior_stop",
)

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
        "ReadingSchedule",
        (
            "FEP.FiniteMAP.ReadingSchedule.count_total",
            "FEP.FiniteMAP.ReadingSchedule.count_blanks",
            "FEP.FiniteMAP.ReadingSchedule.report_false_after_blanks_iff",
            "FEP.FiniteMAP.ReadingSchedule.optimal_loss",
            "FEP.FiniteMAP.ReadingSchedule.optimal_loss_repeat",
        ),
    ),
    (
        "PaidReading",
        (
            "FEP.FiniteMAP.PaidReading.scale_pos",
            "FEP.FiniteMAP.PaidReading.horizon_zero",
            "FEP.FiniteMAP.PaidReading.bellman",
            "FEP.FiniteMAP.PaidReading.value_le_score",
            "FEP.FiniteMAP.PaidReading.optimal_attains",
            "FEP.FiniteMAP.PaidReading.value_le_mixture",
            "FEP.FiniteMAP.PaidReading.both_attain_at_tie",
            "FEP.FiniteMAP.PaidReading.HalfErasure.expensive_value",
            "FEP.FiniteMAP.PaidReading.HalfErasure.cheap_value",
            "FEP.FiniteMAP.PaidReading.HalfErasure.buy_iff",
            "FEP.FiniteMAP.PaidReading.HalfErasure.tie_at_quarter",
            "FEP.FiniteMAP.PaidReading.HalfErasure.stop_strict",
            "FEP.FiniteMAP.PaidReading.Examples.lookahead_thresholds",
            *PAID_RATIONAL_RESULTS,
        ),
    ),
    (
        "ErasureCoupling",
        (
            "FEP.FiniteMAP.ErasureCoupling.Masks.cell_total",
            "FEP.FiniteMAP.ErasureCoupling.Masks.coordinate_marginals",
            "FEP.FiniteMAP.ErasureCoupling.Masks.pair_mistakes",
            "FEP.FiniteMAP.ErasureCoupling.Masks.single_mistakes",
            "FEP.FiniteMAP.ErasureCoupling.Masks.attainable_iff",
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
    (
        "ChannelRegret",
        (
            "FEP.FiniteMAP.FiniteChannel.fixedLoss_channelCost",
            "FEP.FiniteMAP.FiniteChannel.policyLoss_eq_fine_add_regret",
            "FEP.FiniteMAP.FiniteChannel.optimalLossGap_eq_totalRegret",
            "FEP.FiniteMAP.FiniteChannel.erasedLoss_channelCost",
            "FEP.FiniteMAP.FiniteChannel.channelLoss_le_scaledErasedLoss",
            "FEP.FiniteMAP.FiniteChannel.quarter_flip_regret",
        ),
    ),
    (
        "RepeatedChannel",
        (
            "FEP.FiniteMAP.RepeatedChannel.ticketTotal",
            "FEP.FiniteMAP.RepeatedChannel.ticketContrast",
            "FEP.FiniteMAP.RepeatedChannel.iterate_eq_symmetric",
            "FEP.FiniteMAP.RepeatedChannel.optimalLoss",
            "FEP.FiniteMAP.RepeatedChannel.advantageOverChance",
        ),
    ),
    (
        "RecoverableChannel",
        (
            "FEP.FiniteMAP.FiniteChannel.separates_iff_decode",
            "FEP.FiniteMAP.FiniteChannel.preserves_of_separates",
            "FEP.FiniteMAP.FiniteChannel.matching_preserved_iff_separates",
            "FEP.FiniteMAP.FiniteChannel.preserves_all_iff_separates",
            "FEP.FiniteMAP.FiniteChannel.fair_coin_preserves_one_problem",
        ),
    ),
    (
        "ChannelComparison",
        (
            "FEP.FiniteMAP.FiniteChannel.ProbabilityEquivalent.optimalLoss",
            "FEP.FiniteMAP.FiniteChannel.postprocessing_loss_le",
            "FEP.FiniteMAP.FiniteChannel.mutual_postprocessing_loss_eq",
            "FEP.FiniteMAP.FiniteChannel.postprocessing_trans",
            "FEP.FiniteMAP.FiniteChannel.ComparisonExamples.asymmetric_witness",
            "FEP.FiniteMAP.FiniteChannel.ComparisonExamples.asymmetric_no_reverse",
            "FEP.FiniteMAP.FiniteChannel.ComparisonExamples.relabeling_witnesses",
        ),
    ),
    (
        "ChannelSeparation",
        (
            "FEP.FiniteMAP.FiniteChannel.postprocessing_identityPayoff_le",
            "FEP.FiniteMAP.FiniteChannel.not_postprocessing_of_payoff_separation",
            "FEP.FiniteMAP.FiniteChannel.three_eighths_to_quarter_certificate",
        ),
    ),
    (
        "BinaryChannelOrder",
        (
            "FEP.FiniteMAP.BinaryChannelOrder.witness_denominator",
            "FEP.FiniteMAP.BinaryChannelOrder.symmetric_witness",
            "FEP.FiniteMAP.BinaryChannelOrder.postprocessing_iff",
            "FEP.FiniteMAP.BinaryChannelOrder.fair_source_iff",
            "FEP.FiniteMAP.BinaryChannelOrder.swap_witness",
            "FEP.FiniteMAP.BinaryChannelOrder.postprocessing_iff_min_crossover",
            "FEP.FiniteMAP.BinaryChannelOrder.quarter_to_three_eighths",
            "FEP.FiniteMAP.BinaryChannelOrder.three_eighths_not_to_quarter",
        ),
    ),
    ("EmpiricalRisk", (*RATIONAL_RESULTS, "FEP.EmpiricalRisk.mass_throughChannel")),
    (
        "ComplementarySensors",
        (
            "FEP.FiniteMAP.ComplementarySensors.optimalLosses",
            "FEP.FiniteMAP.ComplementarySensors.ranking_reverses",
            "FEP.FiniteMAP.ComplementarySensors.noPostprocessing",
        ),
    ),
)


# Retain exact per-declaration reports. In Lean 4.37 Init/WF.lean obtains
# FixGraph witnesses by choice. These results still avoid choice altogether.
NO_CHOICE = {
    "FEP.EmpiricalRisk.mass_throughChannel",
    "FEP.FiniteMAP.ErasureCoupling.Masks.coordinate_marginals",
    "FEP.FiniteMAP.FiniteChannel.channelLoss_le_scaledErasedLoss",
    "FEP.FiniteMAP.FiniteChannel.compose_row_sum",
    "FEP.FiniteMAP.FiniteChannel.erasedLoss_channelCost",
    "FEP.FiniteMAP.FiniteChannel.fixedLoss_channelCost",
    "FEP.FiniteMAP.FiniteChannel.matching_preserved_iff_separates",
    "FEP.FiniteMAP.FiniteChannel.optimalLossGap_eq_totalRegret",
    "FEP.FiniteMAP.FiniteChannel.policyLoss_eq_fine_add_regret",
    "FEP.FiniteMAP.FiniteChannel.preserves_all_iff_separates",
    "FEP.FiniteMAP.FiniteChannel.preserves_of_separates",
    "FEP.FiniteMAP.FiniteChannel.separates_iff_decode",
    "FEP.FiniteMAP.PaidReading.bellman",
    "FEP.FiniteMAP.PaidReading.both_attain_at_tie",
    "FEP.FiniteMAP.PaidReading.horizon_zero",
    "FEP.FiniteMAP.PaidReading.optimal_attains",
    "FEP.FiniteMAP.PaidReading.scale_pos",
    "FEP.FiniteMAP.channelCost_rowLoss",
    "FEP.FiniteMAP.coarsened_eq_fine_iff",
    "FEP.FiniteMAP.coarsened_le_fine",
    "FEP.FiniteMAP.erased_eq_observed_iff",
    "FEP.FiniteMAP.fineLoss_eq_channelLoss_iff",
    "FEP.FiniteMAP.fineLoss_eq_coarsenedLoss_iff",
    "FEP.FiniteMAP.fineLoss_le_channelLoss",
    "FEP.FiniteMAP.fineLoss_le_coarsenedLoss",
    "FEP.FiniteMAP.observedLoss_eq_erasedLoss_iff",
    "FEP.FiniteMAP.observedLoss_eq_fixedLoss_iff",
    "FEP.FiniteMAP.observedLoss_le_erasedLoss",
    "FEP.FiniteMAP.observedLoss_le_policy",
    "FEP.FiniteMAP.policy_le_observed",
    "FEP.FiniteMAP.zeroOne_common_action_iff",
    "FEP.FiniteMAP.zeroOne_erasedLoss_add_erasedCorrect",
    "FEP.FiniteMAP.zeroOne_loss_reduction_eq_correct_gain",
    "FEP.FiniteMAP.zeroOne_observedLoss_add_observedCorrect",
    "FEP.GroupedDecision.fineLoss_eq_groupedLoss_iff",
    "FEP.GroupedDecision.fineLoss_le_groupedLoss",
    "FEP.GroupedDecision.fixedLoss_poolBlocks",
    "FEP.GroupedDecision.gains_telescope",
    "FEP.GroupedDecision.groupedLoss_eq_blockwise",
    "FEP.GroupedDecision.groupedLoss_eq_erasedLoss_iff",
    "FEP.GroupedDecision.groupedLoss_le_erasedLoss",
    "FEP.GroupedDecision.poolBlocks_preserves_mass",
    "FEP.GroupedDecision.rowLoss_poolCounts",
}


def _check_choice_paths(tmp_path: Path, lake: str) -> None:
    """Reject any further choice path, even when the full axiom set is unchanged."""
    template = Path(__file__).parent / "_support" / "finite_map_choice.lean.in"
    roots = [name for _, names in AUDITED_MODULES for name in names]
    assert len(roots) == len(set(roots))
    assert set(roots) >= NO_CHOICE
    imports = "".join(f"import {module}\n" for module, _ in AUDITED_MODULES)
    probe = tmp_path / "ChoicePaths.lean"
    probe.write_text(
        "import Lean\n"
        + imports
        + template.read_text().replace(
            "-- DECLARATIONS", ",\n    ".join(f"``{name}" for name in roots)
        )
    )
    result = run_lake_lean_probe(
        ["env", "lean", "-DwarningAsError=true", probe.name],
        cwd=tmp_path,
        timeout_s=120,
        executable=lake,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    rational = set(RATIONAL_RESULTS + PAID_RATIONAL_RESULTS)
    assert rational <= set(roots) - NO_CHOICE
    assert result.stdout.splitlines() == [
        *(f"other-choice {name}" for name in roots if name in rational),
        f"audited {len(roots)}",
    ]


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
            allowed = {"propext", "Quot.sound"}
            if theorem not in NO_CHOICE:
                assert "Classical.choice" in deps, (theorem, deps)
                allowed.add("Classical.choice")
            assert set(deps) <= allowed, (theorem, deps)
    _check_choice_paths(tmp_path, lake)


def test_paid_ticket_policy_remains_a_separate_integer_replay() -> None:
    modules = dict(AUDITED_MODULES)
    assert "FEP.FiniteMAP.PaidReading.optimal_attains" in modules["PaidReading"]
    assert "FEP.FiniteMAP.PaidReading.scale_pos" in modules["PaidReading"]
    assert "MathlibReadingHorizon" not in modules
    assert (
        (SOURCE_DIR / "PaidReading.lean")
        .read_text()
        .startswith("import ReadingSchedule\n")
    )
