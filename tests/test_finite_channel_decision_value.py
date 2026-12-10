"""Score finite channel decision rules directly on joint occurrences and tickets."""

from fractions import Fraction
from itertools import product

import pytest

from fep_formal.methods import (
    BoundaryProbeError,
    finite_channel_decision_value,
    finite_grouped_decision_value,
)


def test_channel_risk_matches_exhaustive_policy_search():
    # Two inputs, two classes, three outputs, three actions, and two tickets
    # per input. Enumerate every channel and every nonempty 0/1 count table.
    losses = ((0, 3, 1), (4, 0, 1))
    actions = range(3)
    output_policies = list(product(actions, repeat=3))
    fine_policies = list(product(actions, repeat=2))
    channel_rows = [row for row in product(range(3), repeat=3) if sum(row) == 2]
    for cells in product(range(2), repeat=4):
        if not any(cells):
            continue
        counts = (cells[:2], cells[2:])
        cases = [(i // 2, i % 2) for i, n in enumerate(cells) if n]
        fine_scores = {p: sum(losses[c][p[x]] for x, c in cases) for p in fine_policies}
        fine = min(fine_scores.values())
        fixed = min(fine_scores[(a, a)] for a in actions)
        fine_winners = [p for p, score in fine_scores.items() if score == fine]

        for channel in product(channel_rows, repeat=2):
            # Each ticket emits one output. Score rules by charging individual
            # truth/output occurrences, without forming a cost matrix.
            outcomes = [
                (c, y)
                for x, c in cases
                for y, n in enumerate(channel[x])
                for _ in range(n)
            ]
            scores = {
                p: sum(losses[c][p[y]] for c, y in outcomes) for p in output_policies
            }
            optimum = min(scores.values())
            winners = [p for p, score in scores.items() if score == optimum]
            result = finite_channel_decision_value(counts, losses, channel)
            assert result.output_counts == tuple(
                tuple(outcomes.count((c, y)) for c in range(2)) for y in range(3)
            )
            assert result.total_count == len(cases)
            assert result.channel_denominator == 2
            assert result.fixed_loss_sum == fixed
            assert result.observed_loss_sum == fine
            assert result.scaled_channel_loss_sum == optimum
            assert result.channel_risk == Fraction(optimum, len(outcomes))
            assert result.channel_gain == Fraction(2 * fixed - optimum, len(outcomes))
            assert result.refinement_gain == Fraction(optimum - 2 * fine, len(outcomes))
            assert result.gain == Fraction(fixed - fine, len(cases))
            assert result.channel_gain + result.refinement_gain == result.gain
            for y in range(3):
                assert result.optimal_actions_by_output[y] == tuple(
                    sorted({p[y] for p in winners})
                )
                # A fine-optimal rule can use one action on every row that
                # reaches y precisely when that action incurs no local regret.
                expected_common = tuple(
                    a
                    for a in actions
                    if any(
                        all(n[y] == 0 or p[x] == a for x, n in enumerate(channel))
                        for p in fine_winners
                    )
                )
                assert result.common_optimal_actions_by_output[y] == expected_common
            assert (result.refinement_gain == 0) == all(
                result.common_optimal_actions_by_output
            )


@pytest.mark.parametrize("flip", [0, 1, 2, 3, 4])
def test_binary_symmetric_channel_allows_inverting_its_labels(flip):
    counts = [[4, 1], [1, 4]]
    keep = 4 - flip
    result = finite_channel_decision_value(
        counts, [[0, 1], [1, 0]], [[keep, flip], [flip, keep]]
    )
    # Output equals input at flip=0, while flip=4 conveys the same
    # information with the labels reversed. A fair coin erases the input.
    assert result.scaled_channel_loss_sum == 8 + 6 * min(keep, flip)
    assert result.gain == Fraction(3, 10)
    assert result.refinement_gain == Fraction(3 * min(keep, flip), 20)
    if keep == flip:
        assert result.channel_gain == 0
        assert result.optimal_actions_by_output == ((0, 1), (0, 1))
    elif keep < flip:
        assert result.optimal_actions_by_output == ((1,), (0,))
    else:
        assert result.optimal_actions_by_output == ((0,), (1,))


def test_output_supported_only_by_a_null_row_ties_every_action():
    counts = [[5, 0], [0, 5], [0, 0]]
    value = finite_channel_decision_value(
        counts, [[0, 1], [1, 0]], [[1, 1, 0], [1, 1, 0], [0, 0, 2]]
    )
    assert value.output_counts == ((5, 5), (5, 5), (0, 0))
    assert value.optimal_actions_by_output == ((0, 1), (0, 1), (0, 1))
    assert value.common_optimal_actions_by_output == ((), (), (0, 1))
    assert value.channel_gain == 0
    assert value.refinement_gain == Fraction(1, 2)


def test_deterministic_channel_specializes_to_grouping_at_any_denominator():
    counts = [[5, 0], [0, 3], [1, 5]]
    losses = [[0, 4, 1], [6, 0, 1]]
    groups = [0, 0, 1]
    grouped = finite_grouped_decision_value(counts, losses, groups)
    scale = 10**400
    channel = [[scale, 0], [scale, 0], [0, scale]]
    result = finite_channel_decision_value(counts, losses, channel)
    assert result.output_counts == ((5 * scale, 3 * scale), (scale, 5 * scale))
    assert result.channel_denominator == scale
    assert result.scaled_channel_loss_sum == scale * grouped.grouped_loss_sum
    assert isinstance(result.channel_risk, Fraction)
    assert result.channel_risk == Fraction(
        grouped.grouped_loss_sum, sum(map(sum, counts))
    )
    assert result.channel_gain == grouped.group_gain
    assert result.refinement_gain == grouped.refinement_gain
    assert result.gain == grouped.gain


@pytest.mark.parametrize(
    "channel",
    [
        None,
        [],
        [[1]],
        [[], []],
        [[0], [0]],
        [[1], [2]],
        [[1], [1, 0]],
        [[1, 0], [-1, 2]],
        [[True], [1]],
        [[1], [1.0]],
        [b"x", b"x"],
    ],
)
def test_invalid_channels_fail_even_when_second_count_row_has_zero_mass(channel):
    with pytest.raises(BoundaryProbeError):
        finite_channel_decision_value([[1], [0]], [[0, 1]], channel)


@pytest.mark.parametrize(
    ("counts", "losses"),
    [([[0]], [[0]]), ([[1, -1]], [[0], [1]]), ([[1, 1]], [[2]]), ([[1]], [[-1]])],
)
def test_channel_risk_rejects_invalid_decision_tables(counts, losses):
    with pytest.raises(BoundaryProbeError):
        finite_channel_decision_value(counts, losses, [[1]])
