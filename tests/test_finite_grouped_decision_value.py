"""Direct policy-search oracles for the value of a coarsened observation."""

from fractions import Fraction
from itertools import product

import pytest

from fep_formal.methods import (
    BoundaryProbeError,
    finite_decision_value,
    finite_grouped_decision_value,
)


def test_grouped_losses_match_exhaustive_policy_search():
    losses = ((0, 4, 1), (7, 0, 1))
    # These five partitions exhaust the ways to group three observations.
    partitions = ((7, 7, 7), (7, 7, 8), (7, 8, 7), (8, 7, 7), (8, 7, 6))
    policies = list(product(range(3), repeat=3))
    for cells in product(range(2), repeat=6):
        if not any(cells):
            continue
        counts = (cells[:2], cells[2:4], cells[4:])
        occurrences = [(i // 2, i % 2) for i, count in enumerate(cells) if count]
        scores = {
            policy: sum(losses[c][policy[row]] for row, c in occurrences)
            for policy in policies
        }
        for groups in partitions:
            # A legal policy uses the same action whenever group labels match.
            grouped = min(
                score
                for policy, score in scores.items()
                if all(
                    groups[i] != groups[j] or policy[i] == policy[j]
                    for i, j in ((0, 1), (0, 2), (1, 2))
                )
            )
            fixed = min(scores[(a, a, a)] for a in range(3))
            observed = min(scores.values())
            result = finite_grouped_decision_value(counts, losses, groups)
            assert result.total_count == len(occurrences)
            assert result.fixed_loss_sum == fixed
            assert result.grouped_loss_sum == grouped
            assert result.observed_loss_sum == observed
            assert result.group_labels == tuple(dict.fromkeys(groups))
            assert result.group_gain == Fraction(fixed - grouped, len(occurrences))
            assert result.refinement_gain == Fraction(
                grouped - observed, len(occurrences)
            )
            assert result.gain == result.group_gain + result.refinement_gain


def test_intermediate_grouping_splits_the_value_and_retains_null_groups():
    large = 10**400
    counts = [[3 * large, 0], [0, 0], [0, large], [0, 4 * large]]
    losses = [[0, 1], [1, 0]]
    groups = [large, 1, large, 8]
    value = finite_grouped_decision_value(counts, losses, groups)
    assert value.group_labels == (large, 1, 8)
    assert value.group_gain == Fraction(1, 4)
    assert value.refinement_gain == Fraction(1, 8)
    assert value.gain == finite_decision_value(counts, losses).gain == Fraction(3, 8)

    erased = finite_grouped_decision_value(counts, losses, [4] * len(counts))
    assert erased.group_gain == 0
    assert erased.refinement_gain == value.gain
    identity = finite_grouped_decision_value(counts, losses, range(len(counts)))
    assert identity.group_gain == value.gain
    assert identity.refinement_gain == 0


@pytest.mark.parametrize(
    "groups", [None, [], [0, 1], [-1], [True], [1.0], [[1]], "1", b"\x01", {1}]
)
def test_invalid_group_assignment(groups):
    with pytest.raises(BoundaryProbeError):
        finite_grouped_decision_value([[1]], [[0]], groups)


@pytest.mark.parametrize(
    ("counts", "losses", "groups"),
    [([[0, 0]], [[0], [1]], [2]), ([[1, 0]], [[1]], [2]), ([[1]], [[-1]], [2])],
)
def test_grouped_risk_rejects_invalid_decision_inputs(counts, losses, groups):
    with pytest.raises(BoundaryProbeError):
        finite_grouped_decision_value(counts, losses, groups)
