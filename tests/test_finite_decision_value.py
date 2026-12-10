"""Score every decision policy on small tables independently of the risk evaluator."""

from fractions import Fraction
from itertools import product

import pytest

from fep_formal.methods import (
    BoundaryProbeError,
    finite_decision_value,
    finite_map_value,
)


def test_decision_value_matches_exhaustive_policy_search():
    # A policy assigns an action to each observation. Score it directly by
    # charging each occurrence its class/action cost, then compare all policies.
    policies = list(product(range(3), repeat=2))
    for weights in product(range(2), repeat=6):
        losses = (weights[:3], weights[3:])
        for cells in product(range(2), repeat=4):
            if not any(cells):
                continue
            occurrences = [
                (index // 2, index % 2) for index, count in enumerate(cells) if count
            ]
            scores = {
                policy: sum(losses[c][policy[o]] for o, c in occurrences)
                for policy in policies
            }
            actions = range(3)
            fixed = min(scores[(a, a)] for a in actions)
            observed = min(scores.values())
            common = tuple(a for a in actions if scores[(a, a)] == observed)

            result = finite_decision_value((cells[:2], cells[2:]), losses)
            assert result.total_count == len(occurrences)
            assert result.fixed_loss_sum == fixed
            assert result.observed_loss_sum == observed
            assert result.common_optimal_actions == common
            assert isinstance(result.gain, Fraction)
            assert result.gain == Fraction(fixed - observed, len(occurrences))
            assert (result.gain == 0) == bool(common)


def test_rectangular_loss_allows_a_reject_action():
    # The third action abstains for a cost of two. On the first observation it
    # costs 20, beating the MAP class's cost of 27. On the second, predict 1
    # for a cost of 18. The optimal fixed rule would always abstain.
    value = finite_decision_value([[7, 3], [3, 7]], [[0, 6, 2], [9, 0, 2]])
    assert value.fixed_loss_sum == 40
    assert value.observed_loss_sum == 38
    assert value.gain == Fraction(1, 10)
    assert value.common_optimal_actions == ()


def test_null_observation_and_tied_actions():
    # The null observation admits all actions. Two actions tie on every row,
    # and both must survive even when another action comes first in the order.
    value = finite_decision_value([[2, 3], [0, 0], [1, 4]], [[2, 1, 1], [3, 1, 1]])
    assert value.common_optimal_actions == (1, 2)
    assert value.observed_loss_sum == value.fixed_loss_sum == value.total_count == 10
    assert value.gain == 0


@pytest.mark.parametrize(
    "counts", [[[5]], [[2, 0, 1], [0, 3, 1]], [[4, 4], [1, 3], [0, 0]]]
)
def test_zero_one_losses_recover_classification(counts):
    classes = range(len(counts[0]))
    loss = [[int(c != a) for a in classes] for c in classes]
    risk = finite_decision_value(counts, loss)
    accuracy = finite_map_value(counts)
    assert risk.total_count == accuracy.total_count
    assert risk.fixed_loss_sum == accuracy.total_count - accuracy.fixed_success_count
    assert (
        risk.observed_loss_sum == accuracy.total_count - accuracy.observed_success_count
    )
    assert risk.common_optimal_actions == accuracy.common_optimal_classes
    assert risk.gain == accuracy.gain


def test_arbitrary_integers_and_class_dependent_offsets():
    # Costs can exceed one. Charging an action-independent offset for each
    # class shifts the loss sums by the same amount and preserves the gain.
    large = 10**400
    counts = [[2, 0], [0, 1]]
    baseline = finite_decision_value(counts, [[0, large], [large, 0]])
    shifted = finite_decision_value(counts, [[5, large + 5], [large + 7, 7]])
    assert baseline.fixed_loss_sum == large
    assert baseline.observed_loss_sum == 0
    assert shifted.fixed_loss_sum == large + 17
    assert shifted.observed_loss_sum == 17
    assert baseline.gain == shifted.gain == Fraction(large, 3)


@pytest.mark.parametrize(
    ("counts", "losses"),
    [
        ([], [[0]]),
        ([[]], [[0]]),
        ([[0, 0]], [[0], [0]]),
        ([[1], [0, 2]], [[0]]),
        ([[True]], [[0]]),
        ([[-1, 2]], [[0], [1]]),
        ([[1]], []),
        ([[1]], [[]]),
        ([[1, 2]], [[0, 1]]),
        ([[1]], [[0], [1]]),
        ([[1, 2]], [[0], [0, 1]]),
        ([[1]], [[-1]]),
        ([[1]], [[1.0]]),
        ([[1]], [[True]]),
        ([[1]], [b"x"]),
    ],
)
def test_invalid_counts_or_loss_table(counts, losses):
    with pytest.raises(BoundaryProbeError):
        finite_decision_value(counts, losses)
