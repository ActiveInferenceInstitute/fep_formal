"""Compare the count-table formula against direct scoring of decision rules."""

from fractions import Fraction
from itertools import product

import pytest

from fep_formal.methods import BoundaryProbeError, finite_map_value


@pytest.mark.parametrize(("n_obs", "n_classes"), [(2, 3), (3, 2)])
def test_map_value_matches_exhaustive_policy_search(n_obs: int, n_classes: int):
    classes = range(n_classes)
    for cells in product(range(3), repeat=n_obs * n_classes):
        if not sum(cells):
            continue
        rows = [cells[i : i + n_classes] for i in range(0, len(cells), n_classes)]
        fixed_scores = [sum(row[c] for row in rows) for c in classes]
        best_policy = max(
            sum(row[c] for row, c in zip(rows, policy, strict=True))
            for policy in product(classes, repeat=n_obs)
        )

        result = finite_map_value(rows)
        assert result.total_count == sum(cells)
        assert result.fixed_success_count == max(fixed_scores)
        assert result.observed_success_count == best_policy
        assert result.gain == Fraction(best_policy - max(fixed_scores), sum(cells))
        assert result.common_optimal_classes == tuple(
            c for c in classes if all(row[c] == max(row) for row in rows)
        )
        assert (result.gain == 0) == bool(result.common_optimal_classes)


def test_perfect_observation_and_arbitrary_precision():
    large = 10**400
    result = finite_map_value([[large, 0], [0, 1]])
    assert result.gain == Fraction(1, large + 1)
    assert result.common_optimal_classes == ()


def test_ties_and_impossible_observations():
    result = finite_map_value([[3, 0, 3], [0, 0, 0]])
    assert result.common_optimal_classes == (0, 2)
    assert result.gain == 0


@pytest.mark.parametrize(
    "invalid",
    [[], [[]], [[0]], [[1, 0], [2]], [[-1, 2]], [[True]], [[1.0]], [b"x"], "1"],
)
def test_rejects_invalid_joint_tables(invalid):
    with pytest.raises(BoundaryProbeError):
        finite_map_value(invalid)
