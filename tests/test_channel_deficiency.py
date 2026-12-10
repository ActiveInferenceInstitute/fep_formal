"""Exact channel approximation, bounds and CLI contracts."""

import json
from fractions import Fraction
from itertools import combinations, product

import pytest

from fep_formal import cli
from fep_formal.methods import (
    BoundaryProbeError,
    ChannelSearchLimit,
    channel_deficiency,
    check_channel_deficiency,
    find_channel_garbling,
)


def verify_optimum(source, target):
    """Replay using all target subsets and all deterministic source reporting rules."""
    result = channel_deficiency(source, target)
    checked = check_channel_deficiency(
        source, target, result.postprocessor, result.payoffs
    )
    assert checked.is_optimal
    reports = range(len(target[0]))
    witness = result.postprocessor
    digits = result.payoffs
    assert len(witness) == len(source[0])
    assert all(sum(row) == sum(witness[0]) > 0 for row in witness)
    row_distances = []
    for i, row in enumerate(source):
        gaps = [
            Fraction(target[i][k], sum(target[i]))
            - Fraction(
                sum(w * witness[j][k] for j, w in enumerate(row)),
                sum(row) * sum(witness[0]),
            )
            for k in reports
        ]
        row_distances.append(
            max(
                sum(subset)
                for size in range(len(gaps) + 1)
                for subset in combinations(gaps, size)
            )
        )
    assert checked.row_distances == tuple(row_distances)
    assert result.distance == max(row_distances)
    target_score = sum(
        Fraction(sum(t * v for t, v in zip(row, reward, strict=True)), sum(row))
        for row, reward in zip(target, digits, strict=True)
    )
    best_source = max(
        sum(
            Fraction(sum(row[j] * digits[i][a] for j, a in enumerate(rule)), sum(row))
            for i, row in enumerate(source)
        )
        for rule in product(reports, repeat=len(source[0]))
    )
    scale = sum(max(row) - min(row) for row in digits)
    if scale:
        assert max(0, (target_score - best_source) / scale) == result.distance
    else:
        assert result.distance == 0
    return result.distance


def test_binary_symmetric_experiments_including_label_swaps():
    for p, q in product(range(7), repeat=2):
        source = [[6 - p, p], [p, 6 - p]]
        target = [[6 - q, q], [q, 6 - q]]
        expected = Fraction(max(0, min(p, 6 - p) - min(q, 6 - q)), 6)
        assert verify_optimum(source, target) == expected
        assert find_channel_garbling(source, target).feasible == (expected == 0)


@pytest.mark.parametrize("n", [1, 2, 3, 4])
def test_uninformative_source_approximating_distinct_point_masses(n):
    source = [[2, 0]] * n
    target = [[int(i == k) for k in range(n)] for i in range(n)]
    assert verify_optimum(source, target) == Fraction(n - 1, n)


@pytest.mark.parametrize(
    ("source", "target", "expected"),
    [
        ([[3, 1, 0], [0, 2, 2]], [[14, 10], [4, 20]], 0),
        ([[2, 0], [2, 0]], [[5, 0, 0], [1, 3, 1]], Fraction(2, 5)),
        ([[5, 3], [3, 5]], [[3, 1], [1, 3]], Fraction(1, 8)),
        (
            [[3], [3]],
            [[10**100 + 1, 10**100 - 1], [10**100, 10**100]],
            Fraction(1, 4 * 10**100),
        ),
    ],
)
def test_rectangular_scaled_and_subfloating_errors(source, target, expected):
    assert verify_optimum(source, target) == expected


def test_mismatched_bounds_and_constant_payoffs():
    source, target = [[5, 3], [3, 5]], [[3, 1], [1, 3]]
    bad_simulator, guess_bit = [[1, 0], [1, 0]], [[1, 0], [0, 1]]
    check = check_channel_deficiency(source, target, bad_simulator, guess_bit)
    assert check.row_distances == (Fraction(1, 4), Fraction(3, 4))
    assert (check.lower_bound, check.upper_bound) == (Fraction(1, 8), Fraction(3, 4))
    assert not check.is_optimal
    # Independent input-row translations and a common scaling do not change the bound.
    assert check == check_channel_deficiency(
        source, target, bad_simulator, [[7, 5], [2, 4]]
    )
    assert (
        check_channel_deficiency(
            source, target, bad_simulator, [[2, 2], [0, 0]]
        ).lower_bound
        == 0
    )
    assert (
        check_channel_deficiency(
            source, target, bad_simulator, [[0, 1], [1, 0]]
        ).lower_bound
        == 0
    )


def test_budget_and_validation():
    source, target = [[1, 1], [1, 1]], [[1, 0], [0, 1]]
    expected = channel_deficiency(source, target)
    with pytest.raises(ChannelSearchLimit, match="optimum is undetermined"):
        channel_deficiency(source, target, max_pivots=expected.pivots - 1)
    assert channel_deficiency(source, target, max_pivots=expected.pivots) == expected
    for budget in (True, -1, 1.0):
        with pytest.raises(BoundaryProbeError, match="max_pivots"):
            channel_deficiency(source, target, max_pivots=budget)
    with pytest.raises(BoundaryProbeError, match="input rows"):
        channel_deficiency(source, [[1, 0]])
    with pytest.raises(BoundaryProbeError, match="payoffs"):
        check_channel_deficiency(source, target, [[1, 1], [1, 1]], [[1]])
    with pytest.raises(BoundaryProbeError, match="postprocessor"):
        check_channel_deficiency(source, target, [[1]], target)


def test_cli_replay_and_budget(capsys):
    args = [
        "methods",
        "channel-deficiency",
        "--source",
        "[[5,3],[3,5]]",
        "--target",
        "[[3,1],[1,3]]",
    ]
    assert cli.main(args) == 0
    result = json.loads(capsys.readouterr().out)["result"]
    assert result["distance"] == {"numerator": 1, "denominator": 8}
    assert check_channel_deficiency(
        [[5, 3], [3, 5]], [[3, 1], [1, 3]], result["postprocessor"], result["payoffs"]
    ).is_optimal
    assert cli.main([*args, "--max-pivots", "0"]) == 1
    captured = capsys.readouterr()
    assert "optimum is undetermined" in captured.err + captured.out
