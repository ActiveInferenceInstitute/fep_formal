"""Check finite-channel witness direction and normalized probabilities independently."""

from fractions import Fraction
from itertools import product

import pytest

from fep_formal.methods import BoundaryProbeError, check_channel_garbling

SOURCE = ((3, 1, 0), (0, 2, 2))
TARGET = ((14, 10), (4, 20))
WITNESS = ((2, 1), (1, 2), (0, 3))


def test_rectangular_asymmetric_witness():
    result = check_channel_garbling(SOURCE, TARGET, WITNESS)
    assert result.matches
    assert result.first_mismatch is None
    assert result.simulated_counts == ((7, 5), (2, 10))
    assert (result.simulated_denominator, result.target_denominator) == (12, 24)


def test_one_changed_ticket_refutes_only_that_candidate():
    result = check_channel_garbling(SOURCE, TARGET, ((1, 2), (1, 2), (0, 3)))
    assert not result.matches
    assert result.simulated_counts == ((4, 8), (2, 10))
    mismatch = result.first_mismatch
    assert (mismatch.input_index, mismatch.output_index) == (0, 0)
    assert (mismatch.expected, mismatch.simulated) == (Fraction(7, 12), Fraction(1, 3))
    assert check_channel_garbling(SOURCE, TARGET, WITNESS).matches


def test_all_binary_two_ticket_channels_match_a_ticket_pair_oracle():
    rows = tuple((i, 2 - i) for i in range(3))
    channels = tuple(product(rows, repeat=2))
    for source, witness in product(channels, repeat=2):
        # Assign both tickets explicitly, then count occurrences of each
        # reported output. This does not form an integer matrix product.
        simulated = []
        for r in source:
            labels = [mid for mid, count in enumerate(r) for _ in range(count)]
            draws = [
                out
                for mid in labels
                for out, count in enumerate(witness[mid])
                for _ in range(count)
            ]
            simulated.append(tuple(draws.count(out) for out in range(2)))
        for target in channels:
            result = check_channel_garbling(source, target, witness)
            assert result.simulated_counts == tuple(simulated)
            expected_difference = next(
                (
                    (i, j, Fraction(target[i][j], 2), Fraction(simulated[i][j], 4))
                    for i, j in product(range(2), repeat=2)
                    if 2 * target[i][j] != simulated[i][j]
                ),
                None,
            )
            assert result.matches == (expected_difference is None)
            mismatch = result.first_mismatch
            if expected_difference is None:
                assert mismatch is None
            else:
                assert (
                    mismatch.input_index,
                    mismatch.output_index,
                    mismatch.expected,
                    mismatch.simulated,
                ) == expected_difference


def test_first_disagreement_can_be_in_a_later_output_and_input():
    source = ((1, 0), (0, 1))
    target = ((2, 1, 1), (1, 1, 2))
    witness = ((2, 1, 1), (1, 2, 1))
    result = check_channel_garbling(source, target, witness)
    assert not result.matches
    mismatch = result.first_mismatch
    assert (mismatch.input_index, mismatch.output_index) == (1, 1)
    assert (mismatch.expected, mismatch.simulated) == (Fraction(1, 4), Fraction(1, 2))


def test_direction_with_same_dimensions():
    identity = ((1, 0), (0, 1))
    constant = ((1, 1), (1, 1))
    assert check_channel_garbling(identity, constant, constant).matches
    reverse = check_channel_garbling(constant, identity, constant)
    assert not reverse.matches
    assert reverse.first_mismatch.expected == 1
    assert reverse.first_mismatch.simulated == Fraction(1, 2)


def test_independent_exact_scaling_and_unused_intermediate_output():
    # The second intermediate label is unreachable. Its postprocessing row
    # can vary freely without changing any simulated probability.
    scale = 10**400
    result = check_channel_garbling(
        ((scale, 0),), ((2, 4),), ((scale, 2 * scale), (0, 3 * scale))
    )
    assert result.matches
    assert result.simulated_counts == ((scale**2, 2 * scale**2),)
    assert result.simulated_denominator == 3 * scale**2
    assert result.target_denominator == 6
    assert check_channel_garbling(((1,),), ((7,),), ((11,),)).matches


@pytest.mark.parametrize(
    "position", range(3), ids=["source", "target", "postprocessor"]
)
@pytest.mark.parametrize(
    "invalid",
    [
        None,
        [],
        [[], []],
        [[1], [1, 0]],
        [[0, 0], [0, 0]],
        [[1, 0], [1, 1]],
        [[1, 0], [2, -1]],
        [[True, 0], [0, 1]],
        [[1.0, 0], [0, 1]],
        [b"ab", b"cd"],
    ],
)
def test_rejects_invalid_tables_in_every_role(position, invalid):
    arguments = [((1, 0), (0, 1))] * 3
    arguments[position] = invalid
    with pytest.raises(BoundaryProbeError):
        check_channel_garbling(*arguments)


@pytest.mark.parametrize(
    ("source", "target", "postprocessor"),
    [
        (((1, 0), (0, 1)), ((1, 0),), ((1, 0), (0, 1))),
        (((1, 0),), ((1, 0),), ((1, 0),)),
        (((1,),), ((1, 0),), ((1, 0, 0),)),
    ],
)
def test_distinguishes_incompatible_shapes_from_false_witness(
    source, target, postprocessor
):
    with pytest.raises(BoundaryProbeError):
        check_channel_garbling(source, target, postprocessor)


def test_randomization_gap_and_prior_boundary():
    from fep_formal.methods import channel_deficiency

    blind = [[1, 0], [1, 0]]
    perfect = [[1, 0], [0, 1]]

    def risk(channel, prior):
        return min(
            sum(
                prior[i] * channel[i][x] * (decision[x] != i)
                for i, x in product(range(2), repeat=2)
            )
            for decision in product(range(2), repeat=2)
        )

    fair = [Fraction(1, 2)] * 2
    assert (
        risk(blind, fair) - risk(perfect, fair)
        == channel_deficiency(blind, perfect).distance
        == Fraction(1, 2)
    )
    assert risk(blind, [1, 0]) == risk(perfect, [1, 0]) == 0
    assert channel_deficiency(perfect, blind).distance == 0


def test_opposite_coordinate_posteriors_separate_both_directions():
    from fep_formal.methods import channel_deficiency

    truths = tuple(product((0, 1), repeat=2))

    def reveal(index):
        return [[int(pair[index] == signal) for signal in (0, 1)] for pair in truths]

    def mean_deviation(channel, index):
        # The two readings have equal mass. Compute posterior probabilities
        # directly under the uniform distribution on the four truths.
        total = Fraction()
        for signal in range(2):
            support = [i for i, row in enumerate(channel) if row[signal]]
            probability = Fraction(sum(truths[i][index] for i in support), len(support))
            total += Fraction(len(support), 4) * abs(probability - Fraction(1, 2))
        return total

    for left, right in ((0, 1), (1, 0)):
        p, q = reveal(left), reveal(right)
        assert mean_deviation(p, left) == Fraction(1, 2)
        assert mean_deviation(q, left) == 0
        assert channel_deficiency(p, q).distance == Fraction(1, 2)
