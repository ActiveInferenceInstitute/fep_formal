"""Independent primal and decision-payoff checks for finite-channel comparison."""

import json
from fractions import Fraction
from itertools import product

import pytest

from fep_formal import cli
from fep_formal.methods import (
    BoundaryProbeError,
    ChannelSearchLimit,
    check_channel_separation,
    find_channel_garbling,
)

IDENTITY = ((1, 0), (0, 1))
ONE_SIDED = ((6, 0), (3, 3))
SOURCE = ((3, 1, 0), (0, 2, 2))
TARGET = ((14, 10), (4, 20))


def payoff_oracle(source, target, payoffs):
    # Under the uniform input prior, score every deterministic map from the
    # source labels to the named target actions. Randomization averages these
    # scores and cannot exceed their maximum.
    n = len(source)
    actions = range(len(target[0]))
    target_score = Fraction(
        sum(
            t * reward
            for row, values in zip(target, payoffs, strict=True)
            for t, reward in zip(row, values, strict=True)
        ),
        n * sum(target[0]),
    )
    source_scores = [
        sum(
            count * payoffs[i][a]
            for i, row in enumerate(source)
            for count, a in zip(row, rule, strict=True)
        )
        for rule in product(actions, repeat=len(source[0]))
    ]
    return target_score, Fraction(max(source_scores), n * sum(source[0]))


def verify_postprocessor(source, target, witness):
    assert len(witness) == len(source[0])
    denominator = sum(witness[0])
    assert denominator > 0
    for row in witness:
        assert len(row) == len(target[0])
        assert all(type(x) is int and x >= 0 for x in row)
        assert sum(row) == denominator
    for i, row in enumerate(source):
        for k, requested in enumerate(target[i]):
            # Count all original and postprocessor ticket pairs reaching k.
            drawn = sum(tickets * witness[j][k] for j, tickets in enumerate(row))
            assert Fraction(drawn, sum(row) * denominator) == Fraction(
                requested, sum(target[i])
            )


def verify_result(source, target, feasible):
    reply = find_channel_garbling(source, target)
    assert reply.feasible is feasible
    assert isinstance(reply.pivots, int) and reply.pivots >= 0
    if feasible:
        assert reply.separation is None
        verify_postprocessor(source, target, reply.postprocessor)
    else:
        assert reply.postprocessor is None
        certificate = reply.separation
        assert len(certificate.payoffs) == len(source)
        for row in certificate.payoffs:
            assert len(row) == len(target[0])
            assert all(type(reward) is int and reward >= 0 for reward in row)
        target_score, source_bound = payoff_oracle(source, target, certificate.payoffs)
        assert target_score > source_bound
        assert certificate.target_score == target_score
        assert certificate.source_bound == source_bound
        assert certificate.separates
        assert (
            check_channel_separation(source, target, certificate.payoffs) == certificate
        )
    return reply


def binary_oracle(source, target):
    # The probabilities u,v of emitting final bit 0 after source bits 0,1
    # must satisfy t_i = s_i*u + (1−s_i)*v. Solve those two equations.
    s0, s1 = (Fraction(row[0], sum(row)) for row in source)
    t0, t1 = (Fraction(row[0], sum(row)) for row in target)
    if s0 == s1:
        return t0 == t1
    slope = (t1 - t0) / (s1 - s0)
    v = t0 - slope * s0
    u = v + slope
    return 0 <= u <= 1 and 0 <= v <= 1


def test_every_binary_pair_on_two_different_ticket_grids():
    sources = tuple(product(((0, 3), (1, 2), (2, 1), (3, 0)), repeat=2))
    targets = tuple(product(((0, 2), (1, 1), (2, 0)), repeat=2))
    for source, target in product(sources, targets):
        verify_result(source, target, binary_oracle(source, target))


@pytest.mark.parametrize(
    ("source", "target", "feasible"),
    [
        (SOURCE, TARGET, True),
        (IDENTITY, ONE_SIDED, True),
        (ONE_SIDED, IDENTITY, False),
        (((3, 1), (1, 3)), ((2, 6), (6, 2)), True),
        (((2, 6), (6, 2)), ((3, 1), (1, 3)), True),
        (((3, 1), (1, 3)), ((5, 3), (3, 5)), True),
        (((5, 3), (3, 5)), ((3, 1), (1, 3)), False),
        # Unreachable intermediate labels can have arbitrary probability rows.
        (((3, 0, 0), (0, 0, 3)), ((1, 2, 0), (1, 0, 2)), True),
        (((9,), (9,)), ((2, 3), (2, 3)), True),
        (((9,), (9,)), ((2, 3), (3, 2)), False),
        (((1, 2), (3, 0)), ((7,), (7,)), True),
        # With a single input every target can be emulated by ignoring the source.
        (((0, 1, 2),), ((2, 3, 5, 1),), True),
        # Each channel has duplicate rows, with incompatible dependencies.
        (((2, 0), (2, 0), (0, 2)), ((1, 0), (0, 1), (0, 1)), False),
    ],
)
def test_directed_examples_and_degenerate_shapes(source, target, feasible):
    verify_result(source, target, feasible)


def test_complementary_coordinate_sensors_have_certificates_in_both_directions():
    states = tuple(product((0, 1), repeat=2))
    first = tuple(tuple(int(x == value) for value in (0, 1)) for x, _ in states)
    second = tuple(tuple(int(y == value) for value in (0, 1)) for _, y in states)
    verify_result(first, second, False)
    verify_result(second, first, False)


def test_exists_witness_requires_denominator_outside_both_ticket_grids():
    reply = verify_result(((3, 1), (1, 3)), ((4, 3), (3, 4)), True)
    row0, row1 = reply.postprocessor
    assert Fraction(row0[0], sum(row0)) == Fraction(9, 14)
    assert Fraction(row1[0], sum(row1)) == Fraction(5, 14)


def test_independent_scalings_and_tiny_infeasible_gap():
    scale = 10**310
    source = ((scale, scale), (scale, scale))
    target = ((scale, scale), (scale + 1, scale - 1))
    verify_result(source, target, False)
    verify_result(target, source, True)


def test_payoff_checker_distinguishes_strict_separation_ties_and_losses():
    constant = ((1,), (1,))
    payoffs = ((5, 0), (0, 5))
    positive = check_channel_separation(constant, IDENTITY, payoffs)
    assert positive.target_score == 5
    assert positive.source_bound == Fraction(5, 2)
    assert positive.separates
    tied = check_channel_separation(constant, IDENTITY, ((4, 4), (7, 7)))
    assert tied.target_score == tied.source_bound == Fraction(11, 2)
    assert not tied.separates
    negative = check_channel_separation(constant, IDENTITY, ((0, 5), (5, 0)))
    assert negative.target_score == 0 < negative.source_bound
    assert not negative.separates


@pytest.mark.parametrize(
    ("source", "target"),
    [
        (None, IDENTITY),
        (IDENTITY, []),
        ([], IDENTITY),
        ([[]], [[]]),
        ([[1, 1], [1, 0]], IDENTITY),
        ([[0, 0], [0, 0]], IDENTITY),
        (IDENTITY, [[True, 0], [0, 1]]),
        (IDENTITY, [[2, -1], [1, 0]]),
        (IDENTITY, [[1], [0, 1]]),
        (IDENTITY, [[1]]),
    ],
)
def test_malformed_experiments_raise_input_errors(source, target):
    with pytest.raises(BoundaryProbeError):
        find_channel_garbling(source, target)


@pytest.mark.parametrize(
    "invalid", [[], [[0, 1]], [[0], [1]], [[0, 1], [-1, 2]], [[0, True], [1, 0]]]
)
def test_payoffs_must_match_inputs_and_target_actions(invalid):
    with pytest.raises(BoundaryProbeError):
        check_channel_separation(IDENTITY, IDENTITY, invalid)


@pytest.mark.parametrize("invalid", [-1, True, 2.0])
def test_invalid_search_budgets(invalid):
    with pytest.raises(BoundaryProbeError):
        find_channel_garbling(SOURCE, TARGET, max_pivots=invalid)


def test_a_pivot_budget_is_distinct_from_infeasibility():
    with pytest.raises(ChannelSearchLimit, match="(?i)pivot"):
        find_channel_garbling(SOURCE, TARGET, max_pivots=0)
    reply = verify_result(SOURCE, TARGET, True)
    assert find_channel_garbling(SOURCE, TARGET, max_pivots=reply.pivots).feasible


def test_cli_reports_witness_or_checked_uniform_prior_payoff(tmp_path, capsys):
    command = ["--project-root", str(tmp_path), "methods", "find-garbling"]
    for source, target, expected in (
        (SOURCE, TARGET, True),
        (ONE_SIDED, IDENTITY, False),
    ):
        assert (
            cli.main(
                [
                    *command,
                    "--source",
                    json.dumps(source),
                    "--target",
                    json.dumps(target),
                ]
            )
            == 0
        )
        report = json.loads(capsys.readouterr().out)
        assert report["status"] == "ok" and report["source_origin"] == "numerical-input"
        result = report["result"]
        assert result["feasible"] is expected
        if expected:
            verify_postprocessor(source, target, result["postprocessor"])
            assert result["separation"] is None
        else:
            assert result["postprocessor"] is None
            certificate = result["separation"]
            assert certificate["separates"] is True
            scores = payoff_oracle(source, target, certificate["payoffs"])
            for field, score in zip(
                ("target_score", "source_bound"), scores, strict=True
            ):
                assert certificate[field] == {
                    "numerator": score.numerator,
                    "denominator": score.denominator,
                }
    assert (
        cli.main(
            [
                *command,
                "--source",
                json.dumps(SOURCE),
                "--target",
                json.dumps(TARGET),
                "--max-pivots",
                "0",
            ]
        )
        == 1
    )
    error = json.loads(capsys.readouterr().out)
    assert error["status"] == "error" and "pivot" in str(error).lower()


def test_cli_rejects_malformed_source_json(capsys):
    assert (
        cli.main(["methods", "find-garbling", "--source", "[", "--target", "[[1]]"])
        == 1
    )
    assert json.loads(capsys.readouterr().out)["status"] == "error"
