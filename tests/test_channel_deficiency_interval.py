"""Finite-budget simulation bounds and the independent interval archive."""

import json
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random

import pytest

from fep_formal import cli
from fep_formal.methods import (
    BoundaryProbeError,
    ChannelDeficiencyCertificate,
    ChannelDeficiencyIntervalCertificate,
    ChannelSearchLimit,
    channel_deficiency,
    channel_deficiency_bounds,
    read_deficiency_certificate,
)

SOURCE = [[1, 1], [0, 2], [2, 0]]
TARGET = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
HERE = Path(__file__).resolve().parents[1] / "specs/finite-map-information"


def independent_endpoints(source, target, post, payoffs):
    """Worst disagreement on an event and best payoff over every reporting rule."""
    reports = range(len(target[0]))
    signals = range(len(post))
    subsets = list(product((False, True), repeat=len(reports)))
    upper = max(
        sum(
            Fraction(target[i][k], sum(target[i]))
            - sum(
                Fraction(row[j], sum(row)) * Fraction(post[j][k], sum(post[j]))
                for j in signals
            )
            for k in reports
            if subset[k]
        )
        for i, row in enumerate(source)
        for subset in subsets
    )
    target_reward = sum(
        Fraction(row[k] * payoffs[i][k], sum(row))
        for i, row in enumerate(target)
        for k in reports
    )
    best = max(
        sum(
            Fraction(row[j] * payoffs[i][policy[j]], sum(row))
            for i, row in enumerate(source)
            for j in signals
        )
        for policy in product(reports, repeat=len(signals))
    )
    span = sum(max(row) - min(row) for row in payoffs)
    lower = max(0, (target_reward - best) / span) if span else 0
    return lower, upper


@pytest.mark.parametrize(
    ("budget", "lo", "hi", "stopped"),
    [
        (0, 0, 1, True),
        (12, Fraction(1, 3), Fraction(2, 3), True),
        (15, Fraction(1, 2), Fraction(1, 2), True),
        (None, Fraction(1, 2), Fraction(1, 2), False),
    ],
)
def test_intermediate_basis_witnesses(budget, lo, hi, stopped):
    bounds = channel_deficiency_bounds(SOURCE, TARGET, max_pivots=budget)
    assert (
        (bounds.lower_bound, bounds.upper_bound)
        == (lo, hi)
        == independent_endpoints(SOURCE, TARGET, bounds.postprocessor, bounds.payoffs)
    )
    assert bounds.stopped_at_limit is stopped
    assert bounds.is_optimal == (lo == hi)
    assert lo <= Fraction(1, 2) <= hi
    if budget is not None:
        assert bounds.pivots == budget
        with pytest.raises(ChannelSearchLimit):
            channel_deficiency(SOURCE, TARGET, max_pivots=budget)


def test_strict_fixture_is_a_bound_on_real_optimum():
    record = read_deficiency_certificate(
        (HERE / "rectangular-deficiency-interval.json").read_bytes()
    )
    assert isinstance(record, ChannelDeficiencyIntervalCertificate)
    assert (record.lower_bound, record.upper_bound) == independent_endpoints(
        record.source, record.target, record.postprocessor, record.payoffs
    )
    assert (
        record.lower_bound
        < channel_deficiency(record.source, record.target).distance
        < record.upper_bound
    )
    assert record == ChannelDeficiencyIntervalCertificate.from_json(record.to_json())


def test_witnesses_from_different_bases_can_tighten_both_bounds():
    source = ((1, 1),) * 3
    first = channel_deficiency_bounds(source, TARGET, max_pivots=10)
    second = channel_deficiency_bounds(source, TARGET, max_pivots=11)
    assert (
        second.lower_bound < first.lower_bound <= second.upper_bound < first.upper_bound
    )
    combined = ChannelDeficiencyIntervalCertificate(
        source,
        TARGET,
        second.postprocessor,
        first.payoffs,
        first.lower_bound,
        second.upper_bound,
    )
    assert (combined.lower_bound, combined.upper_bound) == (
        Fraction(2, 3),
        Fraction(3, 4),
    )
    assert read_deficiency_certificate(combined.to_json()) == combined


def test_random_small_intermediate_tableaux_bound_the_independent_scores():
    random = Random(10812)
    for _ in range(24):

        def tickets(n, k):
            rows = []
            for _ in range(n):
                row = [0] * k
                for _ in range(5):
                    row[random.randrange(k)] += 1
                rows.append(row)
            return rows

        n = random.randint(1, 3)
        source = tickets(n, random.randint(1, 3))
        target = tickets(n, random.randint(1, 3))
        end = channel_deficiency(source, target)
        for budget in {0, end.pivots // 2, max(0, end.pivots - 1), end.pivots}:
            r = channel_deficiency_bounds(source, target, max_pivots=budget)
            assert (r.lower_bound, r.upper_bound) == independent_endpoints(
                source, target, r.postprocessor, r.payoffs
            )
            assert r.lower_bound <= end.distance <= r.upper_bound


def test_strict_interval_rejects_unsupported_endpoints_and_schema_confusion():
    raw = (HERE / "rectangular-deficiency-interval.json").read_bytes()
    exact = (HERE / "rectangular-deficiency.json").read_bytes()
    with pytest.raises(BoundaryProbeError):
        ChannelDeficiencyCertificate.from_json(raw)
    with pytest.raises(BoundaryProbeError):
        ChannelDeficiencyIntervalCertificate.from_json(exact)
    original = json.loads(raw)
    for fields in [
        {
            "lower_bound": original["upper_bound"],
            "upper_bound": original["lower_bound"],
        },
        {"lower_bound": {"numerator": 0, "denominator": 1}},
        {"upper_bound": {"numerator": 1, "denominator": 1}},
        {"upper_bound": {"numerator": 4, "denominator": 6}},
        {"upper_bound": {"numerator": 1, "denominator": 0}},
        {"lower_bound": {"numerator": False, "denominator": 1}},
        {"schema": "fep-formal.channel-deficiency/v1"},
        {"distance": {"numerator": 1, "denominator": 2}},
        {"postprocessor": [[1, 0, 0], [0, 1, 0]]},
        {"payoffs": [[1, 1, 1], [1, 1, 1], [1, 1, 1]]},
    ]:
        with pytest.raises(ValueError):
            read_deficiency_certificate(json.dumps(original | fields))


def test_cli_bounds_are_opt_in_and_replay_without_the_solver(capsys):
    args = [
        "methods",
        "channel-deficiency",
        "--source",
        json.dumps(SOURCE),
        "--target",
        json.dumps(TARGET),
        "--max-pivots",
        "12",
    ]
    assert cli.main(args) == 1
    assert "undetermined" in capsys.readouterr().out
    assert cli.main([*args, "--bounds"]) == 0
    r = json.loads(capsys.readouterr().out)["result"]
    assert r["stopped_at_limit"] and not r["is_optimal"] and r["pivots"] == 12
    assert cli.main([*args, "--bounds", "--certificate"]) == 0
    certificate = read_deficiency_certificate(capsys.readouterr().out)
    assert isinstance(certificate, ChannelDeficiencyIntervalCertificate)
    assert (certificate.lower_bound, certificate.upper_bound) == (
        Fraction(1, 3),
        Fraction(2, 3),
    )


def test_composed_bounds_keep_lower_witnesses_separate():
    """Reading opposite coordinates is costly in both directions."""
    first = [[1, 0], [1, 0], [0, 1], [0, 1]]
    second = [[1, 0], [0, 1], [1, 0], [0, 1]]
    for p, q in ((first, second), (second, first)):
        fit = channel_deficiency(p, q)
        assert fit.distance == Fraction(1, 2)
        assert independent_endpoints(p, q, fit.postprocessor, fit.payoffs) == (
            fit.distance,
            fit.distance,
        )
    assert channel_deficiency(first, first).distance == 0


def test_rectangular_split_merge_at_independent_scales():
    binary = [[3, 0], [0, 3]]
    split = [[1, 1, 0], [0, 0, 2]]
    scaled = [[5, 5, 0], [0, 0, 10]]
    merge = [[7, 0], [7, 0], [0, 7]]
    for p, q, k in ((binary, split, split), (scaled, binary, merge)):
        rewards = [[0] * len(q[0]) for _ in q]
        assert independent_endpoints(p, q, k, rewards) == (0, 0)
        assert channel_deficiency(p, q).distance == 0
