"""Recompute plotted horizon laws and independently check the rectangular example."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
from xml.etree import ElementTree

from render_decision_certificates import FIXTURE, read_count_laws

from fep_formal.methods import ChannelDeficiencyCertificate

HERE = Path(__file__).resolve().parent


def test_horizon_risks_against_truth_indexed_observation_words():
    for n, e in product(
        range(6), (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1))
    ):
        independent, copies = read_count_laws(e, n)
        for copied, histogram in ((False, independent), (True, copies)):
            counts = [Fraction(0)] * (n + 1)
            joint = defaultdict(lambda: [Fraction(0), Fraction(0)])
            for truth in (0, 1):
                # With copies, a single draw generates the whole record.
                draws = 1 if copied and n else n
                for visible in product((False, True), repeat=draws):
                    k = sum(visible)
                    mass = Fraction(1, 2) * (1 - e) ** k * e ** (draws - k)
                    words = tuple(truth if v else None for v in visible)
                    word = words * n if copied else words
                    joint[word][truth] += mass
                    counts[sum(x is not None for x in word)] += mass
            assert tuple(counts) == histogram
            assert sum(min(row) for row in joint.values()) == histogram[0] / 2
            assert sum(counts) == 1


def test_canonical_fixture_attains_the_two_row_midpoint_and_payoff_gap():
    cert = ChannelDeficiencyCertificate.from_json(FIXTURE.read_bytes())
    target = [tuple(Fraction(x, sum(row)) for x in row) for row in cert.target]
    output = [tuple(Fraction(x, sum(row)) for x in row) for row in cert.postprocessor]
    coin = (Fraction(1, 2), Fraction(1, 2))
    assert [tuple(Fraction(x, sum(row)) for x in row) for row in cert.source] == [
        coin,
        coin,
    ]
    simulated = tuple(sum(weights) / 2 for weights in zip(*output, strict=True))
    assert simulated == tuple(sum(weights) / 2 for weights in zip(*target, strict=True))
    for row in target:
        assert (
            sum(abs(a - b) for a, b in zip(simulated, row, strict=True)) / 2
            == cert.distance
        )
    # Score every deterministic report map from two source outputs to three reports.
    source_scores = {
        sum(
            Fraction(cert.payoffs[t][report[y]], 4)
            for t, y in product(range(2), repeat=2)
        )
        for report in product(range(3), repeat=2)
    }
    assert source_scores == {Fraction(1, 2)}
    target_score = sum(
        target[t][k] * cert.payoffs[t][k] / 2 for t in range(2) for k in range(3)
    )
    assert target_score == Fraction(7, 8)
    assert cert.distance == target_score - max(source_scores) == Fraction(3, 8)


def test_print_assets_expose_numerical_summaries():
    ns = "{http://www.w3.org/2000/svg}"
    for name, phrases in (
        (
            "erasure-horizon.svg",
            ("no reading", "1/4, 1/8, 1/16, 1/32, 1/64", "1/2, 0, 0, 1/2"),
        ),
        (
            "rectangular-certificate.svg",
            ("3/8, 1/4, 3/8", "total variation distance 3/8", "at most 1/2"),
        ),
    ):
        svg = ElementTree.parse(HERE / name).getroot()
        assert svg.get("role") == "img" and svg.findtext(ns + "title", "")
        assert all(phrase in svg.findtext(ns + "desc", "") for phrase in phrases)
