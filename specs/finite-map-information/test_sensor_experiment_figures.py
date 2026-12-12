"""Replay the two sensor figures with exact finite decisions and channel matrices."""

from fractions import Fraction
from itertools import product
from pathlib import Path
from xml.etree import ElementTree

import pytest
from render_sensor_experiments import paired_reports, simulation_bounds

HERE = Path(__file__).resolve().parent


@pytest.mark.parametrize("independent", (False, True))
def test_repeated_report_tables_and_risks_match_all_decision_rules(independent):
    # Eight equiprobable trials, recorded as (hidden bit, two report codes).
    # Codes 0 and 2 reveal the truth; code 1 denotes erasure.
    cases = [
        (truth, 1 if e1 else 2 * truth, 1 if (e2 if independent else e1) else 2 * truth)
        for truth, e1, e2 in product((0, 1), repeat=3)
    ]
    joint, risk = paired_reports(independent=independent)
    for i, j in product(range(3), repeat=2):
        assert joint[i][j] == Fraction(sum((x, y) == (i, j) for _, x, y in cases), 8)
    marginals = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)]
    assert (
        list(map(sum, joint)) == list(map(sum, zip(*joint, strict=True))) == marginals
    )
    best = min(
        sum(rule[3 * x + y] != truth for truth, x, y in cases)
        for rule in product((0, 1), repeat=9)
    )
    assert (
        risk == Fraction(best, 8) == (Fraction(1, 8) if independent else Fraction(1, 4))
    )


def test_oriented_simulations_and_all_grid_postprocessors():
    steps = [Fraction(i, 8) for i in range(5)]
    reports = [Fraction(i, 8) for i in range(9)]

    # A binary postprocessor reports 1 with probabilities u and v on
    # observing 0 and 1, respectively. This includes asymmetric rules.
    def cost(p, q, u, v):
        row0 = (1 - p) * u + p * v
        row1 = p * u + (1 - p) * v
        return max(abs(row0 - q), abs(row1 - (1 - q)))

    for p, q in product(steps, repeat=2):
        relay, lower, upper = simulation_bounds(p, q)
        assert all(cost(p, q, u, v) >= lower for u, v in product(reports, repeat=2))
        assert cost(p, q, relay, 1 - relay) == lower == upper == max(0, p - q)
    assert simulation_bounds(Fraction(3, 8), Fraction(1, 4)) == (
        0,
        Fraction(1, 8),
        Fraction(1, 8),
    )
    assert simulation_bounds(Fraction(1, 4), Fraction(3, 8)) == (Fraction(1, 4), 0, 0)


@pytest.mark.parametrize(
    ("filename", "words"),
    (
        (
            "repeated-erasure.svg",
            ("double-erasure", "minimum error 1/8", "minimum error 1/4"),
        ),
        ("directed-deficiency.svg", ("total variation", "In reverse", "1/8 and zero")),
    ),
)
def test_svg_descriptions_include_the_compared_quantities(filename, words):
    svg = ElementTree.parse(HERE / filename).getroot()
    ns = "{http://www.w3.org/2000/svg}"
    assert svg.get("role") == "img"
    assert svg.find(".//" + ns + "image") is None
    assert svg.findtext(ns + "title", "")
    assert all(word in svg.findtext(ns + "desc", "") for word in words)
