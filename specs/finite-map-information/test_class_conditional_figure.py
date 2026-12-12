"""Verify the two completions and their public, accessible rendering."""

from fractions import Fraction
from pathlib import Path
from xml.etree import ElementTree

from render_class_conditional import decompose


def test_two_conditional_laws_restore_the_same_ten_case_joint():
    priors, first, joint = decompose(0)
    _, fourth, other_joint = decompose(3)
    assert priors == (Fraction(1, 2), Fraction(1, 2), 0)
    assert (
        first[:2]
        == fourth[:2]
        == (
            (Fraction(3, 5), Fraction(1, 5), Fraction(1, 5), 0),
            (Fraction(1, 5), Fraction(3, 5), Fraction(1, 5), 0),
        )
    )
    assert first[2] == (1, 0, 0, 0)
    assert fourth[2] == (0, 0, 0, 1)
    assert joint == other_joint
    assert [[10 * value for value in row] for row in zip(*joint, strict=True)] == [
        [3, 1, 0],
        [1, 3, 0],
        [1, 1, 0],
        [0, 0, 0],
    ]


def test_svg_exposes_the_two_completions_and_joint_rows_as_text():
    svg = ElementTree.parse(Path(__file__).with_name("class-conditional.svg")).getroot()
    ns = "{http://www.w3.org/2000/svg}"
    assert svg.get("role") == "img"
    assert svg.find(".//" + ns + "image") is None
    assert "zero probability" in svg.findtext(ns + "title", "")
    description = svg.findtext(ns + "desc", "")
    assert "first or fourth observation" in description
    assert "(3/10, 1/10, 0), (1/10, 3/10, 0), (1/10, 1/10, 0), (0, 0, 0)" in description
