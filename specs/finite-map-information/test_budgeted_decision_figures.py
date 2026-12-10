"""Check plotted stopping losses and strict deficiency witnesses independently."""

from fractions import Fraction
from itertools import product
from xml.etree import ElementTree

from render_budgeted_decisions import HERE, INTERVAL, paid_losses

from fep_formal.methods import ChannelDeficiencyIntervalCertificate

HALF = Fraction(1, 2)


def tree_loss(p0, p1, e0, e1, price, h):
    """Price every branch on its original mass, including continuations after reveals."""
    if h == 0:
        return min(p0, p1)
    child_masses = ((p0 * (1 - e0), 0), (0, p1 * (1 - e1)), (p0 * e0, p1 * e1))
    buy = price * (p0 + p1) + sum(
        tree_loss(x, y, e0, e1, price, h - 1) for x, y in child_masses
    )
    return min(p0, p1, buy)


def test_stopping_curves_against_full_bellman_tree():
    e0, e1 = Fraction(1, 4), Fraction(3, 4)
    price = Fraction(1, 16)
    totals = [sum(paid_losses(e0, e1, price, k)) for k in range(5)]
    assert totals == [
        HALF,
        Fraction(3, 16),
        Fraction(1, 8),
        Fraction(31, 256),
        Fraction(33, 256),
    ]
    assert tree_loss(HALF, HALF, e0, e1, price, 4) == totals[3]
    assert paid_losses(e0, e1, price, 3) == (Fraction(1, 128), Fraction(29, 256))
    for price in (Fraction(0), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2)):
        for h in range(5):
            assert tree_loss(HALF, HALF, HALF, HALF, price, h) == min(
                sum(paid_losses(HALF, HALF, price, k)) for k in range(h + 1)
            )
    assert paid_losses(HALF, HALF, Fraction(1, 8), 3) == (
        Fraction(1, 16),
        Fraction(7, 32),
    )
    assert paid_losses(HALF, HALF, Fraction(1, 8), 3, buy_after_reveal=True) == (
        Fraction(1, 16),
        Fraction(3, 8),
    )
    p0, p1, price = Fraction(4, 5), Fraction(1, 5), Fraction(1, 12)
    assert price + min(p0 * e0, p1 * e1) == Fraction(7, 30)
    assert tree_loss(p0, p1, e0, e1, price, 1) == p1
    assert tree_loss(p0, p1, e0, e1, price, 2) == Fraction(13, 80)


def test_interval_carries_a_replayable_strict_bound():
    c = ChannelDeficiencyIntervalCertificate.from_json(INTERVAL.read_bytes())
    upper_rows = [
        1
        - sum(
            Fraction(n, sum(row)) * Fraction(g[i], sum(g))
            for n, g in zip(row, c.postprocessor, strict=True)
        )
        for i, row in enumerate(c.source)
    ]
    assert upper_rows == [Fraction(2, 3)] * 3
    assert [list(r) for r in c.target] == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    source_scores = [
        sum(
            Fraction(w * c.payoffs[i][report[j]], sum(row) * len(c.source))
            for i, row in enumerate(c.source)
            for j, w in enumerate(row)
        )
        for report in product(range(3), repeat=2)
    ]
    target_score = sum(c.payoffs[i][i] for i in range(3)) / Fraction(3)
    mean_range = sum(max(row) - min(row) for row in c.payoffs) / Fraction(3)
    assert target_score == mean_range == 1
    assert max(source_scores) == Fraction(2, 3)
    assert (
        (target_score - max(source_scores)) / mean_range
        == c.lower_bound
        == Fraction(1, 3)
    )
    assert max(upper_rows) == c.upper_bound == Fraction(2, 3)
    # Grid includes the exact simulator. Every candidate in this test is
    # evaluated directly on its three chances of reporting the correct input.
    grid = [(a, b, 4 - a - b) for a in range(5) for b in range(5 - a)]
    optimum = min(
        1 - min(Fraction(g[0] + h[0], 8), Fraction(h[1], 4), Fraction(g[2], 4))
        for g, h in product(grid, repeat=2)
    )
    assert c.lower_bound < optimum == HALF < c.upper_bound


def test_alt_text_describes_partial_evidence_and_stopping():
    ns = "{http://www.w3.org/2000/svg}"
    for name, terms in (
        (
            "partial-deficiency.svg",
            ("[1/3,2/3]", "[1/2,1/2]", "without identifying it"),
        ),
        ("paid-observation-stopping.svg", ("7/16", "9/32", "3/112")),
    ):
        svg = ElementTree.parse(HERE / name).getroot()
        assert svg.get("role") == "img" and svg.findtext(ns + "title", "")
        assert all(term in svg.findtext(ns + "desc", "") for term in terms)
