"""Check the support census against directly normalized probabilities."""

from fractions import Fraction as Q
from itertools import product
from math import comb

import homeward_support as support
import pytest


def test_sea_cell17_and_symmetries():
    for row in ((36, 1, 12, 2), (12, 2, 36, 1)):
        a, b, c, d = row
        assert support.compare(*row) == ("reversal", Q(1, 25))
        assert support.compare(b, a, d, c) == ("reversal", Q(24, 25))


@pytest.mark.parametrize(
    "row, category",
    [
        ((0, 0, 4, 1), "undefined"),
        ((2, 1, 2, 1), "agree"),
        ((0, 1, 0, 3), "agree"),
        ((3, 1, 2, 1), "no_crossing"),
        ((5, 3, 3, 1), "no_crossing"),
        ((48, 16, 40, 24), "same_leader"),
        ((24, 8, 16, 16), "posterior_tie"),
    ],
)
def test_controls(row, category):
    assert support.compare(*row)[0] == category


def test_all_small_inputs_by_direct_conditioning():
    # With integer differences bounded by 3, any isolated root has
    # denominator at most 6. A flat equality holds throughout the grid.
    priors = {Q(i, j) for j in range(2, 7) for i in range(1, j)}
    for a, b, c, d in product(range(4), repeat=4):
        outcome, root = support.compare(a, b, c, d)
        if a + b == 0 or c + d == 0:
            assert (outcome, root) == ("undefined", None)
            continue
        matches, crossings = [], []
        for p in priors:
            u, v = p * a + (1 - p) * b, p * c + (1 - p) * d
            q, r = p * a / u, p * c / v
            matches.append(q == r)
            if u == v:
                crossings.append((p, (q - Q(1, 2)) * (r - Q(1, 2))))
        assert all(matches) or not any(matches)
        if all(matches):
            assert (outcome, root) == ("agree", None)
        elif not crossings:
            assert (outcome, root) == ("no_crossing", None)
        else:
            [(p, delta)] = crossings
            assert root == p
            assert outcome == (
                "reversal"
                if delta < 0
                else "same_leader"
                if delta > 0
                else "posterior_tie"
            )


def test_full_census():
    result = support.census()
    counts = result["totals"]
    assert sum(counts.values()) == 3900
    assert counts["undefined"] == 1046
    assert counts["agree"] == 1655
    assert counts["no_crossing"] == 309
    assert counts["reversal"] == 541
    assert len(result["by_cue"]) == 12
    assert all(sum(row.values()) == comb(26, 2) for row in result["by_cue"])


@pytest.mark.parametrize("bad", [-1, 65, 1.0, True])
def test_requires_integer_units_of_one_sixty_fourth(bad):
    with pytest.raises(ValueError, match="units"):
        support.compare(36, 1, 12, bad)
