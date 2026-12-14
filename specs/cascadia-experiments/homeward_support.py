"""Enumerate two-location supports using the existing Homeward likelihoods."""

from __future__ import annotations

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations

import homeward_models
import verify_homeward


def compare(a: int, b: int, c: int, d: int) -> tuple[str, Fraction | None]:
    """Compare one cue across two ordered locations, first law then second.

    Each entry is the likelihood numerator with common denominator 64.
    The second result is the mass on the first location at a unique interior
    crossing. Equal rows agree at every prior and have no unique crossing.
    """
    if any(type(t) is not int or not 0 <= t <= 64 for t in (a, b, c, d)):
        raise ValueError("expected integer units of 1/64 in [0, 64]")
    if a + b == 0 or c + d == 0:
        return "undefined", None
    if a * d == b * c:
        return "agree", None
    x, y = a - c, b - d
    if x * y >= 0:
        return "no_crossing", None
    p = Fraction(y, y - x)
    product = (p * a - (1 - p) * b) * (p * c - (1 - p) * d)
    if product == 0:
        return "posterior_tie", p
    return ("reversal" if product < 0 else "same_leader"), p


def census() -> dict:
    """Count each cue and unordered location pair once, independently of visits."""
    files = verify_homeward.verify(False)["files"]
    models = homeward_models.instances()
    reference = models["reference"]["A"]
    weak = models["uninformative_odor"]["A"]
    for table in (reference, weak):
        if len(table) != 26 or any(len(col) != 12 or sum(col) != 64 for col in table):
            raise ValueError("expected 26 probability columns over 12 cues")
    totals = Counter()
    by_cue = []
    for cue in range(12):
        row = Counter()
        for i, j in combinations(range(26), 2):
            outcome, _ = compare(
                reference[i][cue], reference[j][cue], weak[i][cue], weak[j][cue]
            )
            row[outcome] += 1
        by_cue.append(dict(row))
        totals.update(row)
    return {"files": files, "totals": dict(totals), "by_cue": by_cue}


if __name__ == "__main__":
    print(json.dumps(census(), indent=2, sort_keys=True))
