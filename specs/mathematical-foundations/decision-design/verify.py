"""Verify all rational cut witnesses and independently exclude better covers."""

import argparse
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

# Only input decoding is shared with the optimizer.
_data = run_path(str(Path(__file__).with_name("decision_data.py")))
load = _data["load"]
points = _data["points"]
rational = _data["rational"]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def vector(values, size):
    require(isinstance(values, list) and len(values) == size, "invalid witness size")
    return list(map(rational, values))


def check_cut(rows, name, cut):
    """A weighted average of the signed gaps upper bounds their minimum."""
    m, d = len(rows), len(rows[0])
    require(isinstance(cut, dict) and "dual" in cut and "margin" in cut, "invalid cut")
    w = vector(cut["dual"], m)
    require(min(w) >= 0 and sum(w) == 1, f"invalid dual weights for {name}")
    s = [1 if bit == "+" else -1 for bit in name]
    bound = sum(abs(sum(w[i] * s[i] * rows[i][j] for i in range(m))) for j in range(d))
    require(bound == rational(cut["margin"]), f"bad dual bound for {name}")
    if bound == 0:
        require(set(cut) == {"dual", "margin"}, f"invalid zero certificate for {name}")
        return None
    require(
        set(cut) == {"dual", "margin", "difference"}, f"missing comparison for {name}"
    )
    a = vector(cut["difference"], d)
    require(max(map(abs, a)) <= 1, f"comparison outside the unit box for {name}")
    for i, p in enumerate(rows):
        gap = sum(p[j] * a[j] for j in range(d))
        require(s[i] * gap >= bound, f"bad primal witness for {name}")
    return bound


def cover_exists(pairs, words, budget):
    """Branch on a still-indistinguishable pair that has few choices."""
    cuts = [frozenset((i, j) for i, j in pairs if s[i] != s[j]) for s in words]
    choices = {edge: [cut for cut in cuts if edge in cut] for edge in pairs}

    @lru_cache(None)
    def search(left, remaining):
        if not left:
            return True
        if remaining == 0:
            return False
        pair = min(left, key=lambda e: len(choices[e]))
        return any(search(left - cut, remaining - 1) for cut in choices[pair])

    return search(pairs, budget)


def verified_margins(rows, certificate):
    """Verify the entire LP inventory. Return the strictly feasible words."""
    m = len(rows)
    require(
        certificate["points"] == [list(map(str, row)) for row in rows],
        "posterior list mismatch",
    )
    expected = {"+" + "".join(tail) for tail in product("+-", repeat=m - 1)}
    expected.remove("+" * m)
    cuts = certificate["cuts"]
    require(
        isinstance(cuts, dict) and set(cuts) == expected, "incomplete sign inventory"
    )
    margins = {}
    for name in expected:
        bound = check_cut(rows, name, cuts[name])
        if bound is not None:
            margins[name] = bound
    return margins


def verify(problem, certificate):
    rows = points(problem)
    m = len(rows)
    require(
        isinstance(certificate, dict)
        and set(certificate) == {"points", "cuts", "menu", "margin"},
        "bad certificate fields",
    )
    margins = verified_margins(rows, certificate)
    menu = certificate["menu"]
    require(
        isinstance(menu, list)
        and all(isinstance(s, str) and s in margins for s in menu)
        and len(set(menu)) == len(menu),
        "invalid menu",
    )
    pairs = frozenset(combinations(range(m), 2))
    for i, j in pairs:
        require(any(s[i] != s[j] for s in menu), f"unseparated pair {i}, {j}")
    if menu:
        score = min(margins[s] for s in menu)
        require(rational(certificate["margin"]) == score, "incorrect menu margin")
        require(
            not cover_exists(pairs, margins, len(menu) - 1), "a smaller menu exists"
        )
        stronger = [name for name, margin in margins.items() if margin > score]
        require(
            not cover_exists(pairs, stronger, len(menu)), "a better margin is possible"
        )
    else:
        require(certificate["margin"] is None, "an empty menu has no margin")
    return len(margins)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem")
    parser.add_argument("certificate")
    args = parser.parse_args()
    record = load(args.certificate)
    viable = verify(load(args.problem), record)
    print(
        f"Verified {len(record['points'])} distinct occupied posteriors, "
        f"{viable}/{len(record['cuts'])} feasible cuts, "
        f"{len(record['menu'])} tests, margin {record['margin']}."
    )
