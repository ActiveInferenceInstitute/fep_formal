"""Independently check each budget and the unlimited ceiling without optimization."""

import argparse
from itertools import combinations
from pathlib import Path
from runpy import run_path

_checker = run_path(str(Path(__file__).with_name("verify.py")))
load = _checker["load"]
require = _checker["require"]
cover_exists = _checker["cover_exists"]


def canonical(value):
    require(type(value) is str, "expected a quoted exact rational")
    q = _checker["rational"](value)
    require(str(q) == value, "noncanonical rational")
    return q


def fields(obj, names):
    require(
        isinstance(obj, dict) and set(obj) == set(names), f"expected fields {names}"
    )


def check_layer(entry, k, pairs, margins):
    fields(entry, ("budget", "menu", "margin"))
    require(type(entry["budget"]) is int and entry["budget"] == k, "budget order")
    menu, score = entry["menu"], entry["margin"]
    if not pairs:
        require(menu == [] and score is None, "singleton must use the empty menu")
        return
    if menu is None:
        require(score is None, "an impossible budget has no margin")
        require(not cover_exists(pairs, margins, k), f"budget {k} is feasible")
        return
    require(
        isinstance(menu, list)
        and 0 < len(menu) <= k
        and all(isinstance(s, str) and s in margins for s in menu)
        and len(set(menu)) == len(menu),
        f"invalid menu at budget {k}",
    )
    for i, j in pairs:
        require(any(s[i] != s[j] for s in menu), f"unseparated pair {i}, {j}")
    b = canonical(score)
    require(b == min(margins[s] for s in menu), "incorrect menu margin")
    stronger = [s for s, v in margins.items() if v > b]
    require(not cover_exists(pairs, stronger, k), f"budget {k} permits a better margin")


def check_ceiling(ceiling, entries, pairs, margins):
    fields(ceiling, ("budget", "margin", "pair"))
    margin = entries[-1]["margin"]
    first = next(x["budget"] for x in entries if x["margin"] == margin)
    require(ceiling["margin"] == margin, "incorrect unrestricted margin")
    require(
        type(ceiling["budget"]) is int and ceiling["budget"] == first,
        "incorrect saturation budget",
    )
    pair = ceiling["pair"]
    if not pairs:
        require(pair is None, "no pair on a singleton")
        return
    # At least one pair must remain unsplit even after taking EVERY stronger
    # word. Its existence is a short certificate against unbounded budgets.
    bound = canonical(margin)
    stronger = [s for s, v in margins.items() if v > bound]
    unresolved = sorted((i, j) for i, j in pairs if all(s[i] == s[j] for s in stronger))
    require(unresolved, "no global obstruction")
    require(
        isinstance(pair, list)
        and all(type(i) is int for i in pair)
        and tuple(pair) == unresolved[0],
        "incorrect limiting pair",
    )


def verify_frontier(problem, record):
    """Raise ValueError on bad evidence and return the number of strict cuts."""
    fields(record, ("schema", "points", "cuts", "minimum", "frontier", "ceiling"))
    require(record["schema"] == "decision-frontier/v1", "unknown frontier schema")
    rows = _checker["points"](problem)
    margins = _checker["verified_margins"](rows, record)
    for cut in record["cuts"].values():
        for value in (cut["margin"], *cut["dual"], *cut.get("difference", [])):
            canonical(value)
    entries, m = record["frontier"], len(rows)
    require(isinstance(entries, list) and len(entries) == m, "missing or extra budget")
    pairs = frozenset(combinations(range(m), 2))
    earliest = {}
    for k, entry in enumerate(entries):
        check_layer(entry, k, pairs, margins)
        if entry["menu"] is not None:
            first = earliest.setdefault(entry["margin"], k)
            require(len(entry["menu"]) == first, "redundant tests at this margin")
    require(entries[-1]["menu"] is not None, "no final cover")
    require(
        type(record["minimum"]) is int and record["minimum"] == min(earliest.values()),
        "incorrect minimum",
    )
    check_ceiling(record["ceiling"], entries, pairs, margins)
    return len(margins)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem")
    parser.add_argument("certificate")
    args = parser.parse_args()
    try:
        record = load(args.certificate)
        feasible = verify_frontier(load(args.problem), record)
    except (ValueError, OSError, ArithmeticError) as exc:
        parser.error(str(exc))
    print(
        f"Verified {len(record['frontier'])} budgets, {feasible} strict cuts, "
        f"minimum {record['minimum']}, unrestricted margin {record['ceiling']['margin']}."
    )
