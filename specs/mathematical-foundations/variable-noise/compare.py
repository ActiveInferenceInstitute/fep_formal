"""Regenerate the coordinate table and its standalone reader from exact bracket endpoints."""

import argparse
import csv
import hashlib
import io
import json
import re
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path

import check
import peak

HERE = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def transform(u, v):
    a, b = u
    c, d = v
    check.check(1 <= a <= b <= c <= d, "ordered threshold intervals")
    return {
        "free": u,
        "fixed": v,
        "floor": (1 / b - 1 / c, 1 / a - 1 / d),
        "span": (c - b, d - a),
        "ratio": (c / b, d / a),
    }


def bounds(row):
    return Q(row["lower"]), Q(row["upper"])


def calculate():
    table = HERE / "thresholds.csv"
    peaks = HERE / "peak.json"
    expected, bands = check.calculate()
    check.check_outputs(expected, bands)
    analytic = peak.calculate()
    check.check(
        json.loads(peaks.read_text(encoding="utf-8")) == analytic, "stale peak data"
    )
    with table.open() as f:
        src = list(csv.DictReader(f))
    check.check(len(src) == 258, "expected 129 flips")
    rows = {}
    for i in range(129):
        a, b = src[2 * i : 2 * i + 2]
        check.check(
            a["flip"] == b["flip"] == str(Q(i, 128))
            and a["margins"] == "free"
            and b["margins"] == "fixed",
            "wrong row order",
        )
        rows[Q(i, 128)] = (a["flip"], transform(bounds(a), bounds(b)))
    c_low, c_high = [w + Q(2, 3) for w in bounds(analytic["normalized_maximum"])]
    check.check(c_low**2 < Q(2, 3) < c_high**2, "peak radius bounds")
    root = (Q(3), Q(3))
    fixed = (1 / (1 - c_low), 1 / (1 - c_high))
    for i, item in enumerate(analytic["flip_probabilities"]):
        e = sum(bounds(item)) / 2
        check.check(
            all(abs(e - x) > Q(1, 2**70) for x in rows), "ambiguous grid ordering"
        )
        rows[e] = ("t" if i == 0 else "1−t", transform(root, fixed))
    order = sorted(rows)
    check.check(len(order) == 131, "comparison size")
    for e in order:
        check.check(rows[e][1] == rows[1 - e][1], "reflection mismatch")
    center = rows[Q(1, 2)][1]
    check.check(
        center["ratio"] == (1, 1) and center["span"] == center["floor"] == (0, 0),
        "fair minimum",
    )
    for a, b in pairwise(order[:66]):
        for key in ("ratio", "span"):
            check.check(
                rows[a][1][key][0] > rows[b][1][key][1], "non-decreasing upper measure"
            )
    maximum = rows[order[5]][1]["floor"][0]
    check.check(rows[order[5]][0] == "t", "unexpected location")
    check.check(
        all(
            values["floor"][1] < maximum
            for _, (label, values) in rows.items()
            if label not in {"t", "1−t"}
        ),
        "grid competes with analytic maximum",
    )
    grid = []
    file = io.StringIO()
    out = csv.writer(file, lineterminator="\n")
    out.writerow(("flip", "quantity", "lower", "upper"))
    for e in order:
        label, values = rows[e]
        grid.append(
            [float(e), label, *[float((lo + hi) / 2) for lo, hi in values.values()]]
        )
        for key, (lo, hi) in values.items():
            out.writerow((label, key, lo, hi))
    return file.getvalue(), grid


def projection(template, grid):
    embedded = json.dumps(grid, ensure_ascii=False, separators=(",", ":"))
    html, count = re.subn(
        r"(?m)^([ \t]*const data = )[^;]*;",
        lambda line: line[1] + embedded + ";",
        template,
    )
    check.check(count == 1, "missing or duplicate coordinate data")
    return html


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write",
        action="store_true",
        help="regenerate coordinates.csv and the embedded table",
    )
    table, grid = calculate()
    html = projection((HERE / "coordinates.html").read_text(encoding="utf-8"), grid)
    write = parser.parse_args().write
    for name, data in [("coordinates.csv", table), ("coordinates.html", html)]:
        file = HERE / name
        if write:
            file.write_bytes(data.encode())
        check.check(file.read_bytes() == data.encode(), f"stale {name}")
    print(
        json.dumps(
            {
                "positions": len(grid),
                "quantities": 5,
                "brackets": len(grid) * 5,
                "strict_half_interval_comparisons": 130,
                "reflection_pairs": 65,
                "grid_only_widths_below_peak": 129,
                "reader_sha256": digest(HERE / "coordinates.html"),
                "data_sha256": digest(HERE / "coordinates.csv"),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
