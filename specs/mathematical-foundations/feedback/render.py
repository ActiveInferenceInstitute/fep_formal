"""Refresh the data block of the offline figure, preserving authored markup."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from experiment import World, episode
from testing import best

PATH = Path(__file__).with_name("figure.html")
BEGIN = '<script type="application/json" id="cases">'
POWER = '<script type="application/json" id="power-data">'
END = "</script>"


def render():
    original = PATH.read_text(encoding="utf-8")
    before, rest = original.split(BEGIN)
    _, after = rest.split(END, 1)
    stale = World(0.3, 0.45, 0.65)
    rows = []
    for i in range(17):
        report = episode(World(0.8, 0.75, 0.65), stale, eta=i / 4)
        rows.append({k: round(v, 12) for k, v in report.items()})
    left, rest = after.split(POWER)
    _, right = rest.split(END, 1)
    tests = [best(n) for n in range(81)]
    powers = [round(float(row["power"]), 12) for row in tests]
    return (
        before
        + BEGIN
        + json.dumps(rows, allow_nan=False, indent=2)
        + END
        + left
        + POWER
        + json.dumps(powers, allow_nan=False, indent=2)
        + END
        + right
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    if parser.parse_args().check:
        if render() != PATH.read_text(encoding="utf-8"):
            raise SystemExit("feedback figure data have drifted")
    else:
        PATH.write_text(render(), encoding="utf-8")
