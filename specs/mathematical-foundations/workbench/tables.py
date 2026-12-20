"""Emit only independently verified rational example tables for the workbench."""

import json
from pathlib import Path
from runpy import run_path

DESIGN = Path(__file__).resolve().parents[1] / "decision-design"


def tables():
    solver = run_path(str(DESIGN / "frontier.py"))
    verifier = run_path(str(DESIGN / "verify_frontier.py"))
    checked = {}
    for path in sorted((DESIGN / "examples").glob("*.json")):
        item = solver["solve_frontier"](solver["load"](path))
        verifier["verify_frontier"](verifier["load"](path), item)
        checked[path.stem] = item
    return checked


if __name__ == "__main__":
    print(json.dumps(tables(), sort_keys=True, separators=(",", ":")))
