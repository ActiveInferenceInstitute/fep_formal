"""Exact Homeward instances derived only from the retained reference fixture."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path

import proof_impact

REFERENCE = proof_impact.REFERENCE / "fixtures"
LEAN = Path(__file__).with_name("Homeward.lean")


def matrices(model):
    """Use one denominator per table. Require exact equality, without rounding."""

    def scaled(value, denominator):
        result = Fraction(value) * denominator
        if result.denominator != 1 or result < 0:
            raise ValueError("outside the named instances' dyadic grid")
        return int(result)

    return {
        "A": [[scaled(x, 64) for x in col] for col in zip(*model["A"], strict=True)],
        "B": [
            [
                [
                    (t, scaled(row[s][u], 4))
                    for t, row in enumerate(model["B"])
                    if row[s][u]
                ]
                for u in range(4)
            ]
            for s in range(26)
        ],
        "C": model["C"],
        "D": [scaled(x, 4) for x in model["D"]],
        "E": [scaled(x, 8) for x in model["E"]],
    }


def instances():
    """Recompute each intervention before matching a submitted artifact."""
    reference = matrices(
        proof_impact.generator_module().load_json(
            REFERENCE / "smith_river_homing.geo-infer.json"
        )["matrices"]
    )
    # Marginalize each habitat triple, then apply the same odor law at every cell.
    weak = []
    for col in reference["A"]:
        row = []
        for i in range(0, 12, 3):
            mass, remainder = divmod(sum(col[i : i + 3]), 4)
            if remainder:
                raise ValueError("cue law needs a finer grid")
            row.extend([2 * mass, mass, mass])
        weak.append(row)
    blocked = [
        actions[:2] + [[(i, 4)], [(i, 4)]] for i, actions in enumerate(reference["B"])
    ]
    return {
        "reference": reference,
        "uninformative_odor": dict(reference, A=weak),
        "uniform_habit": dict(reference, E=[2] * 4),
        "no_upstream": dict(reference, B=blocked),
    }


def identify(model):
    """Custom finer grids can still receive a worksheet, without a named witness."""
    try:
        exact = matrices(model)
    except ValueError:
        return None
    return next((name for name, values in instances().items() if exact == values), None)


def declarations():
    models = instances()
    ref = models["reference"]

    def table(name, ty, rows):
        return f"def {name} : {ty} := [\n  " + ",\n  ".join(map(str, rows)) + "]"

    if any(Fraction(x).denominator != 1 for x in ref["C"]):
        raise ValueError("non-integral reference preferences")
    return "\n\n".join(
        [
            table("referenceA", "Cues", ref["A"]),
            table("weakA", "Cues", models["uninformative_odor"]["A"]),
            table("referenceB", "Motion", ref["B"]),
            table("blockedB", "Motion", models["no_upstream"]["B"]),
            f"def preferences : List Int := {[int(x) for x in ref['C']]}",
            f"def initial : List Nat := {ref['D']}",
            f"def referenceE : List Nat := {ref['E']}",
            f"def uniformE : List Nat := {models['uniform_habit']['E']}",
        ]
    )


def render():
    before, rest = LEAN.read_text(encoding="utf-8").split("-- BEGIN EXACT INPUTS\n")
    _, after = rest.split("\n-- END EXACT INPUTS")
    return (
        before
        + "-- BEGIN EXACT INPUTS\n"
        + declarations()
        + "\n-- END EXACT INPUTS"
        + after
    )
