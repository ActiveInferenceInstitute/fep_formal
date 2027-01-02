"""Exercise the inventory boundaries, including false computational claims."""

import json
import unittest
from pathlib import Path

from links import join
from profiles import CHOICE, PROGRAM, check_limits, classify, limits, parse, totals
from research import modules, omission

OWNERS = {"ExactControl": Path("specs/theorem-foundations/ExactControl.lean")}
BASE = {
    "module": "ExactControl",
    "kind": "theorem",
    "name": "example",
    "axioms": [],
    "statement_axioms": [],
    "definitions": [],
    "line": 1,
    "internal": False,
    "private": False,
    "conclusion": "Exists",
}
END = {"module": "ExactControl", "count": 1}


def record(**fields):
    return classify({**BASE, **fields}, OWNERS)


def stream(*items):
    return "\n".join("FEP_INVENTORY " + json.dumps(item) for item in items)


class InventoryTests(unittest.TestCase):
    def test_independent_axes(self):
        r = record(axioms=[CHOICE], definitions=[["ExactControl", ["f", "compiled"]]])
        self.assertEqual(r["execution"], "compiled-reference")
        self.assertEqual(r["choice"], "proof-only")
        self.assertEqual(r["conclusion"], "Exists")
        self.assertEqual(r["realization"], "existence-in-prop")
        self.assertEqual(
            record(conclusion="Nonempty")["realization"], "existence-in-prop"
        )
        self.assertEqual(record(conclusion="Or")["realization"], "disjunction-in-prop")
        self.assertEqual(record(conclusion="Not")["realization"], "proof-only")
        self.assertEqual(record()["execution"], "no-project-definition")
        self.assertEqual(record(axioms=["propext"])["foundation"], "extensional")
        self.assertEqual(
            record(axioms=[CHOICE], statement_axioms=[CHOICE])["choice"], "statement"
        )
        self.assertEqual(
            record(
                definitions=[
                    ["ExactControl", ["x", "noncomputable"]],
                    ["ExactControl", ["f", "compiled"]],
                ]
            )["execution"],
            "mixed",
        )

    def test_strict_axioms(self):
        for fields in (
            {"kind": "axiom"},
            {"axioms": ["sorryAx"]},
            {"axioms": ["extra"]},
            {"axioms": [CHOICE, CHOICE]},
            {"statement_axioms": [CHOICE]},
            {"definitions": [["ExactControl", ["x", "sorry"]]]},
        ):
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                record(**fields)

    def test_complete_reports(self):
        rows = parse(stream(BASE, END), set(OWNERS), OWNERS)
        self.assertEqual(totals(rows)["theorems"], 1)
        for data in [
            "",
            stream(BASE),
            stream(END),
            stream(BASE, BASE, END),
            stream(BASE, END, END),
            stream(BASE, END, BASE),
            stream({**BASE, "module": "Unexpected"}, END),
            stream(BASE, {**END, "count": True}),
            "diagnostic\n" + stream(BASE, END),
        ]:
            with self.subTest(data=data), self.assertRaises(ValueError):
                parse(data, set(OWNERS), OWNERS)

    def test_verified_program_needs_compilation_and_choice_free_proof(self):
        app = {"name": PROGRAM + "plan_optimal"}
        symbols = [["ExactControl", [PROGRAM + "plan", "compiled"]]]
        with self.assertRaises(ValueError):
            record(**app)
        with self.assertRaises(ValueError):
            record(**app, definitions=symbols, axioms=[CHOICE])
        self.assertEqual(
            record(**app, definitions=symbols)["execution"], "verified-plan"
        )

    def test_per_theorem_budget(self):
        old = limits([record(private=True)])
        check_limits([record()], old)
        for rows in (
            [],
            [record(axioms=[CHOICE])],
            [record(axioms=[CHOICE], statement_axioms=[CHOICE])],
            [record(), record(name="new", axioms=[CHOICE])],
        ):
            with self.assertRaises(ValueError):
                check_limits(rows, old)
        check_limits([record()], limits([record(axioms=[CHOICE])]))

    def test_policy_is_closed_and_unambiguous(self):
        for policy in (
            {},
            {"X": []},
            {"X": ["unknown x"]},
            {"X": ["reviewed x", "free x"]},
        ):
            with self.assertRaises(ValueError):
                check_limits([record()], policy)
        prior = limits([record(axioms=[CHOICE])])
        with self.assertRaises(ValueError):
            check_limits([record(axioms=[CHOICE], statement_axioms=[CHOICE])], prior)

    def test_ontology_links_preserve_module_and_model_identity(self):
        binding = {
            "module": "ExactControl",
            "symbol": "example",
            "term_id": "term-fee",
            "relation": "represents",
            "gnn_labels": ["Fee"],
            "gnn_resolved": ["Fee"],
        }
        data = {
            "bindings": [binding],
            "sources": {},
            "binding_sha256": "demo",
            "labels": {
                "Fee": {
                    "declared": True,
                    "ontology_term_id": "term-fee",
                    "gnn_term_id": "term-fee",
                },
                "Other": {"declared": False},
                "Blank": {
                    "declared": True,
                    "ontology_term_id": None,
                    "gnn_term_id": None,
                },
            },
            "annotations": [
                {"model": "finite", "variable": "F", "label": "Fee"},
                {"model": "continuous", "variable": "F", "label": "Other"},
                {"model": "continuous", "variable": "G", "label": "Blank"},
            ],
        }
        report = join([record()], data)
        linked, unknown, blank = report["variables"]
        self.assertEqual(linked["theorems"][0]["name"], "example")
        self.assertEqual(unknown["status"], "undeclared")
        self.assertEqual(blank["status"], "unresolved")
        self.assertFalse(unknown["theorems"] or blank["theorems"])
        for rows in (
            [],
            [record(private=True)],
            [record(), record()],
            [{**record(), "module": "Wrong"}],
        ):
            with self.assertRaises(ValueError):
                join(rows, data)
        with self.assertRaises(ValueError):
            join([record()], {**data, "bindings": [binding, binding]})
        with self.assertRaises(ValueError):
            join([record()], {**data, "annotations": data["annotations"] * 2})
        data["labels"]["Fee"]["gnn_term_id"] = "term-changed"
        with self.assertRaises(ValueError):
            join([record()], data)

    def test_distinct_consumers_and_exclusions(self):
        inputs = [Path("specs/a/Audit.lean"), Path("specs/b/Audit.lean")]
        self.assertEqual(set(modules(inputs).values()), set(inputs))
        for path in (
            "specs/done/X.lean",
            "specs/m/evidence/T.lean",
            "specs/a/spikes/reject-x.lean",
        ):
            self.assertIsNotNone(omission(Path(path)))
        self.assertIsNone(omission(Path("specs/a/Observed.lean")))


if __name__ == "__main__":
    unittest.main()
