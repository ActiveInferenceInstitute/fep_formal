"""Fast, offline regression tests for the decision supplement replay."""

import io
import json
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from compiler import parse_reports, validate_axioms, validate_tools
from evidence import encoded, load, pending, seal, snapshot, validate
from inventory import ROOTS, inventory
from lean_source import digest, external_imports, parse
from main import arguments
from runner import run


class LeanInputs(unittest.TestCase):
    def test_nested_comments_and_literals_preserve_lines(self):
        source = r"""import Alpha -- import Fake
/-! /- example -/
theorem counterfeit : True := by sorry
#print axioms counterfeit -/
namespace FEP.Example
def literal := "escaped \" /- theorem x"
def quoted := r##"inner "#
#print axioms Fake
/- "##
noncomputable section
private theorem hidden : True := trivial
@[simp] lemma real' : True := trivial
end
end FEP.Example
#print axioms FEP.Example.real'
"""
        obj = parse("Example", source.encode())
        self.assertEqual(obj.imports, ("Alpha",))
        self.assertEqual(obj.declarations, {"FEP.Example.real'": 12})
        self.assertEqual(obj.reports, ("FEP.Example.real'",))
        self.assertEqual(external_imports(source.encode()), ["Alpha"])

    def test_nested_scope_and_multiline_theorem(self):
        doc = parse(
            "Example",
            b"""namespace A
namespace B.C
section Foo
theorem found
 (x : Nat) : x = x := rfl
end Foo
end B.C
end A""",
        )
        self.assertEqual(doc.declarations, {"A.B.C.found": 4})

    def test_reject_malformed_sources(self):
        for text in (
            "/- nested /- closes -/",
            "-/ import Real",
            '"unterminated',
            'r##"oops"#',
            "import",
            "import A B",
            "import A\nimport A",
            "namespace A\nimport B\nend A",
            "namespace A\nend B",
            "namespace A",
            "theorem",
            "theorem no_signature",
            "theorem no_signature\n#print axioms no_signature",
            "theorem bogus : True := by sorry",
            "axiom bogus : True",
            "lemma a : True := trivial\ntheorem a : True := trivial",
            "theorem a : True := trivial theorem b : True := trivial",
            "#print axioms",
            "#print axioms Foo Foo",
            "#print axioms Foo.f??",
        ):
            with self.subTest(text=text), self.assertRaises(ValueError):
                parse("Fake", text.encode())

    def test_deceptive_source_tokens_stay_separate(self):
        with self.assertRaises(ValueError):
            parse("Example", b"#print axioms FEP.Ex/- do not join -/ample")


class AxiomReports(unittest.TestCase):
    ok = "'F.x' depends on axioms: [propext, Classical.choice, Quot.sound]\n"

    def test_empty_and_standard_reports(self):
        result = parse_reports(
            self.ok + "'F.y'' does not depend on any axioms\n",
            iter(["F.x", "F.y'"]),
        )
        self.assertEqual(result["F.y'"], [])
        self.assertEqual(result["F.x"], ["propext", "Classical.choice", "Quot.sound"])

    def test_unexpected_malformed_and_duplicate_reports(self):
        for output in (
            "",
            self.ok.replace("F.x", "F.y"),
            self.ok + self.ok,
            "comment " + self.ok,
            self.ok + "unexpected\n",
            self.ok.replace("propext", "sorryAx"),
            self.ok.replace("propext", "Quot.sound"),
            self.ok.replace("]", ", ]"),
            self.ok.replace("]", ""),
        ):
            with self.subTest(output=output), self.assertRaises(ValueError):
                parse_reports(output, ["F.x"])

    def test_receipt_axiom_map_requires_exact_coverage(self):
        for reports in (
            [],
            {},
            {"F.x": [1]},
            {"F.x": [], "F.y": []},
            {"F.x": ["sorryAx"]},
        ):
            with self.subTest(reports=reports), self.assertRaises(ValueError):
                validate_axioms(reports, iter(["F.x"]))

    def test_wrapped_axiom_reports_are_joined_before_validation(self):
        wrapped = (
            "'F.long_theorem_name' depends on axioms: [propext,\n"
            " Classical.choice,\n"
            " Quot.sound]\n"
            "'F.y' does not depend on any axioms\n"
        )
        result = parse_reports(wrapped, iter(["F.long_theorem_name", "F.y"]))
        self.assertEqual(
            result["F.long_theorem_name"],
            ["propext", "Classical.choice", "Quot.sound"],
        )
        self.assertEqual(result["F.y"], [])
        with self.assertRaises(ValueError):
            parse_reports("'F.x' depends on axioms: [propext,\n", iter(["F.x"]))


class MiniatureSuite(unittest.TestCase):
    """Construct a disposable module pair and an actual child-process program."""

    def setUp(self):
        area = tempfile.TemporaryDirectory()
        self.addCleanup(area.cleanup)
        self.root = Path(area.name).resolve()
        self.src = self.root / "specs/mathematical-foundations"
        self.src.mkdir(parents=True)
        (self.src / "verify_decision_policy.sh").write_text("#!/bin/sh\n")
        self.driver = self.src / "ResolutionToReturnChecks.lean"
        self.proof = self.src / "ResolutionToReturn.lean"
        self.program = self.src / "check_resolution_to_return.py"
        self.proof.write_text(
            "namespace FEP.X\ntheorem a : True := trivial\nend FEP.X\n"
        )
        self.driver.write_text("import ResolutionToReturn\n#print axioms FEP.X.a\n")
        self.program.write_text('print("ok")\n')
        self.receipt = self.root / "out/receipt.json"
        self.selection = ["--group", "resolution", "--numerical"]

    def invoke(self, verify=False):
        opts = arguments(
            [
                *self.selection,
                "--verify-receipt" if verify else "--receipt",
                str(self.receipt),
            ]
        )
        with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            run(self.src, opts)

    def test_cycle_and_missing_dependency(self):
        for dep in ("Absent", "ResolutionToReturnChecks"):
            self.proof.write_text(f"import {dep}\n")
            with self.subTest(dep=dep), self.assertRaises(ValueError):
                inventory(self.src, ["resolution"])

    def test_driver_must_import_the_proof(self):
        self.driver.write_text("#print axioms FEP.X.a\n")
        with self.assertRaises(ValueError):
            inventory(self.src, ["resolution"])

    def test_fake_requests_do_not_satisfy_coverage(self):
        for cmd in (
            "-- #print axioms FEP.X.a",
            "/- /- inside -/ #print axioms FEP.X.a -/",
            'def s := "#print axioms FEP.X.a"',
            "#print axioms FEP.X.b",
            "#print axioms FEP.X.a\n#print axioms a",
        ):
            self.driver.write_text(f"import ResolutionToReturn\n{cmd}\n")
            with self.subTest(cmd=cmd), self.assertRaises(ValueError):
                inventory(self.src, ["resolution"])

    def test_ambiguous_unqualified_requests(self):
        self.proof.write_text(
            self.proof.read_text() + "theorem Other.a : True := trivial\n"
        )
        self.driver.write_text(
            "import ResolutionToReturn\n#print axioms a\n#print axioms Other.a\n"
        )
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            inventory(self.src, ["resolution"])

    def test_scope_and_source_binding(self):
        self.invoke()
        self.invoke(verify=True)
        data, binding = snapshot(self.src, ["resolution"], "numerical")
        doc = load(self.receipt)
        self.assertEqual(doc["status"], "passed")
        self.assertEqual(doc["inventory_sha256"], digest(encoded(data)))
        for changed in ("scope", "sources", "inventory_sha256"):
            altered = seal({**binding, changed: {}}, doc["results"])
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                validate(altered, self.root, data, binding)
        self.proof.write_text(self.proof.read_text() + "-- changed\n")
        with self.assertRaisesRegex(ValueError, "mismatch"):
            self.invoke(verify=True)

    def test_tampered_or_incomplete_results(self):
        self.invoke()
        data, binding = snapshot(self.src, ["resolution"], "numerical")
        doc = load(self.receipt)
        doc["completed_utc"] = "2030-01-01T00:00:00+00:00"
        with self.assertRaisesRegex(ValueError, "checksum"):
            validate(doc, self.root, data, binding)
        for results in (
            {},
            {"numerical": {}},
            {
                "numerical": {
                    self.program.name: {"exit": False, "output_sha256": "a" * 64}
                }
            },
            {"numerical": {self.program.name: {"exit": 0, "output_sha256": "xyz"}}},
        ):
            with self.subTest(results=results), self.assertRaises(ValueError):
                validate(seal(binding, results), self.root, data, binding)

    def test_preflight_failure_invalidates_old_success(self):
        self.invoke()
        self.proof.unlink()
        with self.assertRaises(ValueError):
            self.invoke()
        self.assertEqual(load(self.receipt)["status"], "failed")

    def test_failed_child_invalidates_old_success(self):
        self.invoke()
        self.program.write_text("raise SystemExit(17)\n")
        with self.assertRaisesRegex(RuntimeError, "exited 17"):
            self.invoke()
        self.assertEqual(load(self.receipt)["status"], "failed")
        with self.assertRaises(ValueError):
            self.invoke(verify=True)

    def test_changed_inputs_mid_run(self):
        self.program.write_text(
            'from pathlib import Path\nPath(__file__).write_text("print(42)")\n'
        )
        with self.assertRaisesRegex(ValueError, "changed during replay"):
            self.invoke()
        self.assertEqual(load(self.receipt)["status"], "failed")

    def test_interruption_and_competing_writer(self):
        self.invoke()
        with self.assertRaises(KeyboardInterrupt), pending(self.receipt):
            self.assertEqual(load(self.receipt)["status"], "running")
            raise KeyboardInterrupt()
        self.assertEqual(load(self.receipt)["status"], "failed")
        with (
            self.assertRaisesRegex(ValueError, "replaced"),
            pending(self.receipt) as publish,
            pending(self.receipt),
        ):
            publish({})
        self.assertNotEqual(load(self.receipt)["status"], "passed")

    def test_do_not_replace_unrelated_files_or_symlinks(self):
        self.receipt.parent.mkdir()
        self.receipt.write_text('{"other": 1}')
        with self.assertRaises(ValueError):
            self.invoke()
        self.assertEqual(self.receipt.read_text(), '{"other": 1}')
        self.receipt.unlink()
        self.receipt.symlink_to(self.proof)
        with self.assertRaises(ValueError):
            self.invoke()
        self.assertTrue(self.receipt.is_symlink())

    def test_duplicate_json_keys(self):
        self.receipt.parent.mkdir()
        self.receipt.write_text(
            '{"schema":"fep-decision-replay-v1","status":"failed","status":"passed"}'
        )
        with self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
            load(self.receipt)


class Checkout(unittest.TestCase):
    def test_public_inventory_and_legacy_roster(self):
        result = subprocess.run(
            ["bash", HERE.parent / "verify_decision_policy.sh", "--json"],
            cwd=HERE,
            capture_output=True,
            check=True,
        )
        data = json.loads(result.stdout)
        self.assertEqual(data, inventory(HERE.parent, list(ROOTS)))
        self.assertEqual(result.stdout, encoded(data))
        self.assertEqual(data["schema"], "fep-decision-inventory-v1")
        legacy = sorted(
            row["name"]
            for row in data["theorems"]
            if {"geometry", "design", "feedback", "observations"}.intersection(
                row["groups"]
            )
            and row["module"].removesuffix("Checks")
            not in {"DecisionFrontier", "JointRiskMargins"}
        )
        self.assertEqual(len(legacy), 381)
        # Qualified declaration names at the stochastic composition extension, in
        # lexical order with LF separators.
        self.assertEqual(
            digest("\n".join(legacy).encode()),
            "e2a484d7d79775c04999cac74d8870ea33fe4442d715285ff3fe3461ae8aad49",
        )
        for row in data["theorems"]:
            line = (HERE.parent / row["file"]).read_text().splitlines()[row["line"] - 1]
            self.assertIn(row["name"].split(".")[-1], line)

    def test_purchase_drivers_and_shared_program(self):
        # Both sets of axiom requests on main at e2b689a8, including the
        # four worked examples declared in SelectiveReportChecks itself.
        selected = inventory(HERE.parent, ["purchase"])
        names = sorted(t["name"] for t in selected["theorems"])
        self.assertEqual(len(names), 36)
        self.assertEqual(
            digest("\n".join(names).encode()),
            "39ece9ffc8fdd20ec6a13bd3c6c6daab74b8a21f43c6039c1935056bb678ea02",
        )
        requests = sorted(r for m in selected["modules"] for r in m["reports"])
        self.assertEqual(requests, names)
        union = inventory(HERE.parent, ["design", "purchase"])
        shared = [
            row["groups"]
            for row in union["numerical"]
            if row["file"] == "check_joint_risk_margins.py"
        ]
        self.assertEqual(shared, [["design", "purchase"]])

    def test_full_replay_preserves_main_and_workbench_declarations(self):
        # Union of the 525 names audited by ea0d4226 and the 412 on 6bab34e8.
        # Include examples declared in check drivers, not only the proof modules.
        # The marginal/asymmetric extensions and their combination add 73 proofs
        # and four worked examples.
        data = inventory(HERE.parent, list(ROOTS))
        names = sorted(t["name"] for t in data["theorems"])
        self.assertEqual(len(names), 685)
        self.assertEqual(
            digest("\n".join(names).encode()),
            "24ad0e3803bf00cc45072a2cfa6094005f88cb41d45e02423b912c1678b88437",
        )
        requests = sorted(
            name
            for module in data["modules"]
            if module["role"] == "checks"
            for name in module["reports"]
        )
        self.assertEqual(requests, names)

    def test_report_groups_follow_imports_but_select_their_own_checks(self):
        for group, checks, programs in (
            (
                "capacity",
                ["CapacityReportChecks", "MixtureReportChecks", "SimplexReportChecks"],
                [
                    "check_capacity_report.py",
                    "check_mixture_report.py",
                    "check_simplex_report.py",
                ],
            ),
            (
                "robustness",
                [
                    "SwitchReportChecks",
                    "DriftReportChecks",
                    "SafeReportChecks",
                    "SafeMarginalReportChecks",
                    "SafeAsymmetricReportChecks",
                    "SafeAsymmetricMarginalReportChecks",
                    "RadiusReportChecks",
                ],
                [
                    "check_switch_report.py",
                    "check_drift_report.py",
                    "check_safe_report.py",
                    "check_safe_marginal_report.py",
                    "check_safe_asymmetric_report.py",
                    "check_safe_asymmetric_marginal_report.py",
                    "check_radius_report.py",
                ],
            ),
        ):
            with self.subTest(group=group):
                data = inventory(HERE.parent, arguments(["--group", group]).groups)
                self.assertEqual(
                    [m["name"] for m in data["modules"] if m["role"] == "checks"],
                    checks,
                )
                self.assertIn("SelectiveReport", {m["name"] for m in data["modules"]})
                self.assertEqual(
                    [row["file"] for row in data["numerical"]],
                    programs,
                )

    def test_group_union_and_actual_import_order(self):
        chosen = arguments(
            ["--group", "feedback", "--group", "geometry", "--group", "feedback"]
        )
        self.assertEqual(chosen.groups, ["geometry", "feedback"])
        data = inventory(HERE.parent, chosen.groups)
        visited = set()
        for row in data["modules"]:
            self.assertNotIn(row["name"], visited)
            for dep in row["imports"]:
                if not dep.startswith(("Mathlib.", "FepSketches.")):
                    self.assertIn(dep, visited)
            visited.add(row["name"])
        expected = {
            t["name"]
            for group in chosen.groups
            for t in inventory(HERE.parent, [group])["theorems"]
        }
        self.assertEqual(expected, {t["name"] for t in data["theorems"]})

    def test_driver_proofs_and_dependencies_in_focused_runs(self):
        # Resolution imports two *proofs* whose own drivers contain witnesses.
        # Only an explicit selection of those drivers brings the witnesses in.
        resolution = inventory(HERE.parent, ["resolution"])
        roles = {row["name"]: row["role"] for row in resolution["modules"]}
        for proof in ("ObservationLimit", "DiscountedControl"):
            self.assertEqual(roles[proof], "proof")
            self.assertNotIn(proof + "Checks", roles)
            self.assertTrue(any(t["module"] == proof for t in resolution["theorems"]))
        focused = inventory(HERE.parent, ["observations", "feedback"])
        requests = {row["name"]: row["reports"] for row in focused["modules"]}
        proofs = [t for t in focused["theorems"] if t["module"].endswith("Checks")]
        self.assertEqual(len(proofs), 23)
        for t in proofs:
            self.assertIn(t["name"], requests[t["module"]])

    def test_complete_numerical_inventory_and_source_binding(self):
        data, binding = snapshot(HERE.parent, list(ROOTS), "all")
        scripts = {path.name for path in HERE.parent.glob("check_*.py")}
        scripts.update(
            {"decision-design/test_menu.py", "decision-design/test_frontier.py"}
        )
        self.assertEqual({row["file"] for row in data["numerical"]}, scripts)
        sources = binding["sources"]
        for file in (
            *scripts,
            "decision-design/decision_data.py",
            "decision-design/verify_frontier.py",
            "decision-design/examples/octagon.json",
            "decision-design/near-line-certificate.json",
        ):
            self.assertEqual(
                sources["specs/mathematical-foundations/" + file],
                digest((HERE.parent / file).read_bytes()),
            )
        for file in (
            "lean/lean-toolchain",
            "lean/lakefile.lean",
            "lean/lake-manifest.json",
            "lean/FepSketches/decision_risk.lean",
            "src/fep_formal/verification/_toolchain.py",
        ):
            self.assertIn(file, sources)

    def test_reject_inconsistent_pins(self):
        root = HERE.parents[2]
        tools = {"lake": "unexpected", "lean": "unexpected", "mathlib": "0" * 40}
        with self.assertRaisesRegex(ValueError, "Mathlib revision"):
            validate_tools(root, tools)
        manifest = json.loads((root / "lean/lake-manifest.json").read_text())
        tools["mathlib"] = next(
            p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"
        )
        with self.assertRaisesRegex(ValueError, "lean-toolchain"):
            validate_tools(root, tools)

    def test_reject_incompatible_cli_flags(self):
        for argv in (
            ["--json", "--all"],
            ["--list", "--receipt", "x"],
            ["--group", "unknown"],
        ):
            with (
                self.subTest(args=argv),
                redirect_stderr(io.StringIO()),
                self.assertRaises(SystemExit),
            ):
                arguments(argv)


if __name__ == "__main__":
    unittest.main()
