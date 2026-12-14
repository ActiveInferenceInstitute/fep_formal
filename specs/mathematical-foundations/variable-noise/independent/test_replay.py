"""Negative controls for parsing the optional independent proof transcript."""

import json
import unittest

import replay


class ReplayTests(unittest.TestCase):
    def test_declared_axioms(self):
        sample = "[Notice] Axioms:\n Classical_Prop.classic : forall P : Prop, P \\/ ~P\n------"
        self.assertEqual(
            replay.dependencies(sample, ["t"]), {"t": ["Classical_Prop.classic"]}
        )
        for changed in (
            sample + "\n[Error] stopped",
            sample.replace("Classical_Prop.classic", "missing_root"),
            sample + "\n" + sample,
            "",
        ):
            with self.assertRaises(ValueError):
                replay.dependencies(changed, ["t"])

    def test_reject_conditional_or_missing_results(self):
        expected = json.loads((replay.HERE / "statements.json").read_text())
        sample = "\n".join(
            f"[Notice] {name}\n : {statement}\n------"
            for name, statement in expected.items()
        )
        self.assertEqual(set(replay.signatures(sample)), set(replay.RESULTS))
        for changed in (
            sample.replace("exists t", "supported x y -> exists t"),
            sample.replace("fixed_radius", "y"),
            sample.replace("fair_order", "missing"),
            sample.replace("cutoff m e <= r", "cutoff m e < r"),
            sample.replace("cutoff m e < r", "cutoff m e <= r"),
            sample.replace("reversal false", "reversal true"),
            sample.replace("floor_product m r <= z", "floor_product m r < z"),
            sample.replace("z <= 1", "z < 1"),
            sample.replace("/ 4 <= g", "/ 4 < g"),
            sample.replace("g <= signal e", "g < signal e"),
            sample + "\n" + sample,
        ):
            with self.assertRaises(ValueError):
                replay.signatures(changed)


if __name__ == "__main__":
    unittest.main()
