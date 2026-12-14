"""Negative controls for parsing the optional independent proof transcript."""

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
        sample = "\n".join(
            f"[Notice] {name}\n : {prefix} free_radius e = fixed_radius e\n------"
            for name, prefix in zip(
                replay.RESULTS,
                ("forall e : R, domain e ->",) * 2 + ("exists t : R,",),
                strict=True,
            )
        )
        self.assertEqual(set(replay.signatures(sample)), set(replay.RESULTS))
        for changed in (
            sample.replace("exists t", "supported x y -> exists t"),
            sample.replace("fixed_radius", "y"),
            sample.replace("fair_order", "missing"),
        ):
            with self.assertRaises(ValueError):
                replay.signatures(changed)


if __name__ == "__main__":
    unittest.main()
