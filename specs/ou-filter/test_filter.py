"""Replay the real record and test one fault at a time using the standard library."""

import hashlib
import json
import math
import runpy
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECK = runpy.run_path(str(HERE / "verify.py"))


class TestFilter(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((HERE / "results.json").read_bytes())

    def test_replay(self):
        report = CHECK["verify"](self.data)
        certificate = report["variance_certificate"]
        self.assertEqual(certificate["initial_checks"], 4)
        self.assertEqual(certificate["transition_checks"], 20)
        self.assertEqual(report["maximum_post_initial_excess"]["case"], "concentrated")
        self.assertEqual(report["maximum_post_initial_excess"]["zero_based_index"], 2)
        self.assertGreater(report["minimum_post_initial_excess"]["nats"], 0)
        metadata = json.loads((HERE / "environment.json").read_bytes())
        self.assertEqual(
            metadata["script_sha256"],
            hashlib.sha256((HERE / "measure.py").read_bytes()).hexdigest(),
        )
        self.assertEqual(
            metadata["runner_sha256"], self.data["summary"]["runner_sha256"]
        )

    def test_one_ulp_is_larger_than_local_budget(self):
        row = self.data["results"][0]
        self.assertEqual(row["variance"], 0.5)
        row["variance"] = math.nextafter(0.5, math.inf)
        with self.assertRaisesRegex(ValueError, "Excess variance residual"):
            CHECK["verify"](self.data)

    def test_reject_changed_input_design(self):
        self.data["summary"]["cases"]["impulse"][2][0] = "0"
        with self.assertRaisesRegex(ValueError, "input design"):
            CHECK["verify"](self.data)

    def test_reject_reused_prefix(self):
        self.data["results"][1]["index"] = 0
        with self.assertRaisesRegex(ValueError, "indices"):
            CHECK["verify"](self.data)

    def test_reject_forged_reference(self):
        self.data["results"][2]["target_mean"] = "1.1"
        with self.assertRaisesRegex(ValueError, "joint_mean"):
            CHECK["verify"](self.data)

    def test_control_uses_dynamic_scoring_prior(self):
        self.data["results"][2]["no_prediction_excess_nats"] = 0
        with self.assertRaisesRegex(ValueError, "excess_nats"):
            CHECK["verify"](self.data)

    def test_reject_ambiguous_record(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            json.loads(
                '{"variance": 1, "variance": 0.5}',
                object_pairs_hook=CHECK["unique_keys"],
            )


if __name__ == "__main__":
    unittest.main()
