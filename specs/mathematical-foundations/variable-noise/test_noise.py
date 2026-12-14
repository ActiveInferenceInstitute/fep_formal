"""Exercise the numerical and theorem-audit failure paths with real inputs."""

import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path

import check
import verify


class ThresholdTests(unittest.TestCase):
    def test_domains(self):
        for e, p in [(Q(-1), Q(1)), (Q(2), Q(1)), (Q(1), Q(0))]:
            with self.assertRaises(ValueError):
                check.sign(e, p)
        for width, family in [(Q(0), "free"), (Q(2), "unknown")]:
            with self.assertRaises(ValueError):
                check.least(width, family)

    def test_boundary_cases(self):
        for m in check.MARGINS:
            self.assertEqual(check.bracket(Q(1, 2), m), (1, 1))
            self.assertEqual(check.bracket(Q(0), m), check.bracket(Q(1), m))
            self.assertEqual(check.least(Q(3), m), check.vertex_product(Q(3), m))
        self.assertEqual(
            [check.sign(Q(1, 4), check.least(Q(19, 10), m)) for m in check.MARGINS],
            [-1, 1],
        )

    def test_stale_outputs(self):
        data, bands = check.calculate()
        with tempfile.TemporaryDirectory() as directory:
            table = Path(directory) / "table.csv"
            page = Path(directory) / "page.html"
            marker = "const grid = [];"
            page.write_text(marker)
            check.check_outputs(data, bands, True, table, page)
            table.write_bytes(data[:-1])
            with self.assertRaisesRegex(ValueError, "thresholds.csv"):
                check.check_outputs(data, bands, False, table, page)
            table.write_bytes(data)
            for invalid in [marker, "", marker + "\n" + marker]:
                page.write_text(invalid)
                with self.assertRaises(ValueError):
                    check.check_outputs(data, bands, False, table, page)

    def test_theorem_audit(self):
        names = verify.inventory()
        self.assertEqual(len(names), 36)
        lines = [f"'{name}' depends on axioms: [propext]" for name in sorted(names)]
        verify.validate(names, "\n".join(lines))
        for invalid in [
            lines[:-1],
            lines + lines[:1],
            [lines[0].replace("propext", "sorryAx"), *lines[1:]],
        ]:
            with self.assertRaises(ValueError):
                verify.validate(names, "\n".join(invalid))


if __name__ == "__main__":
    unittest.main()
