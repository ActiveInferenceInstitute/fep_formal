"""Exercise the numerical and theorem-audit failure paths with real inputs."""

import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path

import check
import compare
import peak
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

    def test_maximizer_signs(self):
        self.assertEqual(peak.log_bounds(Q(1)), (0, 0))
        for e in [Q(0), Q(1, 128), Q(1, 32), Q(5, 128), Q(1, 4), Q(1, 2)]:
            # At U=3, P=1/9. Compare the logarithm and integer-power routes.
            self.assertEqual(peak.sign(e), check.sign(e, Q(1, 9)))
            self.assertEqual(peak.sign(e), peak.sign(1 - e))
        with self.assertRaises(ValueError):
            peak.log_bounds(Q(0))
        with self.assertRaises(ValueError):
            peak.sign(Q(-1, 2))

    def test_peak_table(self):
        row = peak.calculate()
        self.assertEqual(row["endpoint_signs"], [1, -1, -1, 1])
        self.assertEqual(Q(row["width_of_each_bracket"]), Q(1, 2**73))
        self.assertEqual(
            row["normalized_maximum"]["rounded_midpoint"], "0.14982991426105936607"
        )
        self.assertEqual(
            row["flip_probabilities"][0]["rounded_midpoint"], "0.03265134851131209481"
        )

        first, second = (
            format(float(item["rounded_midpoint"]), ".8f")
            for item in row["flip_probabilities"]
        )
        page = check.PAGE.read_text(encoding="utf-8")
        self.assertIn(f"for (const e of [{first}, {second}])", page)
        self.assertIn("Math.sqrt(2 / 3) - 2 / 3", page)

    def test_coordinates(self):
        fair = compare.transform((Q(1), Q(1)), (Q(1), Q(1)))
        self.assertEqual(fair["floor"], (0, 0))
        self.assertEqual(fair["span"], (0, 0))
        self.assertEqual(fair["ratio"], (1, 1))
        cells = compare.transform((Q(2), Q(3)), (Q(4), Q(5)))
        self.assertEqual(cells["floor"], (Q(1, 12), Q(3, 10)))
        self.assertEqual(cells["span"], (1, 3))
        self.assertEqual(cells["ratio"], (Q(4, 3), Q(5, 2)))
        with self.assertRaisesRegex(ValueError, "ordered threshold"):
            compare.transform((Q(2), Q(4)), (Q(3), Q(5)))

    def test_coordinate_data_marker(self):
        marker = "const data = [];"
        self.assertEqual(compare.projection(marker, [[1]]), "const data = [[1]];")
        for invalid in ("", marker + "\n" + marker):
            with self.assertRaisesRegex(ValueError, "coordinate data"):
                compare.projection(invalid, [])

    def test_theorem_audit(self):
        names = verify.inventory()
        self.assertEqual(len(names), 67)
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
