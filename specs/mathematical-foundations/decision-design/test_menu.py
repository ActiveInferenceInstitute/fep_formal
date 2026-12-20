"""Exact fixture, grid and rejected-certificate tests."""

import unittest
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from menu import load, solve, unique_fields
from verify import verify

HERE = Path(__file__).resolve().parent


def fixture(name):
    return load(HERE / "examples" / f"{name}.json")


class MenuTests(unittest.TestCase):
    def test_fixtures(self):
        for name, viable, size, margin in [
            ("line", 4, 4, "1/11"),
            ("near-line", 7, 3, "1/2999999999995"),
            ("square", 6, 2, "1/6"),
            ("center", 8, 3, "1/11"),
            ("pentagon", 10, 3, "5/27"),
            ("octagon", 28, 4, "3/34"),
            ("simplex", 15, 3, "1"),
            ("duplicates", 2, 2, "1/5"),
        ]:
            with self.subTest(name=name):
                problem = fixture(name)
                cert = solve(problem)
                self.assertEqual(verify(problem, cert), viable)
                self.assertEqual((len(cert["menu"]), cert["margin"]), (size, margin))

    def test_near_line_tradeoff(self):
        problem = fixture("near-line")
        cert = load(HERE / "near-line-certificate.json")
        verify(problem, cert)
        self.assertEqual(solve(problem), cert)
        ordered = ["+" * i + "-" * (5 - i) for i in range(1, 5)]
        self.assertEqual(len(set(zip(*ordered, strict=True))), 5)
        worst = min(Q(cert["cuts"][s]["margin"]) for s in ordered)
        self.assertGreater(worst, Q(1, 11))

    def test_triangle_grid(self):
        grid = [
            [str(Q(x, 2)), str(Q(y, 2)), str(Q(2 - x - y, 2))]
            for x in range(3)
            for y in range(3 - x)
        ]
        seen = Counter()
        for n in range(1, 7):
            for rows in combinations(grid, n):
                problem = {"posteriors": list(rows)}
                cert = solve(problem)
                verify(problem, cert)
                seen[n, len(cert["menu"])] += 1
        self.assertEqual(
            seen, {(1, 0): 6, (2, 1): 15, (3, 2): 20, (4, 2): 15, (5, 3): 6, (6, 3): 1}
        )

    def test_bit_grid(self):
        grid = [[str(Q(x, 4)), str(1 - Q(x, 4))] for x in range(5)]
        for n in range(1, 6):
            for rows in combinations(grid, n):
                problem = {"posteriors": list(rows)}
                cert = solve(problem)
                self.assertEqual(verify(problem, cert), n - 1)
                self.assertEqual(len(cert["menu"]), n - 1)

    def test_tie_and_zero_dual(self):
        problem = fixture("square")
        cert = solve(problem)
        # Opposite corners have identical midpoints, ruling out this partition.
        cert["cuts"]["+-+-"]["dual"] = ["1/4"] * 4
        verify(problem, cert)
        tied = deepcopy(cert)
        tied["cuts"]["++--"]["difference"] = ["0"] * 3
        with self.assertRaisesRegex(ValueError, "bad primal"):
            verify(problem, tied)
        bad = deepcopy(cert)
        bad["cuts"]["+-+-"]["dual"] = [1, 0, 0, 0]
        with self.assertRaisesRegex(ValueError, "bad dual"):
            verify(problem, bad)
        del cert["cuts"]["+-+-"]
        with self.assertRaisesRegex(ValueError, "incomplete"):
            verify(problem, cert)

    def test_nonoptimal_certificates(self):
        problem = fixture("center")
        cert = solve(problem)
        cert["menu"] = ["+-+++", "+--+-", "++--+"]
        cert["margin"] = "1/13"
        with self.assertRaisesRegex(ValueError, "better margin"):
            verify(problem, cert)
        problem = fixture("square")
        cert = solve(problem)
        cert["menu"].append("+---")
        cert["margin"] = str(min(Q(cert["cuts"][s]["margin"]) for s in cert["menu"]))
        with self.assertRaisesRegex(ValueError, "smaller"):
            verify(problem, cert)
        cert["menu"] = ["+---"]
        with self.assertRaisesRegex(ValueError, "unseparated"):
            verify(problem, cert)

    def test_singleton(self):
        p = {"posteriors": [[1, 0], [1, 0], [0, 1]], "masses": ["1/3", "2/3", 0]}
        cert = solve(p)
        self.assertEqual(verify(p, cert), 0)
        self.assertEqual(cert["menu"], [])
        self.assertIsNone(cert["margin"])

    def test_invalid_input(self):
        for rows in [
            [],
            [[]],
            [[0.5, 0.5]],
            [[True]],
            [[-1, 2]],
            [[1, 1]],
            [[1, 0], [1]],
        ]:
            with self.assertRaises(ValueError):
                solve({"posteriors": rows})
        with self.assertRaises(ValueError):
            solve({"posteriors": [[1]], "masses": [0]})
        with self.assertRaises(ValueError):
            unique_fields([("cuts", {}), ("cuts", {})])


if __name__ == "__main__":
    unittest.main()
