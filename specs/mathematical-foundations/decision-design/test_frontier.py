"""Independent exact checks for every budget, including singular geometries."""

import json
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
_solver = run_path(str(HERE / "frontier.py"))
_check = run_path(str(HERE / "verify_frontier.py"))
_legacy = run_path(str(HERE / "menu.py"))
verify = _check["verify_frontier"]
design = _solver["design"]
load = _solver["load"]


def fixture(name):
    return load(HERE / "examples" / f"{name}.json")


def exhaustive(record):
    """Third route: enumerate subsets and check injectivity of the codes."""
    values = {s: Q(c["margin"]) for s, c in record["cuts"].items() if "difference" in c}
    n = len(record["points"])
    best = None
    yield best
    for k in range(1, n):
        for words in combinations(values, k):
            if len(set(zip(*words, strict=True))) == n:
                margin = min(values[s] for s in words)
                if best is None or margin > best:
                    best = margin
        yield best


def rows12(rows):
    return {"posteriors": [[str(Q(x, 12)) for x in row] for row in rows]}


def perturbed(t):
    p = fixture("line")
    p["posteriors"][1][1:] = [str(Q(1, 4) + t), str(Q(5, 8) - t)]
    return p


class Frontiers(unittest.TestCase):
    def certified(self, problem):
        f = design(problem)
        record = json.loads(json.dumps(f.record()))
        self.assertEqual(
            verify(problem, record), sum(c.margin > 0 for c in f.cuts.values())
        )
        for k, entry in enumerate(f.entries):
            self.assertEqual(entry.budget, k)
            if entry.menu:
                for word in entry.menu:
                    # Evaluate the actual action costs rather than just sign words.
                    table = f.cuts[word].losses()
                    self.assertTrue(all(0 <= v <= 1 for row in table for v in row))
                    for row, char in zip(f.problem.rows, word, strict=True):
                        diff = sum(
                            q * (a1 - a0)
                            for q, (a0, a1) in zip(row, table, strict=True)
                        )
                        self.assertGreaterEqual(
                            diff if char == "+" else -diff, entry.margin
                        )
        return f

    def test_compatibility(self):
        for path in sorted((HERE / "examples").glob("*.json")):
            with self.subTest(path=path.name):
                p = load(path)
                f = self.certified(p)
                record = f.record()
                legacy = _legacy["solve"](p)
                self.assertEqual(record["points"], legacy["points"])
                self.assertEqual(record["cuts"], legacy["cuts"])
                self.assertEqual(f.minimum.record()["menu"], legacy["menu"])
                self.assertEqual(f.minimum.record()["margin"], legacy["margin"])
                if path.stem == "near-line":
                    self.assertEqual(legacy, load(HERE / "near-line-certificate.json"))

    def test_every_budget_of_three_lean_examples(self):
        for name, first, last, pair, gaps in [
            ("square", 2, 2, (1, 3), [None, None, Q(1, 6), Q(1, 6)]),
            ("line", 4, 4, (0, 1), [None, None, None, None, Q(1, 11)]),
            (
                "near-line",
                3,
                4,
                (0, 1),
                [None, None, None, Q(1, 2999999999995), Q(41666666667, 458333333333)],
            ),
        ]:
            f = self.certified(fixture(name))
            self.assertEqual([x.margin for x in f.entries], gaps)
            self.assertEqual(
                (f.minimum.budget, f.ceiling.budget, f.limiting_pair),
                (first, last, pair),
            )
            self.assertEqual(f.select(10**9).menu, f.ceiling.menu)
            self.assertEqual(list(exhaustive(f.record())), gaps)

    def test_degenerate_occupancy(self):
        f = self.certified(fixture("duplicates"))
        self.assertEqual(f.problem.report_to_row, (0, 1, 1, 2, None))
        p = {
            "posteriors": [[1, 0], [0, 1], [1, 0], [1, 0]],
            "masses": [0, 0, "1/4", "3/4"],
        }
        single = self.certified(p)
        self.assertEqual(single.problem.report_to_row, (None, None, 0, 0))
        self.assertEqual(single.minimum.menu, ())
        self.assertEqual(single.ceiling.budget, 0)
        self.assertIsNone(single.select(2).margin)
        self.assertIsNone(single.limiting_pair)
        self.assertEqual(single.robust_to(1), single.minimum)
        one = self.certified({"posteriors": [[1]]})
        self.assertEqual(one.record()["cuts"], {})

    def test_plateau_before_improvement(self):
        p = rows12(
            [
                (1, 2, 9),
                (2, 3, 7),
                (3, 3, 6),
                (4, 2, 6),
                (5, 2, 5),
                (6, 2, 4),
                (7, 3, 2),
            ]
        )
        f = self.certified(p)
        expected = [None] * 4 + [Q(1, 19), Q(1, 19), Q(1, 13)]
        self.assertEqual([e.margin for e in f.entries], expected)
        self.assertEqual(f.entries[4].menu, f.entries[5].menu)
        self.assertEqual(list(exhaustive(f.record())), expected)

    def test_two_strict_improvements_and_permutations(self):
        p = rows12([(8, 3, 1), (8, 1, 3), (2, 7, 3), (6, 3, 3), (4, 4, 4), (4, 2, 6)])
        expected = [None] * 3 + [Q(2, 23), Q(1, 11), Q(1, 10)]
        f = self.certified(p)
        self.assertEqual([e.margin for e in f.entries], expected)
        self.assertEqual(list(exhaustive(f.record())), expected)
        # Reverse observations and states, then append an unused state.
        p["posteriors"] = [row[::-1] + [0] for row in p["posteriors"][::-1]]
        g = self.certified(p)
        self.assertEqual([e.margin for e in g.entries], expected)

    def test_all_triangle_subsets(self):
        grid = [
            (x, y, 12 - x - y) for x in range(0, 13, 6) for y in range(0, 13 - x, 6)
        ]
        for k in range(1, 7):
            for rows in combinations(grid, k):
                f = self.certified(rows12(rows))
                self.assertEqual(
                    [e.margin for e in f.entries], list(exhaustive(f.record()))
                )

    def test_binary_chain_closed_formula(self):
        # A single affine test crosses at most one gap. For consecutive p,q
        # the balanced slope saturates the further endpoint of the unit box.
        grid = [Q(0), Q(1, 10**60), Q(1, 10), Q(1, 2), Q(8, 9), Q(1)]
        for k in range(2, 7):
            for xs in combinations(grid, k):
                f = self.certified({"posteriors": [[str(1 - x), str(x)] for x in xs]})
                expected = min((q - p) / max(p + q, 2 - p - q) for p, q in pairwise(xs))
                self.assertEqual(f.minimum.budget, k - 1)
                self.assertEqual(f.minimum.margin, expected)

    def test_perturbation_path(self):
        # Includes both sides of the irrational switch and a displacement
        # below the positive range of binary64.
        old = self.certified(fixture("line"))
        for t in [Q(1, 10**n) for n in (400, 12, 3, 2)] + [
            Q(1, n) for n in range(24, 90)
        ]:
            f = self.certified(perturbed(t))
            b = t / (3 - 5 * t)
            left = (Q(1, 8) + t) / (Q(11, 8) - t)
            right = (Q(1, 8) - t) / (Q(9, 8) - t)
            self.assertEqual((f.minimum.budget, f.minimum.margin), (3, b))
            self.assertEqual(f.ceiling.margin, min(left, right))
            self.assertEqual(
                max(c.margin for s, c in f.cuts.items() if s[0] != s[2]),
                max(left, right),
            )
            self.assertEqual(f.limiting_pair, (0, 1) if left < right else (1, 2))
            self.assertEqual(f.cuts["+-++-"].margin, t / (Q(9, 2) - 7 * t))
            for new, original in zip(f.entries, old.entries, strict=True):
                self.assertLessEqual(
                    abs((new.margin or 0) - (original.margin or 0)), 2 * t
                )

    def test_strict_radius_and_immutability(self):
        f = design(fixture("near-line"))
        self.assertEqual(f.robust_to(0), f.minimum)
        self.assertEqual(f.robust_to(f.minimum.margin), f.ceiling)
        self.assertIsNone(f.robust_to(f.ceiling.margin))
        self.assertIsNone(f.robust_to("1"))
        original = f.record()
        mutated = f.record()
        mutated["cuts"].clear()
        mutated["frontier"][-1]["menu"].clear()
        self.assertEqual(f.record(), original)
        self.assertEqual(design(f.problem).record(), original)
        for k in [False, "1", 1.0, -1]:
            with self.assertRaises(ValueError):
                f.select(k)
        for bad in [True, 0.1, "-1/7", "1/0"]:
            with self.assertRaises(ValueError):
                f.robust_to(bad)
        with self.assertRaises(ValueError):
            f.cuts["+++-+"].losses()


class Corruption(unittest.TestCase):
    def test_schema_and_bounds(self):
        p = fixture("near-line")
        cert = design(p).record()
        verify(p, cert)

        def reject(why, edit):
            copy = deepcopy(cert)
            edit(copy)
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, why):
                verify(p, copy)

        reject("fields", lambda c: c.update(extra={}))
        reject("schema", lambda c: c.update(schema="unknown/v2"))
        reject("posterior list", lambda c: c["points"].reverse())
        reject("minimum", lambda c: c.update(minimum=3.0))
        reject("missing", lambda c: c["frontier"].pop())
        reject("budget order", lambda c: c["frontier"][0].update(budget=False))
        reject("impossible", lambda c: c["frontier"][0].update(margin="0"))
        reject("feasible", lambda c: c["frontier"][3].update(menu=None, margin=None))
        reject(
            "invalid menu", lambda c: c["frontier"][1].update(menu=["++++-", "++---"])
        )
        reject("invalid menu", lambda c: c["frontier"][3].update(menu=["++++-"] * 3))
        reject("unseparated", lambda c: c["frontier"][3]["menu"].pop())
        reject(
            "incorrect menu margin", lambda c: c["frontier"][4].update(margin="1/11")
        )
        reject(
            "noncanonical", lambda c: c["frontier"][3].update(margin="2/5999999999990")
        )
        reject(
            "better margin",
            lambda c: c["frontier"][4].update(
                menu=c["frontier"][3]["menu"], margin=c["frontier"][3]["margin"]
            ),
        )
        reject("limiting pair", lambda c: c["ceiling"].update(pair=[False, True]))
        reject("limiting pair", lambda c: c["ceiling"].update(pair=[3, 4]))
        reject("saturation", lambda c: c["ceiling"].update(budget=3))
        reject("unrestricted", lambda c: c["ceiling"].update(margin=None))
        reject("incomplete", lambda c: c["cuts"].pop("+++-+"))
        reject("primal", lambda c: c["cuts"]["++++-"].update(difference=["0"] * 3))
        reject("unit box", lambda c: c["cuts"]["++++-"].update(difference=["2"] * 3))
        reject("dual weights", lambda c: c["cuts"]["++++-"].update(dual=["0"] * 5))
        reject(
            "dual bound", lambda c: c["cuts"]["++++-"].update(dual=["1"] + ["0"] * 4)
        )
        reject("noncanonical", lambda c: c["cuts"]["++++-"].update(margin="2/16"))
        reject("zero denominator", lambda c: c["cuts"]["++++-"].update(margin="1/0"))
        reject("quoted exact", lambda c: c["cuts"]["+++-+"].update(margin=0))
        reject(
            "invalid zero", lambda c: c["cuts"]["+++-+"].update(difference=["0"] * 3)
        )

    def test_empty_and_redundant(self):
        p = {"posteriors": [[1]]}
        for key, value in [("menu", None), ("margin", "0")]:
            cert = design(p).record()
            cert["frontier"][0][key] = value
            with self.assertRaisesRegex(ValueError, "singleton"):
                verify(p, cert)
        p = fixture("simplex")
        cert = design(p).record()
        menu = cert["frontier"][-1]["menu"]
        menu.append(next(s for s in cert["cuts"] if s not in menu))
        with self.assertRaisesRegex(ValueError, "redundant"):
            verify(p, cert)

    def test_invalid_model_construction(self):
        model = _solver["Problem"]
        row = (Q(1), Q(0))
        for rows, mapping in [
            ((), ()),
            ((row, row), (0, 1)),
            ((row,), (False,)),
            ((row,), (None,)),
            (((Q(2), Q(-1)),), (0,)),
            (((1.0, 0.0),), (0,)),
        ]:
            with self.assertRaises(ValueError):
                model(rows, mapping)

    def test_invalid_inputs(self):
        for rows in (
            [],
            [[]],
            [[0, 1], [1]],
            [[True]],
            [[1.0]],
            [["1/0"]],
            [["NaN"]],
            [[-1, 2]],
            [[0]],
        ):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                design({"posteriors": rows})
        for masses in (None, [], [0, 0], [True, 0], ["1/0", 0], [1]):
            with self.subTest(masses=masses), self.assertRaises(ValueError):
                design({"posteriors": [[1], [1]], "masses": masses})
        with self.assertRaises(ValueError):
            design({"posteriors": [[1], [0]], "masses": [1, 0]})
        with self.assertRaises(ValueError):
            design({"posteriors": [[1]], "mass": [0]})


if __name__ == "__main__":
    unittest.main()
