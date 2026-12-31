"""Match the Lean sample, exact integer comparisons and independent Brier sums."""

import csv
import hashlib
import re
import sys
import unittest
from collections.abc import Sequence
from datetime import date
from fractions import Fraction
from itertools import pairwise
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import calibrate_portfolio as cp

CSV = HERE / "ecb-2024.csv"
PANEL = HERE / "examples" / "PortfolioPanel.lean"
SCALE = 100_000
TRAIN = 160
Row = tuple[int, int, int]
Event = tuple[bool, bool, bool]


def quotes() -> list[Row]:
    rows: list[Row] = []
    with CSV.open(encoding="ascii", newline="") as stream:
        reader = csv.reader(stream, strict=True)
        if next(reader) != ["date", "asset_a", "asset_b"]:
            raise ValueError("Unexpected quote columns")
        for day, usd, gbp in reader:
            stamp = date.fromisoformat(day)
            a, b = Fraction(usd) * SCALE, Fraction(gbp) * SCALE
            if a.denominator != 1 or b.denominator != 1 or min(a, b) <= 0:
                raise ValueError(f"Unrepresentable quote on {day}")
            rows.append((int(stamp.strftime("%Y%m%d")), a.numerator, b.numerator))
    return rows


def events(rows: Sequence[Row]) -> list[Event]:
    return [
        (a[1] < b[1], b[1] < c[1], b[2] < c[2])
        for a, b, c in zip(rows[:-2], rows[1:-1], rows[2:], strict=True)
    ]


def counts(rows: list[Event]) -> tuple[int, int, int]:
    return len(rows), sum(e[1] for e in rows), sum(e[2] for e in rows)


def brier(rows: list[Event], asset: int, grouped: bool) -> Fraction:
    """Direct per-observation loss using only the training sample to forecast."""
    train, held = rows[:TRAIN], rows[TRAIN:]
    total = Fraction(0)
    for row in held:
        subset = [e for e in train if not grouped or e[0] == row[0]]
        probability = Fraction(sum(e[asset] for e in subset), len(subset))
        total += (probability - row[asset]) ** 2
    return total / len(held)


class PortfolioPanelTests(unittest.TestCase):
    def test_ordered_integer_panel(self) -> None:
        self.assertEqual(
            hashlib.sha256(CSV.read_bytes()).hexdigest(),
            "ff07778f07ad40f2dc791a784786da05a639189cb72baa0e4072293d588a74b1",
        )
        source = PANEL.read_text(encoding="utf-8")
        body = source.split("def panel : List Quote := [", 1)[1].split("]", 1)[0]
        rows = quotes()
        self.assertEqual(len(rows), 256)
        self.assertTrue(all(a[0] < b[0] for a, b in pairwise(rows)))
        expected = ",".join(f"({d},{a},{b})" for d, a, b in rows)
        self.assertEqual(re.sub(r"\s+", "", body), expected)
        self.assertIn(f"def train := (targets panel).take {TRAIN}", source)
        self.assertIn(f"def test := (targets panel).drop {TRAIN}", source)

    def test_lag_groups_and_split(self) -> None:
        raw = quotes()
        observations = events(raw)
        self.assertEqual(raw[TRAIN + 1][0], 20240819)
        self.assertEqual(raw[TRAIN + 2][0], 20240820)
        with CSV.open(encoding="ascii", newline="") as stream:
            examples = cp.examples(cp.read_prices(stream))
        self.assertEqual(
            observations,
            [(e.lag_up, e.returns[0] > 0, e.returns[1] > 0) for e in examples],
        )
        self.assertEqual(examples[TRAIN - 1].end, examples[TRAIN].origin)
        self.assertEqual(examples[TRAIN].end, date(2024, 8, 20))
        source = PANEL.read_text(encoding="utf-8")
        for label, rows in (
            ("train", observations[:TRAIN]),
            ("test", observations[TRAIN:]),
        ):
            self.assertIn(f"counts {label} = {counts(rows)}", source)
            for group, lag in (("up", True), ("other", False)):
                result = counts([e for e in rows if e[0] == lag])
                self.assertIn(f"counts ({group} {label}) = {result}", source)

    def test_eight_lean_intervals(self) -> None:
        """Match every empirical real bound against exact fractional arithmetic."""
        source = (HERE / "integration" / "PortfolioReturns.lean").read_text(
            encoding="utf-8"
        )
        with CSV.open(encoding="ascii", newline="") as stream:
            result = cp.study(cp.read_prices(stream), TRAIN)
        for i, (token, label, name) in enumerate(
            (("true", "usd", "asset_a"), ("false", "gbp", "asset_b"))
        ):
            for kind, term, value in (
                ("pooled", f"pooled {token}", result.training.unconditional.mean[i]),
                ("up", f"conditional {token} true", result.training.lag_a_up.mean[i]),
                (
                    "other",
                    f"conditional {token} false",
                    result.training.lag_a_flat_or_down.mean[i],
                ),
                ("saved", f"saved {token}", result.heldout[name].sse_saved),
            ):
                with self.subTest(currency=label, quantity=kind):
                    low = value.numerator * 10**20 // value.denominator
                    self.assertLess(Fraction(low, 10**20), value)
                    self.assertLess(value, Fraction(low + 1, 10**20))
                    statement = source.split(f"theorem {label}_{kind} :", 1)[1].split(
                        ":= by", 1
                    )[0]
                    self.assertEqual(
                        " ".join(statement.split()),
                        f"{low} / 10^20 < {term} ∧ {term} < {low + 1} / 10^20",
                    )

    def test_exact_holdout(self) -> None:
        rows = events(quotes())
        source = PANEL.read_text(encoding="utf-8")
        with CSV.open(encoding="ascii", newline="") as stream:
            result = cp.study(cp.read_prices(stream), TRAIN)
        self.assertEqual(result.split["heldout"], 94)
        for index, name, selector, title in (
            (1, "asset_a", "true", "usd"),
            (2, "asset_b", "false", "gbp"),
        ):
            with self.subTest(currency=title):
                conditional = brier(rows, index, True)
                pooled = brier(rows, index, False)
                saved = pooled - conditional
                actual = result.heldout[name]
                self.assertEqual(actual.conditional.brier.mse, conditional)
                self.assertEqual(actual.unconditional.brier.mse, pooled)
                self.assertEqual(actual.brier_saved, saved)
                self.assertEqual(saved > 0, title == "gbp")
                self.assertNotEqual(saved, 0)
                for grouped, value in (("true", conditional), ("false", pooled)):
                    self.assertIn(
                        f"held {selector} {grouped} = {value.numerator} / {value.denominator}",
                        source,
                    )
                self.assertIn(
                    f"theorem {title}_saved : saved {selector} = {saved.numerator} / {saved.denominator}",
                    source,
                )


if __name__ == "__main__":
    unittest.main()
