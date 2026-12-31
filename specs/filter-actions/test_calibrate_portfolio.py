"""Independent checks for the frozen paired-return study."""

import json
import math
import sys
import unittest
from contextlib import redirect_stderr, redirect_stdout
from datetime import date, timedelta
from decimal import Decimal, localcontext
from fractions import Fraction as F
from io import StringIO
from itertools import product
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))

import calibrate_portfolio as cp

HEADER = "date,asset_a,asset_b\n"
PANEL = (
    HEADER
    + """2024-01-02,1,8
2024-01-03,2,4
2024-01-04,2,6
2024-01-05,1,3
2024-01-08,2,6
2024-01-09,4,3
2024-01-10,2,6
2024-01-11,2,9
2024-01-12,4,9
"""
)


class PanelTests(unittest.TestCase):
    def test_exact_decimal_prices(self) -> None:
        n = "1.00000000000000000000000000001"
        text = (
            HEADER + f"2024-01-01,1.010,{n}\n2024-01-02,0.20,1\n2024-01-05,0.22,1.0\n"
        )
        prices = cp.read_prices(StringIO(text))
        self.assertEqual(prices[0].values, (F(101, 100), 1 + F(1, 10**29)))
        self.assertEqual(cp.examples(prices)[0].returns, (F(1, 10), F(0)))
        for bad in ("0", "-1", "0.00", "nan", "1/2", "1e2", "$2", "1_000", "", " 1"):
            with self.subTest(price=bad), self.assertRaises(ValueError):
                cp.read_prices(StringIO(HEADER + "2024-01-01,1," + bad))

    def test_chronology_and_shape(self) -> None:
        for bad in (
            "2024-01-01,2,2",
            "2024-01-02,2,2",
            "2024-02-30,2,2",
            "20240103,2,2",
            "2024-01-03,1",
            "2024-01-04,1,2,3",
            "\n",
        ):
            with self.subTest(row=bad), self.assertRaises(ValueError):
                cp.read_prices(StringIO(HEADER + "2024-01-02,1,1\n" + bad))
        with self.assertRaises(ValueError):
            cp.read_prices(StringIO("date,asset_b,asset_a\n"))

    def test_split_and_missing_training_group(self) -> None:
        rows = cp.read_prices(StringIO(PANEL))
        for n in (-1, 0, 1, 7, 8):
            with self.subTest(train=n), self.assertRaises(ValueError):
                cp.study(rows, n)
        for label in (False, True):
            same = [r for r in cp.examples(rows) if r.lag_up == label]
            with self.assertRaisesRegex(ValueError, "both"):
                cp.fit(same)
        single = cp.study(rows, 6)
        self.assertEqual(single.split["heldout"], 1)
        self.assertEqual(single.heldout["asset_b"].conditional.brier.uncertainty, 0)

    def test_calendar_and_flat_lag(self) -> None:
        rows = cp.read_prices(StringIO(PANEL))
        labels = [r.lag_up for r in cp.examples(rows)]
        self.assertEqual(labels, [True, False, False, True, True, False, False])
        result = cp.study(rows, 4)
        self.assertEqual(result.split["training_end"], date(2024, 1, 9))
        self.assertEqual(result.split["first_test_origin"], date(2024, 1, 9))
        self.assertEqual(result.split["first_test_target"], date(2024, 1, 10))
        self.assertEqual(result.split["heldout"], 3)

    def test_population_moments_and_total_covariance(self) -> None:
        model = cp.study(cp.read_prices(StringIO(PANEL)), 4).training
        self.assertEqual(model.lag_a_up.mean, (F(1, 2), 0))
        self.assertEqual(model.lag_a_flat_or_down.mean, (F(1, 4), F(1, 4)))
        self.assertEqual(model.unconditional.mean, (F(3, 8), F(1, 8)))
        self.assertEqual(model.lag_a_up.covariance[0], (F(1, 4), -F(1, 4)))
        self.assertEqual(model.lag_a_flat_or_down.covariance[1], (F(9, 16), F(9, 16)))
        self.assertEqual(model.within_covariance[0], (F(13, 32), F(5, 32)))
        self.assertEqual(model.between_covariance[0], (F(1, 64), -F(1, 64)))
        self.assertEqual(model.unconditional.covariance[1], (F(9, 64), F(27, 64)))

    def test_errors_and_tied_bins(self) -> None:
        held = cp.study(cp.read_prices(StringIO(PANEL)), 4).heldout
        a, b = held["asset_a"], held["asset_b"]
        self.assertEqual(a.conditional.return_sse, F(13, 8))
        self.assertEqual(a.unconditional.return_sse, F(83, 64))
        self.assertEqual(a.sse_saved, -F(21, 64))
        self.assertEqual(b.conditional.return_sse, F(9, 8))
        self.assertEqual(a.conditional.brier.bins, [cp.Bin(F(1, 2), 3, F(1, 3))])
        for asset in (a, b):
            self.assertEqual(asset.brier_saved, 0)
            self.assertEqual(asset.conditional.brier.mse, F(1, 4))
            self.assertEqual(asset.conditional.brier.uncertainty, F(2, 9))
            self.assertEqual(asset.conditional.brier.reliability, F(1, 36))
            self.assertEqual(asset.conditional.brier.resolution, 0)
            self.assertAlmostEqual(float(asset.conditional.log_loss_nats), math.log(2))

    def test_perturb_every_heldout_target(self) -> None:
        original = cp.read_prices(StringIO(cp.DEMO))
        fixed = cp.study(original, 6).training

        def forecasts(prices: list[cp.Price]) -> list[cp.Estimate]:
            fit = cp.study(prices, 6).training
            self.assertEqual(fit, fixed)
            return [fit.predict(r.lag_up) for r in cp.examples(prices)[6:]]

        previous = forecasts(original)
        for idx in range(8, len(original)):
            prices = original.copy()
            a, b = prices[idx].values
            prices[idx] = cp.Price(
                prices[idx].day,
                (2 * a if a <= prices[idx - 1].values[0] else a / 2, b * 3),
            )
            after = forecasts(prices)
            self.assertEqual(previous[: idx - 7], after[: idx - 7])
            if idx + 1 < len(original):
                self.assertNotEqual(previous[idx - 7], after[idx - 7])

    def test_exhaustive_directional_scores(self) -> None:
        # Build the price paths from binary moves, then score directly on those moves.
        checked = 0
        for moves in product((0, 1), repeat=8):
            if len(set(moves[:4])) == 1:
                continue
            day = date(2024, 1, 1)
            rows = [cp.Price(day, (F(1), F(1)))]
            for i, bit in enumerate(moves, 1):
                a, b = rows[-1].values
                rows.append(
                    cp.Price(day + timedelta(i), (a * (1 + bit), b * (2 - bit)))
                )
            result = cp.study(rows, 4).heldout["asset_a"].conditional
            mse = F(0)
            likelihood, smoothed = F(1), F(1)
            for i in range(4, 7):
                group = [moves[j + 1] for j in range(4) if moves[j] == moves[i]]
                target = moves[i + 1]
                mse += (F(sum(group), len(group)) - target) ** 2
                likelihood *= F(group.count(target), len(group))
                smoothed *= F(group.count(target) + 1, len(group) + 2)
            self.assertEqual(result.return_sse, mse)
            self.assertEqual(result.brier.mse, mse / 3)
            self.assertEqual(result.brier, result.returns)
            if not likelihood:
                self.assertEqual(result.log_loss_nats, "Infinity")
            else:
                self.assertAlmostEqual(
                    float(result.log_loss_nats), -math.log(likelihood) / 3
                )
            self.assertAlmostEqual(
                float(result.laplace_log_loss_nats), -math.log(smoothed) / 3
            )
            checked += 1
        self.assertEqual(checked, 224)

    def test_cli_schema_and_repeatability(self) -> None:
        def run() -> str:
            out = StringIO()
            with (
                patch.object(
                    sys, "argv", ["study", "--csv", "panel.csv", "--train", "4"]
                ),
                patch.object(Path, "open", return_value=StringIO(PANEL)),
                redirect_stdout(out),
            ):
                cp.main()
            return out.getvalue()

        original = run()
        with localcontext() as context:
            context.prec = 4
            self.assertEqual(original, run())
        parsed = json.loads(original)
        self.assertEqual(parsed["split"]["train"], 4)
        self.assertEqual(parsed["split"]["first_test_origin"], "2024-01-09")
        self.assertEqual(
            Decimal(parsed["heldout"]["asset_b"]["conditional"]["return_sse"]), F(9, 8)
        )
        with (
            patch.object(sys, "argv", ["study", "--csv", "panel.csv"]),
            redirect_stderr(StringIO()),
            self.assertRaises(SystemExit),
        ):
            cp.main()


if __name__ == "__main__":
    unittest.main()
