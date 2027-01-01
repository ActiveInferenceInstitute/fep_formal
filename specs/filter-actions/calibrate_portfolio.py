"""Frozen conditional forecasts for a chronological pair of price series.

Run without arguments for synthetic data, or pass --csv PATH --train N.
In order of observation, r[t] = prices[t] / prices[t-1] - 1, componentwise.
The first N examples use the sign of r[t,A] to predict r[t+1], t = 1..N.
The next origin is N+1. Only the lag label changes during evaluation.
A gap in dates is one observed interval. No interpolation or annualization.

This evaluates observed returns and up events. It estimates neither hidden
states nor causal responses to an intervention. No trading rule is fitted.
"""

import argparse
import csv
import json
import re
from collections import defaultdict
from collections.abc import Iterable, Sequence
from dataclasses import asdict, dataclass
from datetime import date
from decimal import Context, Decimal, localcontext
from fractions import Fraction as F
from io import StringIO
from pathlib import Path
from typing import NamedTuple

Vec = tuple[F, F]
Matrix = tuple[Vec, Vec]
DEMO = """date,asset_a,asset_b
2024-01-02,100,80
2024-01-03,102,79
2024-01-04,102,81
2024-01-05,103,83
2024-01-08,101,82
2024-01-09,100,82
2024-01-10,101,81
2024-01-11,103,83
2024-01-12,102,84
2024-01-15,101,83
2024-01-16,102,82
2024-01-17,104,84
"""


class Price(NamedTuple):
    day: date
    values: Vec


class Example(NamedTuple):
    origin: date
    end: date
    lag_up: bool
    returns: Vec


def parse_price(value: str) -> F:
    if not re.fullmatch(r"[0-9]+(?:[.][0-9]+)?", value) or (price := F(value)) <= 0:
        raise ValueError("expected a positive decimal price")
    return price


def read_prices(lines: Iterable[str]) -> list[Price]:
    reader = csv.reader(lines, strict=True)
    if next(reader, None) != ["date", "asset_a", "asset_b"]:
        raise ValueError("expected header date,asset_a,asset_b")
    rows: list[Price] = []
    for fields in reader:
        try:
            stamp, a, b = fields
            day = date.fromisoformat(stamp)
            if stamp != day.isoformat():
                raise ValueError("expected YYYY-MM-DD")
            if rows and day <= rows[-1].day:
                raise ValueError("dates must be strictly increasing")
            rows.append(Price(day, (parse_price(a), parse_price(b))))
        except ValueError as exc:
            raise ValueError(f"CSV line {reader.line_num}: {exc}") from exc
    return rows


def examples(prices: Sequence[Price]) -> list[Example]:
    data = []
    for i in range(1, len(prices) - 1):
        prev, origin, end = prices[i - 1], prices[i], prices[i + 1]
        lag_up = origin.values[0] > prev.values[0]
        ra, rb = (p / q - 1 for p, q in zip(end.values, origin.values, strict=True))
        data.append(Example(origin.day, end.day, lag_up, (ra, rb)))
    return data


@dataclass(frozen=True)
class Estimate:
    n: int
    mean: Vec
    covariance: Matrix
    up_probability: Vec

    def laplace(self, asset: int) -> F:
        """A separate Bernoulli forecast with one added up and one added non-up."""
        return (self.n * self.up_probability[asset] + 1) / (self.n + 2)


def average(values: Sequence[F]) -> F:
    return sum(values, F(0)) / len(values)


def estimate(rows: Sequence[Example]) -> Estimate:
    if not rows:
        raise ValueError("training requires both up and flat/down lags of asset A")
    a, b = ([row.returns[i] for row in rows] for i in (0, 1))
    ma, mb = average(a), average(b)
    aa = average([x * x for x in a]) - ma * ma
    ab = average([x * y for x, y in zip(a, b, strict=True)]) - ma * mb
    bb = average([y * y for y in b]) - mb * mb
    n = len(rows)
    up = (F(sum(x > 0 for x in a), n), F(sum(y > 0 for y in b), n))
    return Estimate(n, (ma, mb), ((aa, ab), (ab, bb)), up)


@dataclass(frozen=True)
class Training:
    unconditional: Estimate
    lag_a_up: Estimate
    lag_a_flat_or_down: Estimate
    within_covariance: Matrix
    between_covariance: Matrix

    def predict(self, lag_up: bool) -> Estimate:
        return self.lag_a_up if lag_up else self.lag_a_flat_or_down


def fit(rows: Sequence[Example]) -> Training:
    """Estimate the empirical law and verify total covariance entry by entry."""
    full = estimate(rows)
    up, other = (
        estimate([r for r in rows if r.lag_up == label]) for label in (True, False)
    )
    p = F(up.n, full.n)
    q = 1 - p

    def within(i: int, j: int) -> F:
        return p * up.covariance[i][j] + q * other.covariance[i][j]

    def between(i: int, j: int) -> F:
        return p * q * (up.mean[i] - other.mean[i]) * (up.mean[j] - other.mean[j])

    for i in (0, 1):
        if p * up.mean[i] + q * other.mean[i] != full.mean[i]:
            raise ArithmeticError("total expectation")
        for j in (0, 1):
            if within(i, j) + between(i, j) != full.covariance[i][j]:
                raise ArithmeticError("total covariance")
    return Training(
        full,
        up,
        other,
        ((within(0, 0), within(0, 1)), (within(1, 0), within(1, 1))),
        ((between(0, 0), between(0, 1)), (between(1, 0), between(1, 1))),
    )


@dataclass(frozen=True)
class Bin:
    forecast: F
    n: int
    observed_mean: F


@dataclass(frozen=True)
class Decomposition:
    mse: F
    uncertainty: F
    resolution: F
    reliability: F
    bins: list[Bin]


def decompose(pairs: Sequence[tuple[F, F]]) -> Decomposition:
    """Group by exact forecast value. For binary observations MSE is the Brier score."""
    groups: dict[F, list[F]] = defaultdict(list)
    for forecast, actual in pairs:
        groups[forecast].append(actual)
    bins = [Bin(k, len(v), average(v)) for k, v in sorted(groups.items())]
    n = len(pairs)
    center = average([y for _, y in pairs])
    uncertainty = average([y * y for _, y in pairs]) - center**2
    resolution = sum((b.n * (b.observed_mean - center) ** 2 for b in bins), F(0)) / n
    reliability = (
        sum((b.n * (b.forecast - b.observed_mean) ** 2 for b in bins), F(0)) / n
    )
    mse = average([(forecast - y) ** 2 for forecast, y in pairs])
    if mse != uncertainty - resolution + reliability:
        raise ArithmeticError("empirical calibration identity")
    return Decomposition(mse, uncertainty, resolution, reliability, bins)


def decimal(x: F) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def log_loss(pairs: Sequence[tuple[F, F]]) -> str:
    """Mean negative log probability, with no implicit clipping of zero mass."""
    counts: dict[F, int] = defaultdict(int)
    for p, y in pairs:
        counts[p if y else 1 - p] += 1
    if F(0) in counts:
        return "Infinity"
    with localcontext(Context(prec=36)):
        total = sum((-n * decimal(p).ln() for p, n in counts.items()), Decimal(0))
        return format(total / len(pairs), ".18g")


@dataclass(frozen=True)
class Scores:
    return_sse: F
    returns: Decomposition
    brier: Decomposition
    log_loss_nats: str
    laplace_log_loss_nats: str


def score(rows: Sequence[Example], forecasts: Sequence[Estimate], asset: int) -> Scores:
    values, events, smoothed = [], [], []
    for obs, pred in zip(rows, forecasts, strict=True):
        y = obs.returns[asset]
        up = F(int(y > 0))
        values.append((pred.mean[asset], y))
        events.append((pred.up_probability[asset], up))
        smoothed.append((pred.laplace(asset), up))
    returns = decompose(values)
    return Scores(
        returns.mse * len(rows),
        returns,
        decompose(events),
        log_loss(events),
        log_loss(smoothed),
    )


@dataclass(frozen=True)
class Comparison:
    conditional: Scores
    unconditional: Scores
    sse_saved: F
    brier_saved: F


def compare(rows: Sequence[Example], model: Training, asset: int) -> Comparison:
    conditional = score(rows, [model.predict(r.lag_up) for r in rows], asset)
    baseline = score(rows, [model.unconditional] * len(rows), asset)
    return Comparison(
        conditional,
        baseline,
        baseline.return_sse - conditional.return_sse,
        baseline.brier.mse - conditional.brier.mse,
    )


@dataclass(frozen=True)
class Study:
    split: dict[str, int | date]
    training: Training
    heldout: dict[str, Comparison]


def study(prices: Sequence[Price], train: int) -> Study:
    rows = examples(prices)
    if not 0 < train < len(rows):
        raise ValueError("require 0 < train < price row count minus two")
    model = fit(rows[:train])
    test = rows[train:]
    split: dict[str, int | date] = {
        "price_rows": len(prices),
        "train": train,
        "heldout": len(test),
        "first_price": prices[0].day,
        "first_train_target": rows[0].end,
        "training_end": rows[train - 1].end,
        "first_test_origin": test[0].origin,
        "first_test_target": test[0].end,
        "last_test_target": test[-1].end,
    }
    return Study(
        split,
        model,
        {"asset_a": compare(test, model, 0), "asset_b": compare(test, model, 1)},
    )


def render(result: Study) -> str:
    def encode(value: object) -> str:
        if isinstance(value, date):
            return value.isoformat()
        if isinstance(value, F):
            with localcontext(Context(prec=18)):
                return str(decimal(value))
        raise TypeError(type(value).__name__)

    units = {
        "returns": "simple fractions per observed interval, asset_a then asset_b",
        "covariance": "population, divisor n, squared simple returns",
        "return_sse": "sum of squared errors, return MSE divides by heldout count",
        "brier": "MSE of P(next return > 0), one binary event per asset",
        "decomposition": "MSE = uncertainty - resolution + reliability, distinct forecast bins",
        "saved": "unconditional minus conditional, positive favors conditional",
        "log": "mean negative natural log, Infinity for zero observed mass, Laplace adds one to each count",
        "precision": "18 significant digits in decimal strings, exact rational arithmetic before display except logarithms",
    }
    return json.dumps(
        {"units": units, **asdict(result)},
        default=encode,
        sort_keys=True,
        indent=2,
        allow_nan=False,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--csv", type=Path, help="chronological date,asset_a,asset_b CSV"
    )
    parser.add_argument("--train", type=int, help="number of complete lag/target pairs")
    args = parser.parse_args()
    if args.csv is not None and args.train is None:
        parser.error("--csv requires --train")
    try:
        if args.csv is None:
            prices = read_prices(StringIO(DEMO))
        else:
            with args.csv.open(encoding="utf-8-sig", newline="") as stream:
                prices = read_prices(stream)
        report = study(prices, 6 if args.train is None else args.train)
    except (OSError, ValueError, csv.Error) as exc:
        parser.error(str(exc))
    print(render(report))


if __name__ == "__main__":
    main()
