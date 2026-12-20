"""Exact inputs shared by the solver and its independent certificate checkers."""

import json
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path


def unique_fields(items):
    result = {}
    for name, value in items:
        if name in result:
            raise ValueError(f"duplicate field {name}")
        result[name] = value
    return result


def load(path):
    return json.loads(
        Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique_fields
    )


def rational(value) -> Q:
    if type(value) not in (int, str):
        raise ValueError(
            "use integers or quoted rationals, never floating-point numbers"
        )
    try:
        return Q(value)
    except ZeroDivisionError as exc:
        raise ValueError("zero denominator") from exc


def distribution(values, size) -> tuple[Q, ...]:
    if not isinstance(values, list) or not size or len(values) != size:
        raise ValueError("missing or inconsistent distribution")
    row = tuple(map(rational, values))
    if min(row) < 0 or sum(row) != 1:
        raise ValueError("probabilities must be nonnegative and sum to one")
    return row


@dataclass(frozen=True, slots=True)
class Problem:
    """Occupied beliefs in first-occurrence order, with the source report map."""

    rows: tuple[tuple[Q, ...], ...]
    report_to_row: tuple[int | None, ...]

    def __post_init__(self):
        if not isinstance(self.rows, tuple) or not self.rows:
            raise ValueError("missing occupied rows")
        for row in self.rows:
            if (
                not isinstance(row, tuple)
                or len(row) != len(self.rows[0])
                or any(not isinstance(x, Q) or x < 0 for x in row)
                or sum(row) != 1
            ):
                raise ValueError(
                    "expected a rectangular tuple of rational probability rows"
                )
        if len(set(self.rows)) != len(self.rows):
            raise ValueError("duplicate occupied row")
        if not isinstance(self.report_to_row, tuple) or any(
            i is not None and type(i) is not int for i in self.report_to_row
        ):
            raise ValueError("expected integer report indices or None")
        order = dict.fromkeys(i for i in self.report_to_row if i is not None)
        if tuple(order) != tuple(range(len(self.rows))):
            raise ValueError("inconsistent occupied row mapping")

    @classmethod
    def parse(cls, problem):
        if not isinstance(problem, dict) or set(problem) - {"posteriors", "masses"}:
            raise ValueError("expected posteriors and optional masses")
        raw = problem.get("posteriors")
        if not isinstance(raw, list) or not raw or not isinstance(raw[0], list):
            raise ValueError("need a nonempty matrix of posterior rows")
        weights = (
            distribution(problem["masses"], len(raw))
            if "masses" in problem
            else [Q(1, len(raw))] * len(raw)
        )
        occupied = {}
        indices = []
        for values, weight in zip(raw, weights, strict=True):
            row = distribution(values, len(raw[0]))
            indices.append(occupied.setdefault(row, len(occupied)) if weight else None)
        return cls(tuple(occupied), tuple(indices))


def points(problem):
    return Problem.parse(problem).rows
