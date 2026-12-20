"""Compute the whole exact binary test budget versus margin frontier."""

import argparse
import json
from collections.abc import Mapping
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from runpy import run_path
from types import MappingProxyType

_solver = run_path(str(Path(__file__).with_name("menu.py")))
Problem = _solver["Problem"]
load = _solver["load"]


@dataclass(frozen=True, slots=True)
class Cut:
    """An optimal comparison and a matching dual bound for one sign word."""

    margin: Q
    dual: tuple[Q, ...]
    difference: tuple[Q, ...] | None

    @classmethod
    def from_witness(cls, witness):
        return cls(
            Q(witness["margin"]),
            tuple(map(Q, witness["dual"])),
            tuple(map(Q, witness["difference"])) if "difference" in witness else None,
        )

    def losses(self) -> tuple[tuple[Q, Q], ...]:
        """State-indexed costs for actions zero and one, in that order."""
        if self.difference is None:
            raise ValueError("an infeasible cut has no strict comparison")
        return tuple((max(-a, Q(0)), max(a, Q(0))) for a in self.difference)

    def record(self):
        result = {"margin": str(self.margin), "dual": list(map(str, self.dual))}
        if self.difference is not None:
            result["difference"] = list(map(str, self.difference))
        return result


@dataclass(frozen=True, slots=True)
class Budget:
    """None for an impossible menu, () for an attainable empty one."""

    budget: int
    menu: tuple[str, ...] | None
    margin: Q | None

    def record(self):
        return {
            "budget": self.budget,
            "menu": list(self.menu) if self.menu is not None else None,
            "margin": str(self.margin) if self.margin is not None else None,
        }


@dataclass(frozen=True, slots=True)
class Frontier:
    problem: Problem
    cuts: Mapping[str, Cut]
    entries: tuple[Budget, ...]
    limiting_pair: tuple[int, int] | None

    @property
    def minimum(self) -> Budget:
        return next(x for x in self.entries if x.menu is not None)

    @property
    def ceiling(self) -> Budget:
        """First budget attaining the unrestricted optimum."""
        return next(x for x in self.entries if x.margin == self.entries[-1].margin)

    def select(self, budget: int) -> Budget:
        if type(budget) is not int or budget < 0:
            raise ValueError("expected a nonnegative integer budget")
        if budget < len(self.entries):
            return self.entries[budget]
        return replace(self.ceiling, budget=budget)

    def robust_to(self, epsilon: Q | int | str) -> Budget | None:
        """Cheapest menu certified by the strict row-wise ℓ¹ perturbation bound."""
        radius = epsilon if isinstance(epsilon, Q) else _solver["rational"](epsilon)
        if radius < 0:
            raise ValueError("negative perturbation radius")
        if len(self.entries) == 1:
            return self.minimum
        return next(
            (x for x in self.entries if x.margin is not None and x.margin > radius),
            None,
        )

    def record(self):
        pair = self.limiting_pair
        return {
            "schema": "decision-frontier/v1",
            "points": [list(map(str, row)) for row in self.problem.rows],
            "cuts": {word: cut.record() for word, cut in self.cuts.items()},
            "minimum": self.minimum.budget,
            "frontier": [entry.record() for entry in self.entries],
            "ceiling": {
                "budget": self.ceiling.budget,
                "pair": list(pair) if pair is not None else None,
                "margin": self.ceiling.record()["margin"],
            },
        }


def pair_ceiling(m: int, cuts: Mapping[str, Cut]) -> tuple[Q, tuple[int, int]]:
    """Any menu has to split every pair. Return the tightest pair bound."""

    def strongest(i, j):
        return max(cut.margin for s, cut in cuts.items() if s[i] != s[j])

    return min((strongest(i, j), (i, j)) for i, j in combinations(range(m), 2))


def design(problem: dict | Problem) -> Frontier:
    """Build a reusable immutable model. All comparisons are exact."""
    if not isinstance(problem, Problem):
        problem = Problem.parse(problem)
    m = len(problem.rows)
    raw = _solver["all_cuts"](problem.rows)
    cuts = MappingProxyType({s: Cut.from_witness(raw[s]) for s in sorted(raw)})
    if m == 1:
        return Frontier(problem, cuts, (Budget(0, (), None),), None)

    ceiling, pair = pair_ceiling(m, cuts)
    # A new layer replaces the incumbent only if the margin strictly improves.
    # This preserves a shortest menu on each plateau.
    entries = []
    best = Budget(0, None, None)
    for k, words, score in _solver["menu_layers"](m, raw):
        entries.extend(replace(best, budget=i) for i in range(len(entries), k))
        best = Budget(k, tuple(words), Q(score))
        if best.margin == ceiling:
            break
    if best.margin != ceiling:
        raise ArithmeticError("a distinct posterior pair lacks a certified cover")
    entries.extend(replace(best, budget=i) for i in range(len(entries), m))
    return Frontier(problem, cuts, tuple(entries), pair)


def solve_frontier(problem):
    """Export a fresh JSON-ready certificate, with no binary floats."""
    return design(problem).record()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "problem", help="JSON posterior rows and optional report masses"
    )
    args = parser.parse_args()
    try:
        print(json.dumps(solve_frontier(load(args.problem)), indent=2, sort_keys=True))
    except (ValueError, OSError, ArithmeticError) as exc:
        parser.error(str(exc))
