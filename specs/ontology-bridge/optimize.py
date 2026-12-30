"""Find and certify rational near-minimizers for the eight ontology experiments.

Run with python -m specs.ontology-bridge.optimize. Only the one-step state
law changes. The evidence and the past score are held fixed, and no policy
weights are optimized. Every returned gap is checked with integer products.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction as Q
from typing import NamedTuple

from fep_formal.methods.probes import _exact_push as _push
from fep_formal.methods.probes import _exact_require as require
from fep_formal.methods.probes import _RationalKernel as Kernel
from fep_formal.methods.probes import _RationalLaw as Law
from fep_formal.methods.probes import _resolution_inputs as reconstruct
from fep_formal.methods.probes import _ResolutionExperiment as Experiment

from .replay import reviewed_exchange

GRID = 10**16
TOLERANCE = Q(1, 10**12)


class Problem(NamedTuple):
    prediction: Law
    sensor: Kernel
    preference: Law


class Witness(NamedTuple):
    law: Law
    error: Q
    steps: int


def problem(x: Experiment, level: str) -> Problem:
    """The coarse experiment uses the prediction's Bayes reverse, fixed once."""
    if level == "fine":
        return Problem(x.prediction, x.sensor, x.preference)
    require(level == "coarse", "unknown resolution")
    return Problem(
        _push(x.prediction, x.grouping),
        tuple(_push(row, x.sensor) for row in x.expansion),
        x.preference,
    )


def exponents(sensor: Kernel) -> tuple[int, tuple[tuple[int, ...], ...]]:
    d = math.lcm(*(p.denominator for row in sensor for p in row))
    require(1 <= d <= 64, "sensor outside the reviewed power budget")
    return d, tuple(tuple(int(p * d) for p in row) for row in sensor)


def _rational_law(row: Law) -> bool:
    """The verifier accepts only exact, normalized probability vectors."""
    return (
        isinstance(row, tuple)
        and 1 <= len(row) <= 16
        and all(type(x) is Q and 0 <= x <= 1 for x in row)
        and sum(row) == 1
    )


def products(p: Problem, a: Law) -> tuple[int, dict[int, Q]]:
    """P_i = exp(D L_i) as rationals. No floating exponentials or logarithms."""
    return _row_products(p, a, None)


def reference_products(p: Problem, a: Law, reference: Law) -> tuple[int, dict[int, Q]]:
    """Fix the report law independently of the candidate state law.

    Equal products here certify a tilt. Only products() sets the reference
    to the candidate's own prediction as required for an optimum.
    """
    require(_rational_law(reference), "invalid report reference")
    return _row_products(p, a, reference)


def _row_products(
    p: Problem, a: Law, reference: Law | None
) -> tuple[int, dict[int, Q]]:
    require(isinstance(p, Problem), "invalid optimization problem")
    r, sensor, c = p
    require(
        _rational_law(r) and _rational_law(c),
        "expected normalized rational prediction and preference laws",
    )
    require(
        isinstance(sensor, tuple)
        and len(sensor) == len(r)
        and all(_rational_law(row) and len(row) == len(c) for row in sensor),
        "expected a normalized rational sensor with matching axes",
    )
    require(_rational_law(a) and len(a) == len(r), "invalid candidate law")
    require(all(bool(x) == bool(y) for x, y in zip(a, r, strict=True)), "wrong support")
    d, powers = exponents(sensor)
    v = _push(a, sensor) if reference is None else reference
    require(len(v) == len(c), "wrong report reference axis")
    values: dict[int, Q] = {}
    for i, mass in enumerate(a):
        if not mass:
            continue
        value = (mass / r[i]) ** d
        for y, m in enumerate(powers[i]):
            if m:
                require(v[y] > 0 and c[y] > 0, "unsupported report")
                value *= (v[y] / (sensor[i][y] * c[y])) ** m
        values[i] = value
    return d, values


def verify(p: Problem, a: Law, error: Q) -> None:
    """A posteriori check independent of how the candidate was found."""
    require(type(error) is Q and 0 <= error <= TOLERANCE, "invalid error budget")
    d, values = products(p, a)
    require(
        max(values.values()) <= (1 + d * error) * min(values.values()),
        "marginal product spread exceeds the error budget",
    )


def _root(x: Q, k: int) -> int:
    """Floor GRID * x**(1/k) by integer comparisons, for 0 < x <= 1."""
    target = x.numerator * GRID**k
    lo, hi = 0, GRID + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**k * x.denominator <= target:
            lo = mid
        else:
            hi = mid
    return lo


def _propose(a: Law, d: int, values: dict[int, Q]) -> Law:
    """Round a geometric half step, keeping positive masses positive."""
    roots = {i: a[i] ** (2 * d) / value for i, value in values.items()}
    scale = max(roots.values())
    rounded = [0] * len(a)
    for i, radicand in roots.items():
        rounded[i] = max(1, _root(radicand / scale, 2 * d))
    total = sum(rounded)
    return tuple(Q(x, total) for x in rounded)


def solve(p: Problem) -> Witness:
    a = p.prediction
    for n in range(65):
        d, values = products(p, a)
        low, high = min(values.values()), max(values.values())
        if high <= (1 + d * TOLERANCE) * low:
            error = Q(0) if high == low else TOLERANCE
            verify(p, a, error)
            return Witness(a, error, n)
        if n < 64:
            a = _propose(a, d, values)
    raise ValueError("no certified candidate within 64 rounded steps")


def report():
    _, index, exchange = reviewed_exchange()
    results = {}
    for name, case in sorted(exchange["examples"].items()):
        x = reconstruct(case)
        results[name] = {}
        for level in ("fine", "coarse"):
            w = solve(problem(x, level))
            results[name][level] = {
                "candidate": [str(mass) for mass in w.law],
                "excess_at_most_nats": str(w.error),
                "rounded_steps": w.steps,
            }
    return {
        "schema": "fep-formal/conditional-gfe-candidates/v1",
        "exchange_sha256": index["exchange_sha256"],
        "theorem": "FEP.GeneralizedInference.generalized_sub_le_product_bound",
        "scope": "Arithmetic checks for one policy and future step. Run the Lean probe separately.",
        "results": results,
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))
