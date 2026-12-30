"""Independent arithmetic for the shared report reference and stochastic grouping."""

import json
import subprocess
import sys
from fractions import Fraction as Q
from importlib import import_module
from itertools import permutations
from math import prod
from pathlib import Path

import pytest

reference = import_module("specs.ontology-bridge.reference")
optimize = import_module("specs.ontology-bridge.optimize")
minima = import_module("specs.ontology-bridge.minima")


def _check_closed_form(lo: Q, hi: Q, scale: int) -> None:
    """The exponential of twice the optimized gap is a ratio of radicals."""
    # The candidate endpoints only need integer checks. This path uses no
    # logarithm, solver iterations or decimal comparisons.
    grid = 10**18
    x, y = Q(1414213562373095048, grid), Q(1259921049894873164, grid)
    tick = Q(1, grid)
    assert x**2 < 2 < (x + tick) ** 2
    assert y**3 < 2 < (y + tick) ** 3
    lower = ((1 + 2 * x) / 2) ** 4 / (1 + y + tick) ** 3
    upper = ((1 + 2 * (x + tick)) / 2) ** 4 / (1 + y) ** 3
    assert 1 < lo**2 < lower**scale < upper**scale < hi**2


def test_irregular_overlap_costs_and_independent_optima():
    """Changing preferences preserves the trial difference, but moves both costs."""
    results = reference.report()
    data = subprocess.check_output(
        [sys.executable, "-B", "-m", reference.__name__],
        cwd=Path(__file__).resolve().parents[1],
        timeout=30,
    )
    assert data == (json.dumps(results, indent=2, sort_keys=True) + "\n").encode()
    assert results["schema"] == "fep-formal/shared-report-bounds/v1"
    for swap, label in [(False, "original"), (True, "swapped")]:
        case = reference.overlap(swap=swap)
        costs = case["costs"]
        for level in ("fine", "coarse"):
            value = costs[level]["GFE"]
            # Exponentiating four times the score gives 4⁴ and 2·4⁴.
            assert (
                Q(value["ratio"]) ** 4
                == Q(512 if swap else 256) ** value["denominator"]
            )
        assert Q(costs["coarse_minus_fine"]["GFE"]["ratio"]) == 1
        comparison = reference.experiment(swap)
        assert results[label] == comparison.record()
        optimum = minima.compare(case)
        lo, hi = optimum.gap()
        assert (comparison.lower.ratio > 1) == swap
        assert comparison.lower.ratio**optimum.scale <= lo**comparison.lower.denominator
        assert hi**comparison.upper.denominator <= comparison.upper.ratio**optimum.scale
        if not swap:
            assert comparison.lower.ratio == comparison.upper.ratio == lo == hi == 1
            assert (
                comparison.fine.residual.ratio == comparison.coarse.residual.ratio == 1
            )
        else:
            _check_closed_form(lo, hi, optimum.scale)
            assert (
                comparison.fine.residual.ratio > 1
                and comparison.coarse.residual.ratio > 1
            )


def test_shared_reference_has_a_positive_lower_bound_even_with_two_residuals():
    """Reconstruct the two report KLs without the row-cost implementation."""
    comparison = reference.experiment(True)
    x, y = comparison.fine, comparison.coarse
    assert x.reference == y.reference == tuple(Q(i, 569) for i in (200, 225, 144))
    assert x.output == tuple(Q(i, 93) for i in (36, 32, 25))
    assert y.output == (Q(3, 11), Q(1, 2), Q(5, 22))
    for side in (x, y):
        d = side.residual.denominator
        assert all((p * d).denominator == 1 for p in side.output)
        assert side.residual.ratio == prod(
            (p / v) ** int(p * d)
            for p, v in zip(side.output, side.reference, strict=True)
        )
    chi = sum((p - v) ** 2 / v for p, v in zip(x.output, x.reference, strict=True))
    assert chi == Q(350353, 31136400) < Q(1, 80) < Q(1, 20) < 1 - Q(88, 93)
    for value, side, sign in [(comparison.lower, x, -1), (comparison.upper, y, 1)]:
        n = value.denominator
        k, r = divmod(n, side.residual.denominator)
        assert r == 0
        assert value.ratio == Q(93, 88) ** n * side.residual.ratio ** (k * sign)


def test_rational_tilt_is_not_an_optimum_certificate():
    case = reference.overlap(swap=True)
    x = reference.reconstruct(case)
    cert = reference.experiment(True)
    for side, level in ((cert.fine, "fine"), (cert.coarse, "coarse")):
        task = optimize.problem(x, level)
        assert side.output != side.reference
        with pytest.raises(ValueError, match="product spread"):
            optimize.verify(task, side.tilt, Q(0))
        with pytest.raises(ValueError, match="unequal row costs"):
            reference.certify(task, side.reference, task.prediction)
        with pytest.raises(ValueError, match="wrong report reference axis"):
            reference.certify(task, (Q(1),), side.tilt)
        with pytest.raises(ValueError, match="unsupported report"):
            reference.certify(task, (Q(1), Q(0), Q(0)), side.tilt)
        for bad in (None, (1.0, 0.0, 0.0), (Q(0),) * 3):
            with pytest.raises(ValueError, match="invalid report reference"):
                reference.certify(task, bad, side.tilt)


def test_shared_reference_permutations_and_sparse_support():
    result = reference.experiment(True)
    case = reference.overlap(swap=True)
    x = reference.reconstruct(case)
    for order in permutations(range(3)):
        for level, expected in [("fine", result.fine), ("coarse", result.coarse)]:
            task = optimize.problem(x, level)
            sensor = tuple(tuple(row[i] for i in order) for row in task.sensor)
            preference = tuple(task.preference[i] for i in order)
            permuted = task._replace(sensor=sensor, preference=preference)
            v = tuple(expected.reference[i] for i in order)
            checked = reference.certify(permuted, v, expected.tilt)
            assert (
                checked.cost == expected.cost and checked.residual == expected.residual
            )
    one, zero = Q(1), Q(0)
    sensor = ((one, zero), (zero, one))
    prior = (one, zero)
    task = optimize.Problem(prior, sensor, prior)
    bound = reference.certify(task, prior, prior)
    assert bound.residual.ratio == bound.cost.ratio == 1
    with pytest.raises(ValueError, match="wrong support"):
        reference.certify(task, prior, (zero, one))
    with pytest.raises(ValueError, match="Boolean preference"):
        reference.overlap(swap=1)
