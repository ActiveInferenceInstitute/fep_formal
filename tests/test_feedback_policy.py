"""Numerical checks of hard preferences, sparse priors and finite penalties.

Three policies predict three distinct deterministic outcomes. On a four-ticket
grid all raw masses and integer-power weights below are exactly representable.
Only normalization and logarithmic evaluations need a tolerance.
"""

from itertools import product
from math import exp, fsum, inf, isclose, isfinite, log

import pytest

from fep_formal.methods import exponential_tilt, extended_kl, log_partition

Law = tuple[float, ...]
GRID = tuple(
    tuple(x / 4 for x in row) for row in product(range(5), repeat=3) if sum(row) == 4
)


def _objective(q: Law, prior: Law, scores: Law, precision: float) -> float:
    # A forbidden action contributes infinity only if the candidate charges it.
    cost = fsum(x * g for x, g in zip(q, scores, strict=True) if x)
    return cost + extended_kl(q, prior) / precision


@pytest.mark.parametrize("precision", [1, 2])
def test_every_four_ticket_law_on_three_policies(precision: int) -> None:
    """Check the optimizer, strict gap and both ways of breaking support."""
    for prior, preferences in product(GRID, repeat=2):
        scores = tuple(-log(c) if c else inf for c in preferences)
        weights = tuple(
            p * c**precision for p, c in zip(prior, preferences, strict=True)
        )
        z = sum(weights)
        values = [_objective(q, prior, scores, precision) for q in GRID]
        assert any(map(isfinite, values)) == (z > 0)
        if z == 0:
            assert all(value == inf for value in values)
            continue

        optimum = tuple(w / z for w in weights)
        best = _objective(optimum, prior, scores, precision)
        assert isclose(best, -log(z) / precision, rel_tol=0, abs_tol=1e-13)
        for q, value in zip(GRID, values, strict=True):
            supported = all(
                x == 0 or (p > 0 and c > 0)
                for x, p, c in zip(q, prior, preferences, strict=True)
            )
            assert isfinite(value) == supported
            # Compute the gap directly from the unnormalized weights.
            gap = fsum(
                x * log(x * z / w) if w else inf
                for x, w in zip(q, weights, strict=True)
                if x
            )
            assert isclose(value, best + gap / precision, rel_tol=0, abs_tol=1e-13)
            same = all(x * z == w for x, w in zip(q, weights, strict=True))
            assert (value == best) if same else (value > best)


def test_mask_normalization_and_limit_of_finite_penalties() -> None:
    prior = (1 / 4, 1 / 2, 1 / 4)
    # Preferences (3/4, 1/4, 0), precision two. The first two weights
    # are 9/64 and 2/64 before conditioning on allowed outcomes.
    potential = (2 * log(3 / 4), 2 * log(1 / 4), 0.0)
    masked_prior = (1 / 3, 2 / 3, 0.0)
    optimum = exponential_tilt(masked_prior, potential)
    assert optimum == pytest.approx((9 / 11, 2 / 11, 0.0), abs=1e-14)
    z = 11 / 64
    assert log(3 / 4) + log_partition(masked_prior, potential) == pytest.approx(
        log(z), abs=1e-14
    )
    previous = 1.0
    for penalty in (0, 1, 2, 5, 10, 15):
        penalized = (*potential[:2], -2 * penalty)
        law = exponential_tilt(prior, penalized)
        excluded = prior[2] * exp(-2 * penalty)
        assert log_partition(prior, penalized) == pytest.approx(
            log(z + excluded), abs=1e-14
        )
        assert law[2] == pytest.approx(excluded / (z + excluded), rel=1e-13, abs=0)
        distance = fsum(abs(x - y) for x, y in zip(law, optimum, strict=True)) / 2
        assert distance == pytest.approx(law[2], abs=1e-14)
        assert 0 < distance < previous
        previous = distance
    assert previous < 1e-12


def test_infeasible_limit_preserves_the_prior() -> None:
    prior = (0.0, 1 / 4, 3 / 4)
    scores = (0.0, inf, inf)
    assert all(_objective(q, prior, scores, 2) == inf for q in GRID)
    for penalty in (0, 1, 1000):
        potential = (0.0, -2 * penalty, -2 * penalty)
        assert exponential_tilt(prior, potential) == prior
        assert log_partition(prior, potential) == -2 * penalty


def test_reset_or_reveal_with_a_forbidden_observation() -> None:
    prior = (0.5, 0.5)
    preferences = (1.0, 0.0)
    predictions = ((1.0, 0.0), (0.5, 0.5))
    # Exact observation gives zero ambiguity. Lean's real log sends zero
    # to zero, so the real pragmatic cost vanishes for both policies.
    potential = tuple(
        fsum(
            x * ((log(c) if c else 0.0) - log(x))
            for x, c in zip(row, preferences, strict=True)
            if x
        )
        for row in predictions
    )
    scores = tuple(extended_kl(row, preferences) for row in predictions)
    assert potential == (0.0, log(2))
    assert scores == (0.0, inf)
    raw = exponential_tilt(prior, potential)
    assert raw == pytest.approx((1 / 3, 2 / 3), abs=1e-14)
    assert _objective(raw, prior, scores, 1) == inf
    hard = exponential_tilt((1.0, 0.0), potential)
    assert hard == (1.0, 0.0)
    assert _objective(hard, prior, scores, 1) == pytest.approx(log(2), abs=1e-14)
