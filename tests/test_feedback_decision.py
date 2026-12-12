"""Independent enumeration of posterior log loss and recovery after garbling.

Keep the joint masses rational. Only the logs and their weighted sums need
floating point. A forbidden truth in an occupied cell gives infinite loss.
"""

from fractions import Fraction as F
from itertools import product
from math import fsum, inf, isclose, log

import pytest

Law = tuple[F, ...]
Table = tuple[Law, ...]
POINT_ZERO = (F(1), F(0))
POINT_ONE = (F(0), F(1))
FAIR = (F(1, 2), F(1, 2))
CHANNELS = tuple(product((POINT_ZERO, FAIR, POINT_ONE), repeat=2))
TOL = 1e-12


def _output(joint: Table) -> Law:
    return tuple(sum(column, F(0)) for column in zip(*joint, strict=True))


def _posterior(joint: Table, fallback: Law) -> Table:
    """Condition each column of a joint table, choosing a version on null columns."""
    return tuple(
        tuple(row[y] / mass for row in joint) if mass else fallback
        for y, mass in enumerate(_output(joint))
    )


def _score(joint: Table, decoder: Table) -> float:
    return fsum(
        -mass * log(decoder[y][x]) if decoder[y][x] else inf
        for x, row in enumerate(joint)
        for y, mass in enumerate(row)
        if mass
    )


def _kl(actual: Law, reference: Law) -> float:
    return fsum(
        p * log(p / q) if q else inf
        for p, q in zip(actual, reference, strict=True)
        if p
    )


def _information(joint: Table) -> float:
    output = _output(joint)
    return fsum(
        mass * log(mass / (sum(row) * output[y]))
        for row in joint
        for y, mass in enumerate(row)
        if mass
    )


def _through(law: Law, channel: Table) -> Law:
    return tuple(
        sum((law[i] * row[y] for i, row in enumerate(channel)), F(0))
        for y in range(len(channel[0]))
    )


def _close(x: float, y: float) -> bool:
    return isclose(x, y, rel_tol=0, abs_tol=TOL)


@pytest.mark.parametrize("prior", [POINT_ZERO, POINT_ONE, FAIR, (F(2, 3), F(1, 3))])
def test_decoder_risk_and_experiment_recovery(prior: Law) -> None:
    """All binary experiments, garblings and reports on the two-ticket grid."""
    entropy = -fsum(mass * log(mass) for mass in prior if mass)
    for sensor, garbling in product(CHANNELS, repeat=2):
        # Marginalize the three-variable experiment in each order.
        paths = {
            (x, y, z): prior[x] * sensor[x][y] * garbling[y][z]
            for x, y, z in product(range(2), repeat=3)
        }
        fine = tuple(
            tuple(sum(paths[x, y, z] for z in range(2)) for y in range(2))
            for x in range(2)
        )
        coarse = tuple(
            tuple(sum(paths[x, y, z] for y in range(2)) for z in range(2))
            for x in range(2)
        )
        signals = tuple(
            tuple(sum(paths[x, y, z] for x in range(2)) for z in range(2))
            for y in range(2)
        )
        fine_min = _score(fine, _posterior(fine, POINT_ZERO))
        posterior = _posterior(coarse, POINT_ONE)
        coarse_min = _score(coarse, posterior)
        loss = _information(fine) - _information(coarse)
        assert _close(fine_min, entropy - _information(fine))
        assert _close(coarse_min - fine_min, loss)

        recovered = _posterior(signals, POINT_ZERO)
        # Predict the fine label with and without knowing the truth.
        missing = fsum(
            mass * _kl(tuple(paths[x, y, z] / mass for y in range(2)), recovered[z])
            for x, row in enumerate(coarse)
            for z, mass in enumerate(row)
            if mass
        )
        assert _close(missing, loss)
        rows = tuple(_through(_through(row, garbling), recovered) for row in sensor)
        occupied = [x for x, mass in enumerate(prior) if mass]
        exact = all(rows[x] == sensor[x] for x in occupied)
        error = fsum(prior[x] * _kl(sensor[x], rows[x]) for x in occupied)
        assert -TOL <= error <= loss + TOL
        assert _close(loss, 0) == exact

        output = _output(coarse)
        for decoder in CHANNELS:
            # Score hidden truths directly. Independently compare posteriors
            # with reports, weighting only occupied output rows.
            score = _score(coarse, decoder)
            regret = fsum(
                mass * _kl(posterior[z], decoder[z])
                for z, mass in enumerate(output)
                if mass
            )
            correct = all(
                decoder[z] == posterior[z] for z, mass in enumerate(output) if mass
            )
            assert _close(score - coarse_min, regret)
            assert _close(score - fine_min, loss + regret)
            assert _close(score, coarse_min) == correct
            assert _close(score, fine_min) == (correct and exact)


def test_null_columns_and_forbidden_report() -> None:
    # A fair bit is revealed on the diagonal. Erasing the observation
    # moves both truths to column zero. Reporting zero then misses truth one.
    half = F(1, 2)
    revealed = ((half, F(0)), (F(0), half))
    erased = ((half, F(0)), (half, F(0)))
    assert _score(revealed, (POINT_ZERO, POINT_ONE)) == 0
    assert _score(revealed, (FAIR, FAIR)) == log(2)
    assert _score(erased, (FAIR, POINT_ZERO)) == log(2)
    assert _score(erased, (FAIR, POINT_ONE)) == log(2)
    assert _score(erased, (POINT_ZERO, POINT_ONE)) == inf
    # With a totalized real log, assigning probability zero looks costless.
    assigned = (F(1), F(0))
    totalized = -fsum(half * (log(q) if q else 0) for q in assigned)
    assert totalized == 0 < _score(erased, (FAIR, FAIR))


def test_random_label_split_with_an_unused_report() -> None:
    # State zero is split between two labels. Merging them preserves the
    # whole experiment, although the merged label hides which split occurred.
    joint = ((F(1, 6), F(1, 3), F(0), F(0)), (F(0), F(0), F(1, 2), F(0)))
    merged = ((F(1, 2), F(0)), (F(0), F(1, 2)))
    split = ((F(1, 3), F(2, 3), F(0), F(0)), (F(0), F(0), F(1), F(0)))
    assert tuple(_through(row, split) for row in merged) == joint
    assert _close(_information(joint), _information(merged))
    assert _score(joint, _posterior(joint, POINT_ZERO)) == 0
    assert _score(joint, _posterior(joint, POINT_ONE)) == 0
