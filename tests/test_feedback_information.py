"""Independent finite path checks for feedback information and filtering budgets.

Every probability is rational until the entropy or KL evaluation. Both filters
are obtained by conditioning the enumerated joint law, without a Bayes recursion.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import product
from math import fsum, log
from typing import NamedTuple

import pytest

Law = dict[tuple[int, ...], F]
Kernel = tuple[tuple[F, F], tuple[F, F]]
Tree = tuple[int, int, int]  # root, continuation on zero, continuation on one
TREES = list(product((0, 1), repeat=3))
X0, X1, X2, Y1, Y2 = range(5)
REPORTS = (Y1, Y2)
STAGES = ((X0, X1, Y1, ()), (X1, X2, Y2, (Y1,)))


class Model(NamedTuple):
    """Each entry gives the probability of one, indexed by action then input."""

    prior: F
    transition: Kernel
    sensor: Kernel


TRUE = Model(
    F(2, 5),
    ((F(1, 4), F(4, 5)), (F(1, 2), F(2, 3))),
    ((F(1, 6), F(3, 4)), (F(2, 5), F(4, 5))),
)
REFERENCE = Model(
    F(3, 5),
    ((F(1, 3), F(3, 5)), (F(3, 4), F(7, 8))),
    ((F(1, 3), F(4, 5)), (F(1, 4), F(2, 3))),
)
# Under action zero only state zero is reachable in the true experiment.
# The two sensors disagree on support at the unused state one.
SPARSE = Model(
    F(0),
    ((F(0), F(0)), (F(1, 2), F(0))),
    ((F(0), F(1)), (F(1, 4), F(1))),
)
SPARSE_REFERENCE = Model(
    F(1, 3),
    ((F(1, 4), F(2, 5)), (F(2, 3), F(1, 3))),
    ((F(1, 3), F(0)), (F(1, 2), F(1))),
)


def _mass(one: F, bit: int) -> F:
    return one if bit else 1 - one


def _paths(model: Model, tree: Tree) -> Law:
    law: Law = {}
    for x, u, v, y, z in product((0, 1), repeat=5):
        a, b = tree[0], tree[1 + y]
        mass = (
            _mass(model.prior, x)
            * _mass(model.transition[a][x], u)
            * _mass(model.sensor[a][u], y)
            * _mass(model.transition[b][u], v)
            * _mass(model.sensor[b][v], z)
        )
        if mass:
            law[x, u, v, y, z] = mass
    assert sum(law.values()) == 1
    return law


def _project(
    law: Law,
    columns: tuple[int, ...],
    given: tuple[int, ...] = (),
    value: tuple[int, ...] = (),
) -> Law:
    """Conditional marginal on an occupied event, dropping all zero atoms."""
    cells: Law = {}
    for path, mass in law.items():
        if tuple(path[i] for i in given) == value:
            cell = tuple(path[i] for i in columns)
            cells[cell] = cells.get(cell, F(0)) + mass
    total = sum(cells.values())
    assert total > 0
    return {cell: mass / total for cell, mass in cells.items()}


def _kl(p: Law, q: Law) -> float:
    assert p.keys() <= q.keys(), "unsupported positive atom"
    return fsum(mass * log(mass / q[key]) for key, mass in p.items())


def _conditional_kl(p: Law, q: Law, state: int, given: tuple[int, ...]) -> float:
    return fsum(
        weight * _kl(_project(p, (state,), given, h), _project(q, (state,), given, h))
        for h, weight in _project(p, given).items()
    )


def _row_kl(p: F, q: F) -> float:
    def row(one: F) -> Law:
        return {(i,): _mass(one, i) for i in (0, 1) if _mass(one, i)}

    return _kl(row(p), row(q))


def _kernel_kl(
    p: Law, tree: Tree, actual: Kernel, reference: Kernel, sensor: bool
) -> float:
    total = 0.0
    for old, new, _, history in STAGES:
        state = new if sensor else old
        for (x, *past), weight in _project(p, (state, *history)).items():
            a = tree[1 + past[0]] if past else tree[0]
            total += weight * _row_kl(actual[a][x], reference[a][x])
    return total


@pytest.mark.parametrize("tree", TREES)
@pytest.mark.parametrize(
    "actual,reference", [(TRUE, REFERENCE), (SPARSE, SPARSE_REFERENCE)]
)
def test_two_observer_kl_budget(tree: Tree, actual: Model, reference: Model) -> None:
    p, q = _paths(actual, tree), _paths(reference, tree)
    initial = _row_kl(actual.prior, reference.prior)
    transition = _kernel_kl(p, tree, actual.transition, reference.transition, False)
    sensor = _kernel_kl(p, tree, actual.sensor, reference.sensor, True)
    reports = _kl(_project(p, REPORTS), _project(q, REPORTS))
    terminal = _conditional_kl(p, q, X2, REPORTS)
    reverse = fsum(
        _conditional_kl(p, q, old, (*past, new)) for old, new, _, past in STAGES
    )
    full = _kl(p, q)
    assert full == pytest.approx(initial + transition + sensor, abs=1e-13)
    assert full == pytest.approx(reports + terminal + reverse, abs=1e-13)
    if actual == TRUE:
        assert min(initial, transition, sensor, reports, terminal, reverse) > 0
        assert reports + terminal < full


def _entropy(law: Law) -> float:
    return -fsum(mass * log(mass) for mass in law.values())


def _conditional_entropy(p: Law, state: int, given: tuple[int, ...]) -> float:
    return fsum(
        weight * _entropy(_project(p, (state,), given, h))
        for h, weight in _project(p, given).items()
    )


def _information(p: Law, left: tuple[int, ...], right: tuple[int, ...]) -> float:
    a, b = _project(p, left), _project(p, right)
    independent = {x + y: px * py for x, px in a.items() for y, py in b.items()}
    return _kl(_project(p, left + right), independent)


def _sensing(p: Law) -> float:
    return fsum(
        weight * _information(_project(p, (new, report), past, h), (0,), (1,))
        for _, new, report, past in STAGES
        for h, weight in _project(p, past).items()
    )


@pytest.mark.parametrize("tree", TREES)
@pytest.mark.parametrize("model", [TRUE, SPARSE])
def test_evolving_entropy_budget(tree: Tree, model: Model) -> None:
    p = _paths(model, tree)
    initial = _entropy(_project(p, (X0,)))
    terminal = _conditional_entropy(p, X2, REPORTS)
    change = innovation = forgotten = 0.0
    for old, new, _, past in STAGES:
        change += _conditional_entropy(p, new, past) - _conditional_entropy(
            p, old, past
        )
        innovation += _conditional_entropy(p, new, (*past, old))
        forgotten += _conditional_entropy(p, old, (*past, new))
    sensing = _sensing(p)
    assert sensing == pytest.approx(initial - terminal + change, abs=1e-13)
    assert sensing + terminal + forgotten == pytest.approx(
        initial + innovation, abs=1e-13
    )


def test_feedback_can_create_path_dependence_or_fresh_uncertainty() -> None:
    fair, reveal = (F(1, 2), F(1, 2)), (F(0), F(1))
    tree = (0, 0, 1)
    static = _paths(Model(F(1, 2), (reveal, reveal), (reveal, reveal)), tree)
    reset = _paths(Model(F(1, 2), (reveal, fair), (reveal, reveal)), tree)
    copy = _paths(Model(F(1, 2), ((F(0), F(0)), (F(1), F(1))), (fair, fair)), tree)
    assert _sensing(static) == pytest.approx(log(2), abs=1e-13)
    assert _sensing(reset) == pytest.approx(1.5 * log(2), abs=1e-13)
    assert _sensing(reset) > _entropy(_project(reset, (X0,)))
    assert _sensing(copy) == 0
    assert _information(copy, (X1, X2), REPORTS) == pytest.approx(log(2), abs=1e-13)


def test_only_occupied_rows_need_relative_support() -> None:
    tree = (0, 0, 1)
    p, q = _paths(SPARSE, tree), _paths(SPARSE_REFERENCE, tree)
    assert _project(p, REPORTS) == {(0, 0): F(1)}
    assert _project(q, REPORTS).keys() == set(product((0, 1), repeat=2))
    assert _kl(p, q) > 0
    with pytest.raises(AssertionError, match="unsupported positive atom"):
        _kl(q, p)


def test_switching_sensor_has_distinct_filters_after_the_same_reports() -> None:
    # On report one, the true masses for X1 = 0 and 1 are 106/1200 and 423/1200.
    # Action one then sends these to X2 = 0 with probabilities 1/2 and 1/3.
    p, q = _paths(TRUE, (0, 0, 1)), _paths(REFERENCE, (0, 0, 1))
    assert _project(p, (Y1,))[1,] == F(529, 1200)
    assert _project(p, (X1,), (Y1, X2), (1, 0))[1,] == F(141, 194)
    assert _project(p, REPORTS)[1, 0] == F(917, 6000)
    assert _project(q, REPORTS)[1, 0] == F(113, 500)
    assert _project(p, (X2,), REPORTS, (1, 0))[1,] == F(335, 917)
    assert _project(q, (X2,), REPORTS, (1, 0))[1,] == F(236, 339)
