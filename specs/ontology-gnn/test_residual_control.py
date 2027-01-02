"""Exact witnesses for the residual bounds, independent of the Lean proofs.

Each move has a true stage cost and a deterministic next belief. A singleton
experiment realizes the first two examples with just a fee. The last example
measures all costs in units of log(2).
"""

from fractions import Fraction as F

import pytest

Moves = tuple[tuple[tuple[F, int], ...], ...]


def _bill(moves: Moves, policy: tuple[int, ...], horizon: int) -> tuple[F, ...]:
    """Evaluate all starting beliefs with zero terminal cost."""
    selected = [row[a] for row, a in zip(moves, policy, strict=True)]
    values = (F(0),) * len(moves)
    for _ in range(horizon):
        values = tuple(cost + values[dest] for cost, dest in selected)
    return values


def _residuals(moves: Moves, v: tuple[F, ...]) -> tuple[tuple[F, ...], ...]:
    return tuple(
        tuple(cost + v[dest] - current for cost, dest in row)
        for row, current in zip(moves, v, strict=True)
    )


@pytest.mark.parametrize("width,span", [(F(3, 5), F(7, 3)), (F(0), F(2)), (F(1), F(0))])
def test_width_and_terminal_span_are_both_sharp(width: F, span: F) -> None:
    # Action 0 sends either belief to 0, action 1 sends either to 1.
    moves = (((width, 0), (-span, 1)), ((span + width, 0), (F(0), 1)))
    v = (F(-4, 7), F(-4, 7) + span)
    residuals = _residuals(moves, v)
    assert residuals == _residuals(moves, tuple(x + 17 for x in v))
    lower = min(min(row) for row in residuals)
    upper = max(row[0] for row in residuals)
    assert (lower, upper, max(v) - min(v)) == (0, width, span)

    for n in (0, 1, 2, 7, 500):
        chosen = _bill(moves, (0, 0), n)
        rival = _bill(moves, (1, 1), n)
        for b in range(2):
            regret = chosen[b] - rival[b]
            bound = n * (upper - lower) + max(v) - min(v)
            assert regret <= bound
            assert regret == (bound if n else 0)


def test_strict_one_step_choice_can_lose_in_the_long_run() -> None:
    # At A, staying costs 1 each time. Paying 2 once reaches absorbing B.
    moves = (((F(1), 0), (F(2), 1)), ((F(0), 1), (F(1), 1)))
    residuals = _residuals(moves, (F(0), F(0)))
    assert all(stay < switch for stay, switch in residuals)
    for n in (1, 2, 3, 500):
        greedy = _bill(moves, (0, 0), n)[0]
        switch_once = _bill(moves, (1, 0), n)[0]
        assert greedy / n == 1
        assert switch_once / n == F(2, n)
        assert (greedy > switch_once) == (n > 2)


def test_lower_certificate_must_discount_the_rivals_grouping_error() -> None:
    # Uniform binary states, revealing reports and uniform preferences.
    # Pooling both states into one occupied cell preserves the report law.
    half = F(1, 2)
    prior = preferences = (half, half)
    revealing = ((F(1), F(0)), (F(0), F(1)))
    pooled_row = tuple(
        sum((prior[s] * revealing[s][y] for s in range(2)), F(0)) for y in range(2)
    )
    assert pooled_row == preferences  # Both KL terms vanish.

    def entropy(row: tuple[F, ...]) -> F:
        # Only probabilities 1 and 1/2 contribute on positive support.
        surprise = {F(1): F(0), half: F(1)}
        return sum((p * surprise[p] for p in row if p), F(0))

    fine = sum((prior[s] * entropy(revealing[s]) for s in range(2)), F(0))
    pooled = entropy(pooled_row)
    uncertainty = entropy(prior)  # The cell reveals nothing about the state.
    assert (fine, pooled, uncertainty) == (0, 1, 1)

    # Action 0 pools for scoring. Action 1 retains both cells and pays a fee.
    # The actual dynamics always return to the single control belief.
    moves = (((fine, 0), (fine + half, 0)),)
    scores = (pooled, fine + half)
    assert scores[1] < scores[0]
    lower = min(scores[0] - uncertainty, scores[1])
    upper = scores[1]
    for n in (1, 3, 20):
        regret = _bill(moves, (1,), n)[0] - _bill(moves, (0,), n)[0]
        assert regret == n * (upper - lower) == n * half
        assert regret > n * (upper - min(scores))


def test_halving_is_optimal_in_the_limit_but_never_at_finite_horizon() -> None:
    for t in (0, 1, 20):
        for horizon in (1, 2, 10, 100):
            payments = [F(1, 2 ** (i + 1)) for i in range(t, t + horizon)]
            total = sum(payments, F(0))
            assert total == F(1, 2**t) - F(1, 2 ** (t + horizon))
            assert 0 < sum((a / 2 for a in payments), F(0)) < total
            assert total / horizon < F(1, horizon)
