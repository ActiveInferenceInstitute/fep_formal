"""Deterministic mathematical boundary probes; explanatory non-proof evidence."""

from __future__ import annotations

import json
import math
import re
from collections.abc import Collection, Iterator, Sequence
from dataclasses import dataclass
from decimal import (
    ROUND_HALF_EVEN,
    Context,
    Decimal,
    DivisionByZero,
    InvalidOperation,
    Overflow,
    localcontext,
)
from fractions import Fraction
from numbers import Real
from sys import float_info
from typing import Any, NamedTuple, TypeVar

from fep_formal._paths import FepFormalError


class BoundaryProbeError(ValueError, FepFormalError):
    """A probability, support, or floating-point range contract failed."""


@dataclass(frozen=True)
class FiniteMapValue:
    """Optimal correct counts before and after observing the row of a joint table."""

    total_count: int
    fixed_success_count: int
    observed_success_count: int
    common_optimal_classes: tuple[int, ...]

    @property
    def gain(self) -> Fraction:
        """Exact increase in success probability for zero-one classification loss."""
        return Fraction(
            self.observed_success_count - self.fixed_success_count, self.total_count
        )


def _integer_rows(table: Sequence[Sequence[int]], name: str) -> Iterator[Sequence[int]]:
    """Validate a nonempty rectangular table one row at a time."""
    if not isinstance(table, Sequence) or not table:
        raise BoundaryProbeError(f"{name} needs at least one row")
    width = 0
    for row in table:
        if (
            not isinstance(row, Sequence)
            or isinstance(row, (str, bytes, bytearray))
            or not row
        ):
            raise BoundaryProbeError(f"each {name} row needs at least one entry")
        if width and len(row) != width:
            raise BoundaryProbeError(f"all {name} rows must have the same width")
        width = len(row)
        if any(
            not isinstance(value, int) or isinstance(value, bool) or value < 0
            for value in row
        ):
            raise BoundaryProbeError(f"{name} must be nonnegative integers")
        yield row


def finite_map_value(counts: Sequence[Sequence[int]]) -> FiniteMapValue:
    """Compute the value of observing a row before classifying its hidden class.

    Each row gives joint integer counts across the same ordered classes. Counts
    must be nonnegative and the whole table must have positive mass. Empty-mass
    rows are allowed. A class is optimal across all rows exactly when its
    column total attains the sum of the row maxima (ties included).
    """
    totals: list[int] = []
    observed = 0
    for row in _integer_rows(counts, "joint counts"):
        if not totals:
            totals = [0] * len(row)
        for index, count in enumerate(row):
            totals[index] += count
        observed += max(row)
    total = sum(totals)
    if not total:
        raise BoundaryProbeError("joint counts must have positive total mass")
    return FiniteMapValue(
        total_count=total,
        fixed_success_count=max(totals),
        observed_success_count=observed,
        common_optimal_classes=tuple(
            i for i, value in enumerate(totals) if value == observed
        ),
    )


@dataclass(frozen=True)
class FiniteDecisionValue:
    """Minimum count-weighted loss with a fixed or observation-dependent action."""

    total_count: int
    fixed_loss_sum: int
    observed_loss_sum: int
    common_optimal_actions: tuple[int, ...]

    @property
    def gain(self) -> Fraction:
        """Exact reduction in expected loss from observing the row."""
        return Fraction(self.fixed_loss_sum - self.observed_loss_sum, self.total_count)


def _row_action_losses(
    row: Sequence[int], actions: Sequence[Sequence[int]]
) -> list[int]:
    if len(row) != len(actions[0]):
        raise BoundaryProbeError("losses needs one row per class in counts")
    return [
        sum(count * cost for count, cost in zip(row, column, strict=True))
        for column in actions
    ]


def _decision_loss_sums(
    counts: Sequence[Sequence[int]],
    losses: Sequence[Sequence[int]],
    groups: Sequence[int] | None,
) -> tuple[int, int, dict[int, list[int]]]:
    """Accumulate action losses per group and the loss with fully observed rows."""
    actions = tuple(zip(*_integer_rows(losses, "losses"), strict=True))
    by_group: dict[int, list[int]] = {}
    total = observed = 0
    for index, row in enumerate(_integer_rows(counts, "joint counts")):
        total += sum(row)
        row_losses = _row_action_losses(row, actions)
        observed += min(row_losses)
        label = 0 if groups is None else groups[index]
        accumulated = by_group.get(label)
        if accumulated is None:
            by_group[label] = row_losses
        else:
            for action, loss in enumerate(row_losses):
                accumulated[action] += loss
    if not total:
        raise BoundaryProbeError("joint counts must have positive total mass")
    return total, observed, by_group


def finite_decision_value(
    counts: Sequence[Sequence[int]], losses: Sequence[Sequence[int]]
) -> FiniteDecisionValue:
    """Evaluate a finite decision problem by exact integer arithmetic.

    Counts are indexed by observation and class. Losses are indexed by class
    and action. A row's loss for an action is the dot product of its counts
    with that action's loss column. Zero-mass observations tie all actions.
    """
    total, observed, by_group = _decision_loss_sums(counts, losses, None)
    fixed = by_group[0]
    return FiniteDecisionValue(
        total_count=total,
        fixed_loss_sum=min(fixed),
        observed_loss_sum=observed,
        common_optimal_actions=tuple(
            i for i, loss in enumerate(fixed) if loss == observed
        ),
    )


@dataclass(frozen=True)
class FiniteGroupedDecisionValue:
    """Optimal count-weighted losses when information ranges from none to full."""

    total_count: int
    fixed_loss_sum: int
    grouped_loss_sum: int
    observed_loss_sum: int
    group_labels: tuple[int, ...]

    @property
    def group_gain(self) -> Fraction:
        """Expected loss saved by learning the group."""
        return Fraction(self.fixed_loss_sum - self.grouped_loss_sum, self.total_count)

    @property
    def refinement_gain(self) -> Fraction:
        """Additional expected loss saved by learning the row within its group."""
        return Fraction(
            self.grouped_loss_sum - self.observed_loss_sum, self.total_count
        )

    @property
    def gain(self) -> Fraction:
        """Total expected loss saved by learning the row."""
        return Fraction(self.fixed_loss_sum - self.observed_loss_sum, self.total_count)


def finite_grouped_decision_value(
    counts: Sequence[Sequence[int]],
    losses: Sequence[Sequence[int]],
    groups: Sequence[int],
) -> FiniteGroupedDecisionValue:
    """Evaluate fixed, group-dependent, and row-dependent decisions exactly.

    Counts are observation by class, and losses are class by action. Assign
    each row a nonnegative integer group label. The grouped policy chooses a
    single action for all rows sharing its label, minimizing their combined
    loss. Labels appear in input order, including groups of zero total mass.
    """
    if (
        not isinstance(groups, Sequence)
        or isinstance(groups, (str, bytes, bytearray))
        or not isinstance(counts, Sequence)
        or len(groups) != len(counts)
    ):
        raise BoundaryProbeError("groups needs one integer label per observation row")
    if any(
        not isinstance(label, int) or isinstance(label, bool) or label < 0
        for label in groups
    ):
        raise BoundaryProbeError("group labels must be nonnegative integers")
    total, observed, by_group = _decision_loss_sums(counts, losses, groups)
    fixed = min(sum(column) for column in zip(*by_group.values(), strict=True))
    grouped = sum(min(costs) for costs in by_group.values())
    return FiniteGroupedDecisionValue(
        total_count=total,
        fixed_loss_sum=fixed,
        grouped_loss_sum=grouped,
        observed_loss_sum=observed,
        group_labels=tuple(by_group),
    )


@dataclass(frozen=True)
class FiniteChannelDecisionValue:
    """Optimal losses when an observation passes through a finite rational channel."""

    total_count: int
    channel_denominator: int
    output_counts: tuple[tuple[int, ...], ...]
    fixed_loss_sum: int
    observed_loss_sum: int
    scaled_channel_loss_sum: int
    optimal_actions_by_output: tuple[tuple[int, ...], ...]
    common_optimal_actions_by_output: tuple[tuple[int, ...], ...]

    @property
    def channel_risk(self) -> Fraction:
        """Minimum expected loss per case when only the channel output is observed."""
        return Fraction(
            self.scaled_channel_loss_sum, self.total_count * self.channel_denominator
        )

    @property
    def channel_gain(self) -> Fraction:
        """Loss saved per original case by observing the channel output."""
        return Fraction(
            self.fixed_loss_sum * self.channel_denominator
            - self.scaled_channel_loss_sum,
            self.total_count * self.channel_denominator,
        )

    @property
    def refinement_gain(self) -> Fraction:
        """Additional loss saved per original case by learning the input row."""
        return Fraction(
            self.scaled_channel_loss_sum
            - self.observed_loss_sum * self.channel_denominator,
            self.total_count * self.channel_denominator,
        )

    @property
    def gain(self) -> Fraction:
        """Total expected loss saved by observing the input row."""
        return Fraction(self.fixed_loss_sum - self.observed_loss_sum, self.total_count)


def _channel_tickets(
    channel: Sequence[Sequence[int]], name: str
) -> tuple[tuple[Sequence[int], ...], int]:
    rows = tuple(_integer_rows(channel, name))
    denominator = sum(rows[0])
    if denominator == 0 or any(sum(row) != denominator for row in rows):
        raise BoundaryProbeError(f"{name} rows must have the same positive sum")
    return rows, denominator


def finite_channel_decision_value(
    counts: Sequence[Sequence[int]],
    losses: Sequence[Sequence[int]],
    channel: Sequence[Sequence[int]],
) -> FiniteChannelDecisionValue:
    """Pass observation-by-class counts through a class-independent channel.

    Each input row of the channel gives nonnegative integer weights for the
    same outputs and has the same positive total D. Output counts and the
    channel loss sum are scaled by D. Fixed and fully observed loss sums are
    in original count units. Output and action indices follow column order.
    """
    weights, denominator = _channel_tickets(channel, "channel")
    if not isinstance(counts, Sequence) or len(weights) != len(counts):
        raise BoundaryProbeError("channel needs one row per observation in counts")
    actions = tuple(zip(*_integer_rows(losses, "losses"), strict=True))
    output_counts = [[0] * len(actions[0]) for _ in weights[0]]
    # With the input revealed, its minimizing action can be chosen separately
    # for each row. Track that lower bound for each output to identify ties.
    fine_bounds = [0] * len(output_counts)
    fixed = [0] * len(actions)
    total = observed = 0
    for row, tickets in zip(
        _integer_rows(counts, "joint counts"), weights, strict=True
    ):
        row_losses = _row_action_losses(row, actions)
        minimum = min(row_losses)
        total += sum(row)
        observed += minimum
        for action, cost in enumerate(row_losses):
            fixed[action] += cost
        for output, weight in enumerate(tickets):
            if weight:
                fine_bounds[output] += weight * minimum
                for cls, count in enumerate(row):
                    output_counts[output][cls] += weight * count
    if not total:
        raise BoundaryProbeError("joint counts must have positive total mass")

    channel_loss = 0
    optimal = []
    common = []
    for joint, fine_bound in zip(output_counts, fine_bounds, strict=True):
        output_losses = _row_action_losses(joint, actions)
        minimum = min(output_losses)
        minimizers = tuple(i for i, cost in enumerate(output_losses) if cost == minimum)
        channel_loss += minimum
        optimal.append(minimizers)
        # Nonnegative weighted regrets sum to zero iff each supported regret
        # vanishes. An impossible output gives a tie across all actions.
        common.append(minimizers if minimum == fine_bound else ())
    return FiniteChannelDecisionValue(
        total_count=total,
        channel_denominator=denominator,
        output_counts=tuple(tuple(row) for row in output_counts),
        fixed_loss_sum=min(fixed),
        observed_loss_sum=observed,
        scaled_channel_loss_sum=channel_loss,
        optimal_actions_by_output=tuple(optimal),
        common_optimal_actions_by_output=tuple(common),
    )


@dataclass(frozen=True)
class ChannelProbabilityMismatch:
    """One target probability and the probability produced by the supplied witness."""

    input_index: int
    output_index: int
    expected: Fraction
    simulated: Fraction


@dataclass(frozen=True)
class ChannelGarblingCheck:
    """Entrywise comparison of a target with the source followed by the witness."""

    matches: bool
    simulated_counts: tuple[tuple[int, ...], ...]
    simulated_denominator: int
    target_denominator: int
    first_mismatch: ChannelProbabilityMismatch | None


def check_channel_garbling(
    source: Sequence[Sequence[int]],
    target: Sequence[Sequence[int]],
    postprocessor: Sequence[Sequence[int]],
) -> ChannelGarblingCheck:
    """Check whether the given postprocessor sends the source channel to the target.

    Each channel is an input-by-output matrix of nonnegative integer tickets
    with its own common positive row sum. The postprocessor maps source outputs
    to target outputs. A failed check identifies a mismatch for this witness.
    """
    source_rows, source_denominator, target_rows, target_denominator = (
        _comparison_channels(source, target)
    )
    post_rows, post_denominator = _channel_tickets(postprocessor, "postprocessor")
    if len(post_rows) != len(source_rows[0]):
        raise BoundaryProbeError("postprocessor needs one row per source output")
    if len(post_rows[0]) != len(target_rows[0]):
        raise BoundaryProbeError("postprocessor needs one column per target output")

    denominator = source_denominator * post_denominator
    columns = tuple(zip(*post_rows, strict=True))
    simulated_counts = []
    mismatch = None
    for i, (row, target_row) in enumerate(zip(source_rows, target_rows, strict=True)):
        simulated_row = []
        for j, column in enumerate(columns):
            count = sum(
                weight * tickets for weight, tickets in zip(row, column, strict=True)
            )
            simulated_row.append(count)
            if (
                mismatch is None
                and count * target_denominator != target_row[j] * denominator
            ):
                mismatch = ChannelProbabilityMismatch(
                    input_index=i,
                    output_index=j,
                    expected=Fraction(target_row[j], target_denominator),
                    simulated=Fraction(count, denominator),
                )
        simulated_counts.append(tuple(simulated_row))
    return ChannelGarblingCheck(
        matches=mismatch is None,
        simulated_counts=tuple(simulated_counts),
        simulated_denominator=denominator,
        target_denominator=target_denominator,
        first_mismatch=mismatch,
    )


_Tickets = Sequence[Sequence[int]]
_IntegerMatrix = tuple[tuple[int, ...], ...]
_SimplexRow = dict[int, Fraction]
# The right-hand side is stored with a key distinct from all variable indices.
_RHS = -1
_ZERO = Fraction(0)
_ONE = Fraction(1)


class ChannelSearchLimit(BoundaryProbeError):
    """The requested pivot budget expired before the search reached a conclusion."""


@dataclass(frozen=True)
class ChannelSeparation:
    """Uniform-prior payoff of reporting the target versus the best source policy."""

    payoffs: _IntegerMatrix
    target_score: Fraction
    source_bound: Fraction

    @property
    def separates(self) -> bool:
        """A strict advantage for the target rules out every postprocessor."""
        return self.target_score > self.source_bound


@dataclass(frozen=True)
class ChannelGarblingSearch:
    """A replayable stochastic witness or a separating decision problem."""

    feasible: bool
    postprocessor: _IntegerMatrix | None
    separation: ChannelSeparation | None
    pivots: int


def _comparison_channels(
    source: _Tickets, target: _Tickets
) -> tuple[tuple[Sequence[int], ...], int, tuple[Sequence[int], ...], int]:
    source_rows, source_denominator = _channel_tickets(source, "source")
    target_rows, target_denominator = _channel_tickets(target, "target")
    if len(source_rows) != len(target_rows):
        raise BoundaryProbeError("source and target must have the same input rows")
    return source_rows, source_denominator, target_rows, target_denominator


def check_channel_separation(
    source: _Tickets, target: _Tickets, payoffs: _Tickets
) -> ChannelSeparation:
    """Score an input-by-target-output integer payoff table under a uniform prior.

    A source policy can randomize its report for each output. Its expected
    payoff is linear in each such distribution, so a best deterministic
    report per output attains the bound over all policies.
    """
    source_rows, source_denominator, target_rows, target_denominator = (
        _comparison_channels(source, target)
    )
    scores = tuple(tuple(row) for row in _integer_rows(payoffs, "payoffs"))
    if len(scores) != len(target_rows) or len(scores[0]) != len(target_rows[0]):
        raise BoundaryProbeError("payoffs must have the same dimensions as the target")
    earned = sum(
        weight * score
        for row, payoff in zip(target_rows, scores, strict=True)
        for weight, score in zip(row, payoff, strict=True)
    )
    actions = tuple(zip(*scores, strict=True))
    best = sum(
        max(
            sum(w * p for w, p in zip(signal, action, strict=True))
            for action in actions
        )
        for signal in zip(*source_rows, strict=True)
    )
    inputs = len(target_rows)
    return ChannelSeparation(
        scores,
        Fraction(earned, inputs * target_denominator),
        Fraction(best, inputs * source_denominator),
    )


def _subtract_multiple(
    row: _SimplexRow, multiple: Fraction, other: _SimplexRow
) -> None:
    """Subtract a scaled sparse row in place and discard exact zeros."""
    for column, value in other.items():
        updated = row.get(column, _ZERO) - multiple * value
        if updated:
            row[column] = updated
        else:
            row.pop(column, None)


def _garbling_constraints(
    source: _Tickets, source_denominator: int, target: _Tickets, target_denominator: int
) -> list[_SimplexRow]:
    """Stochastic row sums and source-weighted target marginals, with RHS ≥ 0."""
    signals, reports = len(source[0]), len(target[0])
    rows: list[_SimplexRow] = []
    for signal in range(signals):
        row = {signal * reports + report: _ONE for report in range(reports)}
        row[_RHS] = _ONE
        rows.append(row)
    # The final marginal follows from each channel and postprocessor row summing to one.
    for observed, desired in zip(source, target, strict=True):
        weights = [
            (j * reports, Fraction(w, source_denominator))
            for j, w in enumerate(observed)
            if w
        ]
        for report in range(reports - 1):
            row = {start + report: weight for start, weight in weights}
            if desired[report]:
                row[_RHS] = Fraction(desired[report], target_denominator)
            rows.append(row)
    return rows


def _garbling_phase_one(
    rows: list[_SimplexRow], variables: int, max_pivots: int | None
) -> tuple[list[int], _SimplexRow, int]:
    """Minimize total artificial mass; objective stores reduced costs and minus the value."""
    basis = []
    objective: _SimplexRow = {}
    for index, row in enumerate(rows):
        artificial = variables + index
        basis.append(artificial)
        _subtract_multiple(objective, _ONE, row)
        row[artificial] = _ONE
    pivots = _minimize_tableau(rows, basis, objective, max_pivots, phase_one=True)
    return basis, objective, pivots


def _minimize_tableau(
    rows: list[_SimplexRow],
    basis: list[int],
    objective: _SimplexRow,
    max_pivots: int | None,
    *,
    phase_one: bool = False,
) -> int:
    """Pivot a bounded, primal-feasible equality tableau in place using Bland's rule."""
    pivots = 0
    while not phase_one or objective.get(_RHS, _ZERO) < 0:
        # Bland's smallest-index entering and minimum-ratio leaving rules
        # give finite termination even for linearly dependent constraints.
        entering = min(
            (j for j, v in objective.items() if j >= 0 and v < 0), default=None
        )
        if entering is None:
            break
        if max_pivots is not None and pivots >= max_pivots:
            quantity = "feasibility" if phase_one else "optimum"
            raise ChannelSearchLimit(
                f"pivot limit {max_pivots} reached; {quantity} is undetermined"
            )
        candidates = (
            (row.get(_RHS, _ZERO) / row[entering], basis[i], i)
            for i, row in enumerate(rows)
            if row.get(entering, _ZERO) > 0
        )
        # Both callers have a bounded objective, so a leaving row exists.
        _, _, leaving = min(candidates)
        divisor = rows[leaving][entering]
        pivot = {j: value / divisor for j, value in rows[leaving].items()}
        rows[leaving] = pivot
        for i, row in enumerate(rows):
            if i != leaving and entering in row:
                _subtract_multiple(row, row[entering], pivot)
        _subtract_multiple(objective, objective[entering], pivot)
        basis[leaving] = entering
        pivots += 1
    return pivots


def _primitive_integer_scale(values: list[Fraction]) -> list[int]:
    denominator = math.lcm(*(value.denominator for value in values))
    integers = [
        value.numerator * (denominator // value.denominator) for value in values
    ]
    common = math.gcd(*integers) or 1
    return [value // common for value in integers]


def _ticket_matrix(values: list[int], width: int) -> _IntegerMatrix:
    return tuple(tuple(values[i : i + width]) for i in range(0, len(values), width))


def find_channel_garbling(
    source: _Tickets, target: _Tickets, *, max_pivots: int | None = None
) -> ChannelGarblingSearch:
    """Decide exactly whether a rational row-stochastic G satisfies source @ G = target.

    Both inputs use the integer ticket convention of check_channel_garbling.
    Without a pivot budget, rational Phase I simplex with Bland's rule is
    complete in exact arithmetic. With a budget, ChannelSearchLimit reports
    an undetermined result if another pivot is needed.
    """
    if max_pivots is not None and (type(max_pivots) is not int or max_pivots < 0):
        raise BoundaryProbeError("max_pivots must be a nonnegative integer or None")
    source_rows, source_denominator, target_rows, target_denominator = (
        _comparison_channels(source, target)
    )
    signals, reports = len(source_rows[0]), len(target_rows[0])
    variables = signals * reports
    rows = _garbling_constraints(
        source_rows, source_denominator, target_rows, target_denominator
    )
    basis, objective, pivots = _garbling_phase_one(rows, variables, max_pivots)
    if objective.get(_RHS, _ZERO) == 0:
        solution = [_ZERO] * variables
        for basic, row in zip(basis, rows, strict=True):
            if basic < variables:
                solution[basic] = row.get(_RHS, _ZERO)
        witness = _ticket_matrix(_primitive_integer_scale(solution), reports)
        if not check_channel_garbling(source_rows, target_rows, witness).matches:
            raise ArithmeticError("constructed postprocessor failed exact verification")
        return ChannelGarblingSearch(True, witness, None, pivots)

    # Each artificial column began as e_i, so its reduced cost is 1 - dual_i.
    # The marginal duals price input/report outcomes. The omitted last report
    # has price zero. Translating each input's prices leaves the advantage
    # unchanged, since every input has the same mass under both experiments.
    prices: list[Fraction] = []
    for i in range(len(target_rows)):
        start = variables + signals + i * (reports - 1)
        row_prices = [
            _ONE - objective.get(start + k, _ZERO) for k in range(reports - 1)
        ]
        row_prices.append(_ZERO)
        lowest = min(row_prices)
        prices.extend(price - lowest for price in row_prices)
    separation = check_channel_separation(
        source_rows,
        target_rows,
        _ticket_matrix(_primitive_integer_scale(prices), reports),
    )
    if not separation.separates:
        raise ArithmeticError("constructed payoff table failed exact separation")
    return ChannelGarblingSearch(False, None, separation, pivots)


@dataclass(frozen=True)
class ChannelDeficiencyCheck:
    """Bounds on the optimal worst-input total variation distance from source to target."""

    row_distances: tuple[Fraction, ...]
    lower_bound: Fraction
    upper_bound: Fraction

    @property
    def is_optimal(self) -> bool:
        """The two independent witnesses establish the same exact optimum."""
        return self.lower_bound == self.upper_bound


@dataclass(frozen=True)
class ChannelDeficiency:
    """Minimum worst-input simulation error and the witnesses attaining both bounds."""

    distance: Fraction
    postprocessor: _IntegerMatrix
    payoffs: _IntegerMatrix
    pivots: int


def check_channel_deficiency(
    source: _Tickets, target: _Tickets, postprocessor: _Tickets, payoffs: _Tickets
) -> ChannelDeficiencyCheck:
    """Check a candidate postprocessor and payoff certificate using only finite sums."""
    simulation = check_channel_garbling(source, target, postprocessor)
    score = check_channel_separation(source, target, payoffs)
    row_distances = tuple(
        sum(
            abs(
                actual * simulation.target_denominator
                - desired * simulation.simulated_denominator
            )
            for actual, desired in zip(simulated, original, strict=True)
        )
        * Fraction(
            1, 2 * simulation.target_denominator * simulation.simulated_denominator
        )
        for simulated, original in zip(simulation.simulated_counts, target, strict=True)
    )
    # Maximal change in the payoff expectation at input i is at most TV_i
    # times the range of row i. Remove the checker's uniform-prior factor.
    oscillation = sum(max(row) - min(row) for row in score.payoffs)
    advantage = len(target) * (score.target_score - score.source_bound)
    lower = max(_ZERO, advantage / oscillation) if oscillation else _ZERO
    return ChannelDeficiencyCheck(row_distances, lower, max(row_distances))


_DEFICIENCY_SCHEMA = "fep-formal.channel-deficiency/v1"
_INTERVAL_SCHEMA = "fep-formal.channel-deficiency-interval/v1"
_MATRIX_KEYS = ("source", "target", "postprocessor", "payoffs")


def _decode_endpoint(record: dict[str, Any], key: str) -> Fraction:
    value = record[key]
    if not isinstance(value, dict) or set(value) != {"numerator", "denominator"}:
        raise BoundaryProbeError(f"{key} needs integer numerator and denominator")
    num, den = value["numerator"], value["denominator"]
    if type(num) is not int or type(den) is not int or den <= 0 or not 0 <= num <= den:
        raise BoundaryProbeError(
            f"{key} must be a rational in [0, 1] with positive denominator"
        )
    if math.gcd(num, den) != 1:
        raise BoundaryProbeError(
            f"{key} numerator and denominator must be in lowest terms"
        )
    return Fraction(num, den)


@dataclass(frozen=True)
class _DeficiencyWitnesses:
    """Matrices shared by the exact and interval archive formats."""

    source: _IntegerMatrix
    target: _IntegerMatrix
    postprocessor: _IntegerMatrix
    payoffs: _IntegerMatrix

    def _freeze_and_replay(self) -> ChannelDeficiencyCheck:
        for name in _MATRIX_KEYS:
            rows = tuple(tuple(row) for row in _integer_rows(getattr(self, name), name))
            if any(type(value) is not int for row in rows for value in row):
                raise BoundaryProbeError(f"{name} entries must be plain integers")
            object.__setattr__(self, name, rows)
        return check_channel_deficiency(
            self.source, self.target, self.postprocessor, self.payoffs
        )

    def _json(self, schema: str, **endpoints: Fraction) -> str:
        record = {
            "schema": schema,
            **{name: getattr(self, name) for name in _MATRIX_KEYS},
            **{
                name: {"numerator": x.numerator, "denominator": x.denominator}
                for name, x in endpoints.items()
            },
        }
        return json.dumps(record, indent=2) + "\n"


@dataclass(frozen=True)
class ChannelDeficiencyCertificate(_DeficiencyWitnesses):
    """An exact optimum with an attaining simulator and a matching payoff."""

    distance: Fraction

    def __post_init__(self) -> None:
        if type(self.distance) is not Fraction or not 0 <= self.distance <= 1:
            raise BoundaryProbeError("distance must be a Fraction in [0, 1]")
        check = self._freeze_and_replay()
        if not check.is_optimal or self.distance != check.upper_bound:
            raise BoundaryProbeError(
                f"claimed distance {self.distance} disagrees with certificate bounds "
                f"[{check.lower_bound}, {check.upper_bound}]"
            )

    @classmethod
    def from_json(cls, document: str | bytes) -> ChannelDeficiencyCertificate:
        """Parse an exact certificate and replay its witnesses without running the optimizer."""
        result = read_deficiency_certificate(document)
        if not isinstance(result, cls):
            raise BoundaryProbeError("expected an exact deficiency certificate")
        return result

    def to_json(self) -> str:
        """Encode the stable, standalone exact v1 archive."""
        return self._json(_DEFICIENCY_SCHEMA, distance=self.distance)


@dataclass(frozen=True)
class ChannelDeficiencyIntervalCertificate(_DeficiencyWitnesses):
    """A lower bound from a payoff and an attainable upper bound from a simulator."""

    lower_bound: Fraction
    upper_bound: Fraction

    def __post_init__(self) -> None:
        if (
            type(self.lower_bound) is not Fraction
            or type(self.upper_bound) is not Fraction
            or not 0 <= self.lower_bound <= self.upper_bound <= 1
        ):
            raise BoundaryProbeError(
                "interval endpoints must be ordered Fractions in [0, 1]"
            )
        check = self._freeze_and_replay()
        if (self.lower_bound, self.upper_bound) != (
            check.lower_bound,
            check.upper_bound,
        ):
            raise BoundaryProbeError(
                f"claimed interval disagrees with certificate bounds [{check.lower_bound}, {check.upper_bound}]"
            )

    @classmethod
    def from_json(cls, document: str | bytes) -> ChannelDeficiencyIntervalCertificate:
        """Parse an interval and recompute both endpoints from its two witnesses."""
        result = read_deficiency_certificate(document)
        if not isinstance(result, cls):
            raise BoundaryProbeError("expected an interval deficiency certificate")
        return result

    def to_json(self) -> str:
        return self._json(
            _INTERVAL_SCHEMA, lower_bound=self.lower_bound, upper_bound=self.upper_bound
        )


def read_deficiency_certificate(
    document: str | bytes,
) -> ChannelDeficiencyCertificate | ChannelDeficiencyIntervalCertificate:
    """Decode either v1 schema using strict JSON and verify its arithmetic."""
    from fep_formal.verification._jsonutil import load_strict_json

    text = document.decode("utf-8") if isinstance(document, bytes) else document
    record = load_strict_json(text)
    if not isinstance(record, dict) or record.get("schema") not in (
        _DEFICIENCY_SCHEMA,
        _INTERVAL_SCHEMA,
    ):
        raise BoundaryProbeError("unsupported deficiency certificate schema")
    exact = record["schema"] == _DEFICIENCY_SCHEMA
    endpoints = ("distance",) if exact else ("lower_bound", "upper_bound")
    if set(record) != {"schema", *_MATRIX_KEYS, *endpoints}:
        raise BoundaryProbeError("unexpected or missing deficiency certificate fields")
    matrices = (
        record["source"],
        record["target"],
        record["postprocessor"],
        record["payoffs"],
    )
    if exact:
        return ChannelDeficiencyCertificate(
            *matrices, _decode_endpoint(record, "distance")
        )
    return ChannelDeficiencyIntervalCertificate(
        *matrices,
        _decode_endpoint(record, "lower_bound"),
        _decode_endpoint(record, "upper_bound"),
    )


@dataclass(frozen=True)
class ChannelDeficiencyBounds(ChannelDeficiencyCheck):
    """Replayable bounds at the final or budget-limited simplex basis."""

    postprocessor: _IntegerMatrix
    payoffs: _IntegerMatrix
    pivots: int
    stopped_at_limit: bool


def channel_deficiency(
    source: _Tickets, target: _Tickets, *, max_pivots: int | None = None
) -> ChannelDeficiency:
    """Minimize max_i TV((source @ G)[i], target[i]) over stochastic maps G.

    The rational simplex maximizes the overlap guaranteed at every input.
    Both the computed simulator and a dual payoff certificate are replayed
    on the original channels before returning.
    """
    result = _deficiency_search(source, target, max_pivots, allow_partial=False)
    return ChannelDeficiency(
        result.upper_bound, result.postprocessor, result.payoffs, result.pivots
    )


def channel_deficiency_bounds(
    source: _Tickets, target: _Tickets, *, max_pivots: int | None = None
) -> ChannelDeficiencyBounds:
    """Return an independently verified interval even if a pivot budget expires."""
    return _deficiency_search(source, target, max_pivots, allow_partial=True)


def _deficiency_search(
    source: _Tickets, target: _Tickets, max_pivots: int | None, *, allow_partial: bool
) -> ChannelDeficiencyBounds:
    if max_pivots is not None and (type(max_pivots) is not int or max_pivots < 0):
        raise BoundaryProbeError("max_pivots must be a nonnegative integer or None")
    source_rows, ds, target_rows, dt = _comparison_channels(source, target)
    inputs, signals, reports = (
        len(source_rows),
        len(source_rows[0]),
        len(target_rows[0]),
    )
    # Variables G[j,k], overlap[i,k], and guaranteed overlap, in that order.
    overlap_start = signals * reports
    guarantee = overlap_start + inputs * reports
    slack_start = guarantee + 1
    rows: list[_SimplexRow] = []
    for j in range(signals):
        row = {j * reports + k: _ONE for k in range(reports)}
        row[_RHS] = _ONE
        rows.append(row)  # sum_k G[j,k] <= 1

    # Keep each family contiguous so its slack reduced costs give the dual
    # variables in input-major order. Every coefficient is exact.
    for i, observed in enumerate(source_rows):
        for k in range(reports):
            row = {overlap_start + i * reports + k: _ONE}
            for j, tickets in enumerate(observed):
                if tickets:
                    row[j * reports + k] = Fraction(-tickets, ds)
            rows.append(row)  # overlap[i,k] <= (S G)[i,k]
    for i, desired in enumerate(target_rows):
        for k, tickets in enumerate(desired):
            rows.append(
                {overlap_start + i * reports + k: _ONE, _RHS: Fraction(tickets, dt)}
            )
    for i in range(inputs):
        row = {overlap_start + i * reports + k: -_ONE for k in range(reports)}
        row[guarantee] = _ONE
        rows.append(row)  # guarantee <= sum_k overlap[i,k]

    basis = list(range(slack_start, slack_start + len(rows)))
    for row, slack in zip(rows, basis, strict=True):
        row[slack] = _ONE
    objective = {guarantee: -_ONE}
    stopped = False
    try:
        pivots = _minimize_tableau(rows, basis, objective, max_pivots)
    except ChannelSearchLimit:
        if not allow_partial or max_pivots is None:
            raise
        pivots = max_pivots
        stopped = True
    solution = [_ZERO] * overlap_start
    for basic, row in zip(basis, rows, strict=True):
        if basic < overlap_start:
            solution[basic] = row.get(_RHS, _ZERO)
    # Filling unused probability can only increase overlap. This completes
    # a stochastic upper witness even when the search exhausts its budget.
    for start in range(0, overlap_start, reports):
        solution[start + reports - 1] += _ONE - sum(solution[start : start + reports])
    witness = _ticket_matrix(_primitive_integer_scale(solution), reports)

    # Dual weights b[i,k] price the overlap <= S G constraints, d[i] the
    # guarantee constraints. The optimal guarantee is positive (uniform G
    # attains at least 1/reports), so complementary slackness gives sum d = 1.
    # H[i,k] = min(b[i,k], d[i]) is a bounded payoff witnessing the gap.
    b_start = slack_start + signals
    d_start = b_start + 2 * inputs * reports
    prices = [
        min(
            objective.get(b_start + i * reports + k, _ZERO),
            objective.get(d_start + i, _ZERO),
        )
        for i in range(inputs)
        for k in range(reports)
    ]
    if stopped:
        # At a nonoptimal basis the putative dual prices can be negative.
        # Any nonnegative payoff is admissible; score the actual decision
        # advantage below without assuming these prices are dual feasible.
        prices = [max(_ZERO, price) for price in prices]
    payoffs = _ticket_matrix(_primitive_integer_scale(prices), reports)
    check = check_channel_deficiency(source_rows, target_rows, witness, payoffs)
    distance = _ONE - objective.get(_RHS, _ZERO)
    if not stopped and (not check.is_optimal or check.upper_bound != distance):
        raise ArithmeticError(
            "constructed deficiency certificates failed exact verification"
        )
    return ChannelDeficiencyBounds(
        check.row_distances,
        check.lower_bound,
        check.upper_bound,
        witness,
        payoffs,
        pivots,
        stopped,
    )


def _input_float(value: float, label: str) -> float:
    """Preserve the distinction between an exact input zero and underflow."""
    try:
        number = float(value)
    except (ValueError, OverflowError) as exc:
        raise BoundaryProbeError(f"{label} exceeds the finite float range") from exc
    if not math.isfinite(number):
        raise BoundaryProbeError(f"{label} needs finite real numbers")
    if number == 0.0 and value != 0:
        raise BoundaryProbeError(f"nonzero {label} underflows to zero in binary64")
    return number


def _finite_vector(values: Sequence[float], label: str) -> tuple[float, ...]:
    if not isinstance(values, Sequence) or not values:
        raise BoundaryProbeError(
            f"{label} needs a nonempty sequence of finite real numbers"
        )
    converted: list[float] = []
    for value in values:
        if isinstance(value, bool) or not isinstance(value, Real):
            raise BoundaryProbeError(
                f"{label} needs finite real numbers, excluding bool"
            )
        converted.append(_input_float(value, label))
    return tuple(converted)


def _finite_law(values: Sequence[float], label: str) -> tuple[float, ...]:
    law = _finite_vector(values, label)
    # Subtract one before rounding. A float total can move either side
    # of the tolerance across its boundary or erase a small positive tail.
    total = sum(map(Fraction.from_float, law), Fraction(0))
    if any(mass < 0 for mass in law) or abs(total - 1) > Fraction(1, 10**12):
        raise BoundaryProbeError(f"{label} must be normalized and nonnegative")
    return law


def _law_potential(
    law: Sequence[float], potential: Sequence[float], label: str
) -> tuple[tuple[float, ...], tuple[float, ...]]:
    masses = _finite_law(law, label)
    values = _finite_vector(potential, "potential")
    if len(masses) != len(values):
        raise BoundaryProbeError("law and potential need equal nonempty supports")
    return masses, values


def _finite_float(value: Fraction | Decimal, label: str) -> float:
    try:
        result = float(value)
    except (ValueError, OverflowError) as exc:
        raise BoundaryProbeError(f"{label} exceeds the finite float range") from exc
    if not math.isfinite(result):
        raise BoundaryProbeError(f"{label} exceeds the finite float range")
    return result


def _decimal_fraction(value: Fraction) -> Decimal:
    return Decimal(value.numerator) / Decimal(value.denominator)


def _gibbs_context() -> Context:
    # Binary64 inputs span about 632 decimal orders when a subnormal mass
    # weights an extreme potential. Near-one logarithms also need the small
    # mass tail retained before cancellation. 700 digits cover both; 80 would
    # silently erase representable partition/KL values at those boundaries.
    return Context(
        prec=700,
        rounding=ROUND_HALF_EVEN,
        Emin=-999999,
        Emax=999999,
        traps=[InvalidOperation, DivisionByZero, Overflow],
    )


def _fraction_expectation(
    masses: Sequence[Fraction], values: Sequence[Fraction]
) -> Fraction:
    return sum(
        (mass * value for mass, value in zip(masses, values, strict=True)), Fraction(0)
    )


def finite_expectation(law: Sequence[float], potential: Sequence[float]) -> float:
    """Sum supplied binary-float masses times potentials, rounding only the result.

    Laws must sum to one within ``1e-12``; accepted masses are used literally.
    Exact rational accumulation preserves subnormal products and cancellation.
    An unrepresentable final result raises :class:`BoundaryProbeError`.
    """
    masses, values = _law_potential(law, potential, "law")
    return _finite_float(
        _fraction_expectation(
            tuple(map(Fraction.from_float, masses)),
            tuple(map(Fraction.from_float, values)),
        ),
        "finite expectation",
    )


def _log_tilt(
    reference: Sequence[Fraction], potential: Sequence[Fraction]
) -> tuple[Fraction, Decimal, tuple[Decimal | None, ...], tuple[float, ...]]:
    """Center before adding log masses; callers supply the Decimal context."""
    center = max(
        value for mass, value in zip(reference, potential, strict=True) if mass
    )
    weights = tuple(
        _decimal_fraction(mass).ln() + _decimal_fraction(value - center)
        if mass
        else None
        for mass, value in zip(reference, potential, strict=True)
    )
    weight_center = max(value for value in weights if value is not None)
    partition = sum(
        ((value - weight_center).exp() for value in weights if value is not None),
        Decimal(0),
    )
    centered_log_partition = weight_center + partition.ln()
    log_tilt = tuple(
        value - centered_log_partition if value is not None else None
        for value in weights
    )
    optimizer = tuple(
        float(value.exp()) if value is not None else 0.0 for value in log_tilt
    )
    return center, centered_log_partition, log_tilt, optimizer


def log_partition(reference: Sequence[float], potential: Sequence[float]) -> float:
    """Evaluate ``log(sum(q_i * exp(v_i)))`` stably on positive reference support.

    Accepted reference masses are used literally. Zero-reference potentials
    cannot determine the numerical center. The result is numerical, not proof.
    """
    masses, values = _law_potential(reference, potential, "reference")
    with localcontext(_gibbs_context()):
        center, centered, _, _ = _log_tilt(
            tuple(map(Fraction.from_float, masses)),
            tuple(map(Fraction.from_float, values)),
        )
        return _finite_float(_decimal_fraction(center) + centered, "log partition")


def exponential_tilt(
    reference: Sequence[float], potential: Sequence[float]
) -> tuple[float, ...]:
    """Return normalized Gibbs weights, with true zero reference atoms preserved.

    A positive mathematical weight can round to zero. Use
    :func:`gibbs_duality_diagnostics` to distinguish that underflow from a true
    support boundary; KL against the rounded weights can be misleading.
    """
    masses, values = _law_potential(reference, potential, "reference")
    with localcontext(_gibbs_context()):
        return _log_tilt(
            tuple(map(Fraction.from_float, masses)),
            tuple(map(Fraction.from_float, values)),
        )[3]


def gibbs_duality_diagnostics(
    candidate: Sequence[float],
    reference: Sequence[float],
    potential: Sequence[float],
) -> dict[str, Any]:
    """Compare finite Gibbs duality quantities with explicit numerical boundaries.

    Accepted candidate/reference laws are normalized by their exact binary
    rational mass sums. Original sums and residuals are reported. The gap is
    evaluated with centered 700-digit arithmetic; its KL comparison uses analytic
    log weights, never the underflow-truncated optimizer. True support failure
    uses JSON-safe infinity strings and leaves identity comparisons unset.
    Finite outputs outside binary64 range raise :class:`BoundaryProbeError`.
    Neither the residual nor its roundoff allowance certifies a Lean theorem.
    """
    reference_values, values = _law_potential(reference, potential, "reference")
    candidate_values = _finite_law(candidate, "candidate")
    if len(candidate_values) != len(reference_values):
        raise BoundaryProbeError("candidate and reference need equal nonempty supports")
    p_raw = tuple(map(Fraction.from_float, candidate_values))
    q_raw = tuple(map(Fraction.from_float, reference_values))
    p_sum, q_sum = sum(p_raw), sum(q_raw)
    p = tuple(mass / p_sum for mass in p_raw)
    q = tuple(mass / q_sum for mass in q_raw)
    v = tuple(map(Fraction.from_float, values))
    zeros = [index for index, mass in enumerate(q) if not mass]
    outside = [index for index in zeros if p[index]]
    sums = {"candidate": p_sum, "reference": q_sum}
    with localcontext(_gibbs_context()):
        center, centered_partition, log_tilt, optimizer = _log_tilt(q, v)
        expectation = _fraction_expectation(p, v)
        centered_expectation = _fraction_expectation(
            p, tuple(value - center for value in v)
        )
        report: dict[str, Any] = {
            "evidence_boundary": "Numerical non-proof diagnostics; no native or scientific acceptance.",
            "input_mass_sums": {name: float(mass) for name, mass in sums.items()},
            "input_mass_residuals": {
                name: float(mass - 1) for name, mass in sums.items()
            },
            "normalization_convention": (
                "Diagnostics normalize accepted candidate/reference masses by their exact "
                "binary rational sums; scalar helpers use supplied masses literally."
            ),
            "reference_zero_indices": zeros,
            "candidate_outside_reference_indices": outside,
            "tilt_underflow_indices": [
                index for index, mass in enumerate(q) if mass and optimizer[index] == 0
            ],
            "optimizer": list(optimizer),
            "log_partition": _finite_float(
                _decimal_fraction(center) + centered_partition, "log partition"
            ),
            "expected_potential": _finite_float(expectation, "expected potential"),
            "centered_log_partition": _finite_float(
                centered_partition, "centered log partition"
            ),
            "centered_expected_potential": _finite_float(
                centered_expectation, "centered expected potential"
            ),
        }
        if outside:
            report.update(
                kl_candidate_reference="infinity",
                dv_objective="-infinity",
                duality_gap="infinity",
                kl_candidate_log_tilt="infinity",
                identity_residual=None,
                roundoff_allowance=None,
                identity_within_roundoff=None,
            )
            return report
        kl = Decimal(0)
        kl_tilt = Decimal(0)
        for index, mass in enumerate(p):
            if mass:
                weight = _decimal_fraction(mass)
                log_mass = weight.ln()
                kl += weight * (log_mass - _decimal_fraction(q[index]).ln())
                log_optimizer = log_tilt[index]
                assert log_optimizer is not None  # positive p has positive q above
                kl_tilt += weight * (log_mass - log_optimizer)
        gap = centered_partition - _decimal_fraction(centered_expectation) + kl
        residual = gap - kl_tilt
        report.update(
            kl_candidate_reference=_finite_float(kl, "candidate/reference KL"),
            dv_objective=_finite_float(
                _decimal_fraction(expectation) - kl, "DV objective"
            ),
            duality_gap=_finite_float(gap, "duality gap"),
            kl_candidate_log_tilt=_finite_float(kl_tilt, "candidate/log-tilt KL"),
            identity_residual=_finite_float(residual, "identity residual"),
        )
        allowance = 8 * math.fsum(
            math.ulp(report[key])
            for key in (
                "centered_log_partition",
                "centered_expected_potential",
                "kl_candidate_reference",
                "duality_gap",
                "kl_candidate_log_tilt",
            )
        )
        report.update(
            roundoff_allowance=allowance,
            identity_within_roundoff=abs(report["identity_residual"]) <= allowance,
        )
        return report


def bernoulli_fisher(parameter: float) -> float:
    """Evaluate the regular interior Bernoulli Fisher weight; reject singular endpoints."""
    if not math.isfinite(parameter) or not 0 < parameter < 1:
        raise BoundaryProbeError("Bernoulli Fisher needs 0 < p < 1")
    information = 1 / (parameter * (1 - parameter))
    if not math.isfinite(information):
        raise BoundaryProbeError(
            "interior Bernoulli Fisher exceeds the representable float range"
        )
    return information


def _law_pair(
    p: Sequence[float], q: Sequence[float]
) -> tuple[tuple[float, ...], tuple[float, ...]]:
    if not p or len(p) != len(q):
        raise BoundaryProbeError("law comparison needs equal nonempty supports")
    return _finite_law(p, "numeric law"), _finite_law(q, "numeric law")


def _scaled_kl_term(source: float, reference: float) -> float:
    """Return 2**512 times the nonnegative, totalized KL integrand."""
    if source == reference or reference == 0:
        return 0.0
    # This exact rescaling keeps tiny terms normal until the final sum.
    base = math.ldexp(reference, 512)
    if source == 0:
        return base
    mass = math.ldexp(source, 512)
    delta = mass - base
    t = delta / (mass + base)
    if abs(t) < 0.25:
        # log(mass/base) = 2(t + t³/3 + ...). Combining its first term
        # with -delta analytically leaves delta*t, quadratic near equality.
        result = delta * t
        power = 2 * mass * t
        square = t * t
        denominator = 3
        while True:
            power *= square
            updated = result + power / denominator
            if result == updated:
                return result
            result = updated
            denominator += 2
    ratio = mass / base
    logarithm = (
        math.log(ratio) if 0 < ratio < math.inf else math.log(mass) - math.log(base)
    )
    return math.fsum((mass * logarithm, -mass, base))


def finite_kl_totalized(p: Sequence[float], q: Sequence[float]) -> float:
    """Sum q*klFun(p/q) on positive reference atoms, using supplied masses."""
    p, q = _law_pair(p, q)
    scaled = math.fsum(_scaled_kl_term(a, b) for a, b in zip(p, q, strict=True))
    return math.ldexp(scaled, -512)


def extended_kl(p: Sequence[float], q: Sequence[float]) -> float:
    """Conventional extended-real discrete KL with its support-failure boundary."""
    p, q = _law_pair(p, q)
    if any(a > 0 and b == 0 for a, b in zip(p, q, strict=True)):
        return math.inf
    scaled = math.fsum(_scaled_kl_term(a, b) for a, b in zip(p, q, strict=True))
    # Accepted float laws can have unequal exact totals. Keep the signed
    # correction, including mass on atoms where only the reference is positive.
    correction = math.fsum(
        math.ldexp(value, 512) for a, b in zip(p, q, strict=True) for value in (a, -b)
    )
    result = scaled + correction
    if abs(result) < 0.125 * scaled:
        # The tolerated mass difference almost cancels the divergence. Use
        # the original signed definition with enough digits across binary64.
        with localcontext(_gibbs_context()):
            exact = Decimal(0)
            for a, b in zip(p, q, strict=True):
                if a and a != b:
                    mass = Decimal.from_float(float(a))
                    exact += mass * (mass / Decimal.from_float(float(b))).ln()
            return float(exact)
    return math.ldexp(result, -512)


def _channel_information_decimal(
    active: Sequence[tuple[float, tuple[float, ...]]],
) -> float:
    """Retain positive marginal support and resolve near-zero cancellation."""
    with localcontext(_gibbs_context()):
        prior = tuple(Decimal.from_float(mass) for mass, _ in active)
        prior_total = sum(prior)
        rows = []
        for _, row in active:
            source = tuple(map(Decimal.from_float, row))
            row_total = sum(source)
            rows.append(tuple(value / row_total for value in source))
        weighted = [
            tuple((mass / prior_total) * value for value in row)
            for mass, row in zip(prior, rows, strict=True)
        ]
        marginal = tuple(map(sum, zip(*weighted, strict=True)))
        return float(
            sum(
                joint * (conditional / report).ln()
                for row, joints in zip(rows, weighted, strict=True)
                for conditional, joint, report in zip(
                    row, joints, marginal, strict=True
                )
                if joint
            )
        )


def finite_channel_information(
    prior: Sequence[float], channel: Sequence[Sequence[float]]
) -> float:
    """Return input-report mutual information in nats for a finite channel.

    Each row corresponds to one ordered input and gives a law over the same
    ordered reports. The prior and all rows, including zero-prior rows, must
    be finite nonnegative laws summing to one within 1e-12. Accepted laws are
    normalized before mixing. A zero-prior row contributes no divergence.
    """
    prior_law = _finite_law(prior, "prior")
    if not isinstance(channel, Sequence) or len(channel) != len(prior_law):
        raise BoundaryProbeError("channel needs one row per prior state")
    rows = tuple(_finite_law(row, "channel row") for row in channel)
    if any(len(row) != len(rows[0]) for row in rows):
        raise BoundaryProbeError("all channel rows must have the same width")

    active = tuple(
        (mass, row) for mass, row in zip(prior_law, rows, strict=True) if mass
    )
    if all(row == active[0][1] for _, row in active):
        return 0.0

    prior_total = math.fsum(mass for mass, _ in active)
    normalized = []
    for mass, row in active:
        row_total = math.fsum(row)
        normalized.append(
            (mass / prior_total, tuple(value / row_total for value in row))
        )
    marginal = tuple(
        math.fsum(
            mass * value for (mass, _), value in zip(normalized, column, strict=True)
        )
        for column in zip(*(row for _, row in normalized), strict=True)
    )
    if any(
        value > 0 and report < float_info.min
        for _, row in normalized
        for value, report in zip(row, marginal, strict=True)
    ):
        return _channel_information_decimal(active)

    # Normalized rows and the marginal have equal mass mathematically.
    # Omitting the rounded mass difference keeps weak information quadratic.
    scaled = math.fsum(
        mass * _scaled_kl_term(value, report)
        for mass, row in normalized
        for value, report in zip(row, marginal, strict=True)
    )
    information = math.ldexp(scaled, -512)
    if information <= 8 * math.ulp(1.0):
        return _channel_information_decimal(active)
    return information


# Exact one-step state-resolution experiments. Keep the arithmetic
# independent of the producer's within-cell KL formula. Live file custody
# and Lean code generation belong to the optional checkout tools.
_RESOLUTION_CASES = frozenset(
    {
        "partition-posterior",
        "partition-mismatch",
        "partition-predictive",
        "overlap-blind",
        "overlap-revealing",
        "overlap-asymmetric",
        "null-cell",
        "revealing-optimum",
    }
)
_RESOLUTION_CONVENTION = {
    "cost": "minimize",
    "units": "nats",
    "difference": "coarse-minus-fine",
    "future_steps": 1,
    "policy_mass": "1",
    "channel_axes": ["state", "report"],
    "grouping_axes": ["state", "cell"],
    "lift": "predictive-bayes-reverse",
    "certificate": "log(ratio)/denominator",
}


class _InformationLog(NamedTuple):
    """An unexpanded log likelihood ratio on a positive state-report atom."""

    state: Fraction
    conditional: Fraction
    report: Fraction


# A linear combination of logs. Replay compares whole-experiment costs
# independently of the producer's conditional divergences within cells.
_Base = TypeVar("_Base", bound=Fraction | _InformationLog)
_RationalLogTerms = tuple[tuple[Fraction, Fraction], ...]
_LogTerms = tuple[tuple[Fraction, Fraction | _InformationLog], ...]
_RationalLaw = tuple[Fraction, ...]
_RationalKernel = tuple[_RationalLaw, ...]


def _exact_require(condition: bool, message: str) -> None:
    if not condition:
        raise BoundaryProbeError(message)


def _exact_keys(obj: object, fields: Collection[str], where: str) -> None:
    _exact_require(
        isinstance(obj, dict) and obj.keys() == set(fields),
        f"unexpected fields in {where}",
    )


def _exact_mass(text: str, *, limit: int = 16) -> Fraction:
    _exact_require(
        isinstance(text, str) and len(text) <= limit,
        "expected a bounded rational string",
    )
    _exact_require(bool(re.fullmatch(r"[0-9]+(?:/[1-9][0-9]*)?", text)), "bad rational")
    try:
        value = Fraction(text)
    except ValueError as exc:
        raise BoundaryProbeError("rational exceeds the integer digit limit") from exc
    _exact_require(str(value) == text, "unreduced rational")
    return value


def _exact_law(values: object, *, joint: bool = False) -> _RationalLaw:
    if not isinstance(values, list) or not 1 <= len(values) <= 16:
        raise BoundaryProbeError("invalid alphabet size")
    row = tuple(_exact_mass(value) for value in values)
    mass = sum(row)
    _exact_require(0 < mass <= 1 if joint else mass == 1, "invalid total mass")
    return row


def _exact_channel(values: object, rows: int, cols: int) -> _RationalKernel:
    if not isinstance(values, list) or len(values) != rows:
        raise BoundaryProbeError("wrong number of state rows")
    table = tuple(map(_exact_law, values))
    _exact_require(
        all(len(row) == cols for row in table), "incompatible matrix columns"
    )
    return table


def _negate_terms(
    terms: tuple[tuple[Fraction, _Base], ...],
) -> tuple[tuple[Fraction, _Base], ...]:
    return tuple((-w, y) for w, y in terms)


def _cross_terms(law: _RationalLaw, reference: _RationalLaw) -> _RationalLogTerms:
    terms = tuple((-w, p) for w, p in zip(law, reference, strict=True) if w)
    _exact_require(all(p for _, p in terms), "positive mass outside reference support")
    return terms


def _kl_terms(law: _RationalLaw, reference: _RationalLaw) -> _RationalLogTerms:
    return _cross_terms(law, reference) + _negate_terms(_cross_terms(law, law))


def _exact_push(law: _RationalLaw, channel: _RationalKernel) -> _RationalLaw:
    return tuple(
        sum((w * p for w, p in zip(law, column, strict=True)), Fraction(0))
        for column in zip(*channel, strict=True)
    )


def _information_terms(law: _RationalLaw, channel: _RationalKernel) -> _LogTerms:
    """Keep the factors of log((w * p) / (w * report)) until costs are combined."""
    reports = _exact_push(law, channel)
    return tuple(
        (w * p, _InformationLog(w, p, report))
        for w, row in zip(law, channel, strict=True)
        for p, report in zip(row, reports, strict=True)
        if w and p
    )


def _cost_terms(
    j: _RationalLaw,
    q: _RationalLaw,
    r: _RationalLaw,
    a: _RationalKernel,
    u: _RationalLaw,
    c: _RationalLaw,
) -> dict[str, _LogTerms]:
    # Posterior KL plus surprisal, then pragmatic cost minus information.
    e = sum(j, Fraction(0))
    posterior = tuple(x / e for x in j)
    past = _kl_terms(q, posterior) + ((Fraction(-1), e),)

    def future(w: _RationalLaw) -> _LogTerms:
        return _cross_terms(_exact_push(w, a), c) + _negate_terms(
            _information_terms(w, a)
        )

    return {"VFE": past, "EFE": future(r), "GFE": past + _kl_terms(u, r) + future(u)}


def _log_weights(terms: _LogTerms) -> Iterator[dict[Fraction, Fraction]]:
    """Collect equal bases across the whole certificate before clearing fractions."""
    # Use one expansion throughout each pass, including both sides of a
    # difference. This bounds the search to three passes for any channel.
    for form in ("entropy", "ratio", "joint"):
        weights: dict[Fraction, Fraction] = {}
        has_information = False
        for weight, base in terms:
            if isinstance(base, _InformationLog):
                has_information = True
                state, p, report = base
                # The entropy form collects w*p*log(p) and -report*log(report).
                # Ratios can cancel within a row. The original joint form can
                # also cancel equal masses across states of different weights.
                if form == "ratio":
                    p, report = p / report, _ONE
                elif form == "joint":
                    p, report = state * p, state * report
                weights[report] = weights.get(report, _ZERO) - weight
                base = p
            weights[base] = weights.get(base, _ZERO) + weight
        yield {base: w for base, w in weights.items() if w and base != 1}
        if not has_information:
            break


def _certificate_ratio(cert: dict[str, Any]) -> Fraction:
    """A whole product may be much longer than any one input probability."""
    return _exact_mass(cert["ratio"], limit=7400)


def _check_log_product(terms: _LogTerms, cert: dict[str, Any], field: str) -> None:
    """Choose a bounded expansion before raising any base to a power."""
    _exact_keys(cert, ("ratio", "denominator"), field)
    d = cert["denominator"]
    _exact_require(
        type(d) is int and 1 <= d <= 1_000_000, f"{field}: invalid denominator"
    )
    x = _certificate_ratio(cert)
    _exact_require(x > 0, f"{field}: nonpositive product")
    # Include the claimed value in every cancellation. A small information
    # product alone need not give the smallest product for the complete cost.
    best: dict[Fraction, int] | None = None
    budget = 100_000
    exceeded = "exponent"
    for weights in _log_weights(terms + ((Fraction(-1, d), x),)):
        scale = 1
        for w in weights.values():
            scale = math.lcm(scale, w.denominator)
            if scale > 10_000_000:
                break
        else:
            exceeded = "product"
            powers = {base: int(scale * w) for base, w in weights.items()}
            cost = sum(
                abs(exponent)
                * max(base.numerator.bit_length(), base.denominator.bit_length())
                for base, exponent in powers.items()
            )
            if cost <= budget:
                best, budget = powers, cost
                if not cost:
                    break
    if best is None:
        raise BoundaryProbeError(f"{field}: {exceeded} budget exceeded")
    product = Fraction(1)
    for base, exponent in best.items():
        product *= base**exponent
    _exact_require(product == 1, f"{field}: exact product mismatch")


def _check_posterior_gain(
    prior: _RationalLaw, channel: _RationalKernel, gain: dict[str, Any]
) -> None:
    _exact_keys(gain, ("reports", "mean_kl"), "posterior gain")
    reports = []
    for col, mass in zip(
        zip(*channel, strict=True), _exact_push(prior, channel), strict=True
    ):
        posterior = (
            [str(x * y / mass) for x, y in zip(prior, col, strict=True)]
            if mass
            else None
        )
        reports.append({"mass": str(mass), "posterior": posterior})
    _exact_require(
        reports == gain["reports"],
        "incorrect posterior or impossible-report convention",
    )
    _check_log_product(
        _information_terms(prior, channel), gain["mean_kl"], "mutual information"
    )


class _ResolutionExperiment(NamedTuple):
    joint: _RationalLaw
    recognition: _RationalLaw
    prediction: _RationalLaw
    sensor: _RationalKernel
    candidate: _RationalLaw
    preference: _RationalLaw
    grouping: _RationalKernel
    expansion: _RationalKernel


def _resolution_inputs(case: dict[str, Any]) -> _ResolutionExperiment:
    """Validate axes and probabilities and reconstruct the Bayesian lift."""
    _exact_keys(case, ("inputs", "costs", "posterior_gain"), "example")
    x = case["inputs"]
    _exact_keys(
        x,
        (
            "joint",
            "recognition",
            "prediction",
            "channel",
            "candidate",
            "preference",
            "grouping",
        ),
        "inputs",
    )
    j = _exact_law(x["joint"], joint=True)
    q, r, b, c = (
        _exact_law(x[name])
        for name in ("recognition", "prediction", "candidate", "preference")
    )
    _exact_require(len(j) == len(q) == len(r), "state alphabet mismatch")
    _exact_require(all(c), "preferences must be positive")
    a = _exact_channel(x["channel"], len(r), len(c))
    group = _exact_channel(x["grouping"], len(r), len(b))
    t = _exact_push(r, group)
    _exact_require(
        all(not mass or base for mass, base in zip(b, t, strict=True)),
        "positive mass outside reference support",
    )
    reverse = tuple(
        tuple(w * row[z] / p for w, row in zip(r, group, strict=True)) if p else r
        for z, p in enumerate(t)
    )
    return _ResolutionExperiment(j, q, r, a, b, c, group, reverse)


def _replay_case(case: dict[str, Any]) -> dict[str, Any]:
    """Score both experiments in isolation and compare every certificate."""
    return _score_experiment(case, _resolution_inputs(case))


def _score_experiment(
    case: dict[str, Any], model: _ResolutionExperiment
) -> dict[str, Any]:
    j, q, r, a, b, c, group, reverse = model
    t = _exact_push(r, group)
    pooled = tuple(_exact_push(row, a) for row in reverse)
    u = _exact_push(b, reverse)
    _exact_require(_exact_push(t, reverse) == r, "prediction failed to round-trip")
    _exact_require(
        _exact_push(t, pooled) == _exact_push(r, a)
        and _exact_push(b, pooled) == _exact_push(u, a),
        "report drift",
    )
    fine = _cost_terms(j, q, r, a, u, c)
    coarse = _cost_terms(_exact_push(j, group), _exact_push(q, group), t, pooled, b, c)
    changes = {k: coarse[k] + _negate_terms(fine[k]) for k in fine}
    # Components by data-processing differences, independently of the
    # producer's within-cell posterior and likelihood ratios.
    components = {
        "observed_kl": _negate_terms(changes["VFE"]),
        "predictive_information": _information_terms(r, a)
        + _negate_terms(_information_terms(t, pooled)),
        "candidate_information": _information_terms(u, a)
        + _negate_terms(_information_terms(b, pooled)),
        "state_kl_loss": _kl_terms(b, t) + _negate_terms(_kl_terms(u, r)),
    }
    expected = {
        "fine": fine,
        "coarse": coarse,
        "components": components,
        "coarse_minus_fine": changes,
    }
    costs = case["costs"]
    _exact_keys(costs, expected, "costs")
    for block, entries in expected.items():
        _exact_keys(costs[block], entries, block)
        for label, value in entries.items():
            _check_log_product(value, costs[block][label], block + "." + label)
    _check_posterior_gain(r, a, case["posterior_gain"])
    evidence = sum(j, Fraction(0))
    posterior = tuple(w / evidence for w in j)

    def occupied(rows: _RationalKernel) -> list[list[str] | None]:
        # A zero-mass cell has no distinguished conditional distribution.
        return [
            list(map(str, row)) if mass else None
            for row, mass in zip(rows, t, strict=True)
        ]

    return {
        **case,
        "derived": {
            "evidence": str(evidence),
            "posterior": list(map(str, posterior)),
            "coarse_posterior": list(map(str, _exact_push(posterior, group))),
            "coarse_recognition": list(map(str, _exact_push(q, group))),
            "coarse_prediction": list(map(str, t)),
            "bayes_reverse": occupied(reverse),
            "coarse_sensor": occupied(pooled),
            "fine_candidate": list(map(str, u)),
            "predicted_reports": list(map(str, _exact_push(r, a))),
            "candidate_reports": list(map(str, _exact_push(u, a))),
        },
    }


def _check_controlled_inputs(cases: dict[str, _ResolutionExperiment]) -> None:
    """Pin the roles and ordering used in the worked examples.

    Exact products alone cannot distinguish a permutation, a different
    matched posterior, or two states silently merged in a null-cell test.
    These conditions belong to the named series, never to general replay.
    """
    left, right = (_ONE, _ZERO), (_ZERO, _ONE)
    identity = (left, right)
    half, third, quarter = Fraction(1, 2), Fraction(1, 3), Fraction(1, 4)
    fair = (half, half)

    mismatch = cases["partition-mismatch"]
    posterior = cases["partition-posterior"]
    predictive = cases["partition-predictive"]
    _exact_require(
        mismatch._replace(recognition=posterior.recognition) == posterior,
        "uncontrolled partition comparison",
    )
    _exact_require(
        mismatch.recognition[0] == _ONE,
        "partition-mismatch must recognize the first state with certainty",
    )
    evidence = sum(posterior.joint, Fraction(0))
    _exact_require(
        posterior.recognition == tuple(w / evidence for w in posterior.joint),
        "partition-posterior requires exact recognition",
    )
    _exact_require(
        evidence == half
        and posterior.recognition == posterior.prediction == (quarter, quarter, half)
        and posterior.grouping == (left, left, right)
        and posterior.sensor == (left, right, fair)
        and posterior.preference == (third, 1 - third)
        and posterior.candidate == (quarter, 1 - quarter),
        "partition must merge the first two deterministic states in report order",
    )
    forecast = _exact_push(posterior.prediction, posterior.grouping)
    _exact_require(
        predictive == posterior._replace(candidate=forecast)
        and posterior.candidate != forecast,
        "partition-predictive must change only the trial to the cell forecast",
    )

    blind = cases["overlap-blind"]
    revealing = cases["overlap-revealing"]
    _exact_require(
        revealing == blind._replace(sensor=revealing.sensor),
        "uncontrolled overlap comparison",
    )
    _exact_require(
        blind.joint == (quarter, quarter)
        and blind.recognition == blind.prediction == blind.preference == fair
        and blind.grouping == (fair, fair)
        and _ONE in blind.candidate,
        "overlap controls need a fair posterior, fair cells and a point trial",
    )
    _exact_require(
        blind.sensor == (fair, fair) and revealing.sensor == identity,
        "expected a blind sensor and a revealing sensor",
    )

    # The asymmetric comparison changes the recognition law, grouping,
    # sensor and preferences. Its second state alone straddles the cells.
    asymmetric = cases["overlap-asymmetric"]
    _exact_require(
        asymmetric.grouping == (left, fair, right),
        "overlap-asymmetric needs overlapping cells, smaller first",
    )
    _exact_require(
        asymmetric.joint == posterior.joint
        and asymmetric.prediction == posterior.prediction
        and asymmetric.candidate == posterior.candidate
        and asymmetric.recognition == (half, _ZERO, half),
        "asymmetric posterior or fixed trial changed",
    )
    _exact_require(
        asymmetric.preference == (half, third, half - third)
        and asymmetric.sensor
        == ((half, half, _ZERO), (_ZERO, _ONE, _ZERO), (_ZERO, third, 1 - third)),
        "asymmetric report order or probabilities changed",
    )
    empty = cases["null-cell"]
    _exact_require(
        empty.grouping == empty.sensor == identity
        and empty.candidate == empty.prediction == left
        and empty.preference == fair,
        "null-cell needs an empty cell and an impossible report at index 1",
    )
    _exact_require(
        empty.joint == (_ZERO, third) and empty.recognition == right,
        "null-cell must observe only the state absent from the forecast",
    )
    optimum = cases["revealing-optimum"]
    _exact_require(
        optimum.joint == blind.joint and optimum.recognition == fair,
        "revealing-optimum must start at the fair posterior",
    )


def _compare_cases(
    examples: dict[str, Any],
    inputs: dict[str, _ResolutionExperiment] | None = None,
) -> dict[str, Any]:
    """Cross-case invariants and exact counterexamples used in the guide."""
    if inputs is None:
        inputs = {name: _resolution_inputs(case) for name, case in examples.items()}
    _check_controlled_inputs(inputs)
    negative, positive = (
        examples[k] for k in ("partition-mismatch", "partition-posterior")
    )
    for case, sign in ((negative, -1), (positive, 1)):
        changes = case["costs"]["coarse_minus_fine"]
        _exact_require(
            sign * (_certificate_ratio(changes["GFE"]) - 1) > 0,
            "GFE reversal missing",
        )
        _exact_require(_certificate_ratio(changes["EFE"]) > 1, "EFE increase missing")
    blind, perfect = (examples[k] for k in ("overlap-blind", "overlap-revealing"))
    _exact_require(
        [r["mass"] for r in blind["posterior_gain"]["reports"]]
        == [r["mass"] for r in perfect["posterior_gain"]["reports"]],
        "unmatched report laws",
    )
    for case, bits in ((blind, 0), (perfect, 1)):
        _check_log_product(
            ((Fraction(bits), Fraction(2)),),
            case["posterior_gain"]["mean_kl"],
            "bit experiment",
        )
        _check_log_product(
            ((Fraction(1), Fraction(2)),),
            case["costs"]["components"]["state_kl_loss"],
            "cell loss",
        )
    case = examples["revealing-optimum"]
    optimum = inputs["revealing-optimum"]
    identity = ((_ONE, _ZERO), (_ZERO, _ONE))
    _exact_require(
        optimum.sensor == optimum.grouping == identity,
        "expected perfect sensor",
    )
    a, r, c = optimum.candidate, optimum.prediction, optimum.preference
    _exact_require(
        r[0] == r[1] and a[0] < a[1],
        "revealing-optimum must shift a fair forecast toward the second state",
    )
    # With a perfect sensor the fixed point is proportional to sqrt(r_i c_i).
    # Check by squaring ratios over strictly positive atoms, without square roots.
    _exact_require(
        all(a)
        and all(r)
        and all(c)
        and len({x * x / (y * z) for x, y, z in zip(a, r, c, strict=True)}) == 1,
        "candidate is not a fixed point",
    )
    fine = case["costs"]["fine"]
    improvement = tuple(
        (Fraction(sign, fine[key]["denominator"]), _certificate_ratio(fine[key]))
        for key, sign in (("VFE", 1), ("EFE", 1), ("GFE", -1))
    )
    _check_log_product(
        improvement, {"ratio": "9/8", "denominator": 1}, "optimum improvement"
    )
    # A two-policy extension. Identical future problems cancel from the odds.
    # Verify the proposed exp(-past) ratios via rational products first.
    masses = {}
    factors = {"fine": Fraction(1, 4), "coarse": Fraction(1, 2)}
    for level, factor in factors.items():
        terms: list[tuple[Fraction, Fraction]] = []
        for case, sign in ((positive, 1), (negative, -1)):
            v = case["costs"][level]["VFE"]
            terms.append((Fraction(sign, v["denominator"]), _certificate_ratio(v)))
        _check_log_product(
            tuple(terms),
            {"ratio": str(factor), "denominator": 1},
            f"{level} policy odds",
        )
        odds = Fraction(3) * factor
        masses[level] = str(odds / (1 + odds))
    return {
        "trial": "partition-mismatch",
        "alternative": "partition-posterior",
        "habit_mass": "3/4",
        "odds_multipliers": {key: str(x) for key, x in factors.items()},
        "optimal_trial_mass": masses,
        "theorem": "FEP.GeneralizedInference.common_future_minimum",
    }


def _resolution_examples(
    convention: object, examples: dict[str, Any]
) -> dict[str, Any]:
    """Recompute all fixed experiments from the exchange, without a sibling checkout."""
    _exact_require(
        isinstance(convention, dict)
        and convention == _RESOLUTION_CONVENTION
        and type(convention["future_steps"]) is int,
        "unsupported resolution convention",
    )
    _exact_keys(examples, _RESOLUTION_CASES, "resolution examples")
    inputs = {name: _resolution_inputs(case) for name, case in examples.items()}
    checked = {
        name: _score_experiment(case, inputs[name])
        for name, case in sorted(examples.items())
    }
    return {
        "convention": convention,
        "cases": checked,
        "verified_products": sum(
            1 + sum(len(block) for block in case["costs"].values())
            for case in checked.values()
        ),
        "joint_policy": _compare_cases(examples, inputs),
        "scope": (
            "Exact arithmetic for one policy and one future step per record. "
            "Null rows have no distinguished posterior. The two-policy comparison "
            "adds a habit supplied by FEP_Formal. No native compiler or live source check runs."
        ),
    }


def evaluate_boundary_probes() -> list[dict[str, Any]]:
    """Expose four finite diagnostic examples without claiming native verification."""
    extended_boundary = extended_kl((1.0, 0.0), (0.0, 1.0))
    law = [1 / 3, 1 / 3, 1 / 3]
    tangent = [1, -1, 0]
    return [
        {
            "id": "bernoulli-interior",
            "parameters": [0.5, 0.25, 0.01],
            "fisher": [bernoulli_fisher(p) for p in (0.5, 0.25, 0.01)],
            "boundary": "p=0 and p=1 rejected; no regular Fisher endpoint is inferred",
            "reading_anchor": "fep_fep038.FEP038.fep038_fisherMetric",
        },
        {
            "id": "kl-support-boundary",
            "source": [1.0, 0.0],
            "reference": [0.0, 1.0],
            "totalized_finite_kl": finite_kl_totalized((1.0, 0.0), (0.0, 1.0)),
            "extended_discrete_kl": "infinity"
            if math.isinf(extended_boundary)
            else extended_boundary,
            "interpretation": "Finite totalized KL cannot be substituted for native KL at disjoint support.",
            "reading_anchor": "FEP.FiniteInformation.finiteKL_disjoint_pointMass_totalized",
        },
        {
            "id": "fisher-chart-degeneracy",
            "law": law,
            "redundant_logit_information": [
                [2 / 9 if i == j else -1 / 9 for j in range(3)] for i in range(3)
            ],
            "logit_null_direction": [1, 1, 1],
            "simplex_tangent": tangent,
            "law_coordinate_tangent_norm_squared": sum(
                v * v / p for v, p in zip(tangent, law, strict=True)
            ),
            "interpretation": (
                "The redundant common-logit offset is null; the law-coordinate "
                "metric sum(v_i^2/p_i) is positive on this nonzero mass-zero tangent. "
                "These are different coordinate representations of the same family."
            ),
            "reading_anchor": "src/fep_formal/formal/geometric_optimization.lean",
        },
        {
            "id": "descent-does-not-identify",
            "objective": "f(x,y)=x^2",
            "update": "(x,y) -> (x/2,y)",
            "initial_states": [[1, 0], [1, 9]],
            "energy_sequence": [4.0 ** (-step) for step in range(6)],
            "distinct_limit_states": [[0, 0], [0, 9]],
            "interpretation": (
                "Both trajectories decrease the same objective but retain distinct "
                "unobserved coordinates. Descent alone does not establish "
                "identifiability or a unique state."
            ),
            "reading_anchor": "fep-032 exact scalar convergence versus additional latent coordinates",
        },
    ]


class _JacobiPivots:
    """Largest upper-triangle entry in each row of a symmetric matrix.

    A rotation touches just two rows and columns. Rescan a row only if
    its winner may have shrunk. Otherwise only the two changed entries
    can beat the old winner. Resolve ties in original row-major order.
    """

    def __init__(self, matrix: list[list[Decimal]]) -> None:
        self.matrix = matrix
        self._rows = [self._winner(i) for i in range(len(matrix) - 1)]

    def _winner(self, i: int) -> tuple[Decimal, int]:
        row = self.matrix[i]
        best, column = abs(row[i + 1]), i + 1
        for j in range(i + 2, len(row)):
            value = abs(row[j])
            if value > best:
                best, column = value, j
        return best, column

    def largest(self) -> tuple[Decimal, int, int]:
        if not self._rows:
            return Decimal(0), 0, 0
        i = max(range(len(self._rows)), key=lambda k: self._rows[k][0])
        value, column = self._rows[i]
        return value, i, column

    def rotated(self, p: int, q: int) -> None:
        """Refresh after rotating p < q. Rows below q have no changed upper entries."""
        for i in range(min(q + 1, len(self._rows))):
            best, column = self._rows[i]
            if i in (p, q) or column in (p, q):
                self._rows[i] = self._winner(i)
                continue
            for j in (p, q):
                if j > i:
                    value = abs(self.matrix[i][j])
                    if value > best or (value == best and j < column):
                        best, column = value, j
            self._rows[i] = best, column


def classical_mds(vectors: Sequence[Sequence[int]]) -> dict[str, Any]:
    """Deterministic two-dimensional classical MDS of binary feature assignments.

    Integer squared distances are authoritative. All derived arithmetic uses an
    80-digit Decimal context, a fixed largest-pivot Jacobi algorithm, and an
    explicit residual gate. Publication values are quantized to 24 decimal
    places with half-even rounding. Neither LAPACK nor platform libm determines
    these artifact bytes. Repeated axes remain interpretation-ambiguous.
    """
    if not vectors or not vectors[0]:
        raise BoundaryProbeError("MDS requires nonempty rows and coordinates")
    width = len(vectors[0])
    if any(
        len(row) != width
        or any(type(value) is not int or value not in (0, 1) for value in row)
        for row in vectors
    ):
        raise BoundaryProbeError("MDS needs equal-width binary integer vectors")
    count = len(vectors)
    squared = [
        [sum(a != b for a, b in zip(left, right, strict=True)) for right in vectors]
        for left in vectors
    ]
    arithmetic = Context(
        prec=80,
        rounding=ROUND_HALF_EVEN,
        Emin=-999999,
        Emax=999999,
        capitals=1,
        clamp=0,
        traps=[InvalidOperation, DivisionByZero, Overflow],
    )
    with localcontext(arithmetic):
        zero, one = Decimal(0), Decimal(1)
        divisor = Decimal(count)
        means = [
            sum((Decimal(value) for value in row), zero) / divisor for row in squared
        ]
        grand_mean = sum(means, zero) / divisor
        gram = [
            [
                -(Decimal(squared[i][j]) - means[i] - means[j] + grand_mean) / 2
                for j in range(count)
            ]
            for i in range(count)
        ]
        norm_bound = max(sum((abs(value) for value in row), zero) for row in gram)
        residual_limit = Decimal("1e-60") * max(norm_bound, one)
        matrix = [row[:] for row in gram]
        pivots = _JacobiPivots(matrix)
        basis = [[one if i == j else zero for j in range(count)] for i in range(count)]
        iteration_limit = max(1, 100 * count * count)
        residual = zero
        iterations = 0
        for iteration in range(iteration_limit):
            residual, p, q = pivots.largest()
            if residual <= residual_limit:
                iterations = iteration
                break
            off = matrix[p][q]
            theta = (matrix[q][q] - matrix[p][p]) / (2 * off)
            tangent = (one if theta >= 0 else -one) / (
                abs(theta) + (one + theta * theta).sqrt()
            )
            cosine = one / (one + tangent * tangent).sqrt()
            sine = tangent * cosine
            matrix[p][p] -= tangent * off
            matrix[q][q] += tangent * off
            matrix[p][q] = matrix[q][p] = zero
            for row in range(count):
                if row not in (p, q):
                    left, right = matrix[row][p], matrix[row][q]
                    matrix[row][p] = matrix[p][row] = cosine * left - sine * right
                    matrix[row][q] = matrix[q][row] = sine * left + cosine * right
                left, right = basis[row][p], basis[row][q]
                basis[row][p] = cosine * left - sine * right
                basis[row][q] = sine * left + cosine * right
            pivots.rotated(p, q)
        else:
            raise BoundaryProbeError(
                "deterministic MDS Jacobi residual did not converge within its fixed cap"
            )
        order = sorted(range(count), key=lambda index: (-matrix[index][index], index))
        values = [matrix[index][index] for index in order]
        basis = [[row[index] for index in order] for row in basis]
        # A symmetric residual with every off-diagonal <= r has spectral norm
        # <= (n-1)*r. This conservative diagnostic adds an explicit factor64;
        # it classifies numerical zero/repetition, never scientific acceptance.
        threshold = 64 * count * residual_limit
        if any(value < -threshold for value in values):
            raise BoundaryProbeError(
                "binary Euclidean MDS has a materially negative eigenvalue"
            )
        positive = [index for index, value in enumerate(values) if value > threshold]
        clusters: list[list[int]] = []
        for index in positive:
            if clusters and abs(values[index] - values[clusters[-1][0]]) <= threshold:
                clusters[-1].append(index)
            else:
                clusters.append([index])
        oriented: list[tuple[Decimal, list[Decimal]]] = []
        ambiguity = []
        orientation_threshold = 64 * count * Decimal("1e-60")
        quantum = Decimal("1e-24")

        def serialized(value: Decimal) -> float:
            rounded = value.quantize(quantum)
            return float(rounded) if rounded else 0.0

        for cluster in clusters:
            projector = [
                [
                    sum((basis[i][axis] * basis[j][axis] for axis in cluster), zero)
                    for j in range(count)
                ]
                for i in range(count)
            ]
            canonical: list[list[Decimal]] = []
            for row_index in range(count):
                candidate = [projector[row][row_index] for row in range(count)]
                for _pass in range(2):
                    for previous in canonical:
                        dot = sum(
                            (
                                left_value * right_value
                                for left_value, right_value in zip(
                                    previous, candidate, strict=True
                                )
                            ),
                            zero,
                        )
                        candidate = [
                            value - dot * previous_value
                            for value, previous_value in zip(
                                candidate, previous, strict=True
                            )
                        ]
                norm = sum((value * value for value in candidate), zero).sqrt()
                if norm <= orientation_threshold:
                    continue
                candidate = [value / norm for value in candidate]
                pivot = max(
                    range(count), key=lambda index: (abs(candidate[index]), -index)
                )
                if candidate[pivot] < 0:
                    candidate = [-value for value in candidate]
                canonical.append(candidate)
                if len(canonical) == len(cluster):
                    break
            if len(canonical) != len(cluster):
                raise BoundaryProbeError(
                    "cannot orient the MDS eigenspace at numeric precision"
                )
            representative = sum((values[index] for index in cluster), zero) / len(
                cluster
            )
            oriented.extend((representative, vector) for vector in canonical)
            if len(cluster) > 1:
                ambiguity.append(
                    {
                        "axis_indices": [index + 1 for index in cluster],
                        "multiplicity": len(cluster),
                        "eigenvalue_representative": serialized(representative),
                        "interpretation": "Rotationally ambiguous eigenspace; row-order projector basis is a display convention.",
                    }
                )
        points = [[zero, zero] for _row in vectors]
        for axis, (value, vector) in enumerate(oriented[:2]):
            for index in range(count):
                points[index][axis] = vector[index] * value.sqrt()
        residuals: list[Decimal] = []
        total: list[int] = []
        for left_index in range(count):
            for right_index in range(left_index + 1, count):
                distance = Decimal(squared[left_index][right_index]).sqrt()
                projected = sum(
                    (
                        (points[left_index][axis] - points[right_index][axis]) ** 2
                        for axis in range(2)
                    ),
                    zero,
                ).sqrt()
                residuals.append((distance - projected) ** 2)
                total.append(squared[left_index][right_index])
        denominator = sum(total)
        stress = (sum(residuals, zero) / denominator).sqrt() if denominator else zero
        positive_sum = sum((value for value, _vector in oriented), zero)
        return {
            "method": "classical MDS on explicit binary feature Euclidean distances",
            "distance_formula": "d(i,j)^2 = sum_k (z_ik - z_jk)^2 = Hamming mismatch count",
            "gram_formula": "B = -H D^2 H / 2; H = I - 11^T/n",
            "squared_distances": squared,
            "coordinates": [[serialized(value) for value in row] for row in points],
            "distances": [
                [serialized(Decimal(value).sqrt()) for value in row] for row in squared
            ],
            "eigenvalues": [serialized(value) for value in values],
            "eigenvalues_decimal": [format(value, ".60E") for value in values],
            "positive_rank": len(positive),
            "display_axis_eigenvalues": [
                serialized(value) for value, _vector in oriented[:2]
            ]
            + [0.0] * max(0, 2 - len(oriented)),
            "explained_positive_inertia": serialized(
                sum((value for value, _vector in oriented[:2]), zero) / positive_sum
            )
            if positive_sum
            else 0.0,
            "normalized_stress": serialized(stress),
            "stress_formula": "sqrt(sum_{i<j}(d_ij-dhat_ij)^2 / sum_{i<j}d_ij^2); zero denominator => 0",
            "numerical_zero_threshold": format(threshold, ".60E"),
            "threshold_scope": "64*n*Jacobi residual limit; spectral residual bound <=(n-1)*limit. Numerical rank/repetition diagnostic, not scientific/proof acceptance.",
            "eigensolver": {
                "algorithm": "80-digit Decimal largest-offdiagonal-pivot Jacobi; first row/column break exact ties",
                "iterations": iterations,
                "iteration_limit": iteration_limit,
                "offdiagonal_residual": format(residual, ".60E"),
                "residual_limit": format(residual_limit, ".60E"),
                "gram_norm_upper_bound": format(norm_bound, ".60E"),
                "converged": residual <= residual_limit,
            },
            "numerical_serialization": "Derived publication values: Decimal quantization to 24 decimal places, ROUND_HALF_EVEN, then IEEE float/JSON; full 60-decimal-exponent eigenspectrum retained separately. Exact binary vectors and integer squared distances are authoritative.",
            "eigenambiguity": ambiguity,
            "axis_convention": "Repeated-eigenspace projector columns, retained row order, reorthogonalized; greatest-absolute coordinate positive. Signs/orientations have no semantic meaning.",
            "zero_axis_policy": "Missing positive axes are identically zero; identical rows coincide. No fabricated spread or jitter.",
            "interpretation": "Distances compare authored feature assignments. They do not establish theorem equivalence, proof transfer, empirical similarity, or learned semantic embedding.",
        }
