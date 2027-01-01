"""Exact current on a three-cycle, and relaxation without current on two states.

The three-cycle kernel is circulant. From state i it moves clockwise with
probability p, counterclockwise with probability q, and stays with
probability r = 1 - p - q. The uniform law is stationary, and exchanging p
with q produces the stationary adjoint. On every path, from any common
initial law, the likelihood ratio against that adjoint is (p/q) raised to
the number of clockwise steps minus the number of counterclockwise steps,
whenever both probabilities are positive. The expected exponent equals
n(p - q) at horizon n. It is zero at n = 0, and it stays n(p - q) even when
the initial law is not uniform, so the current is not a relaxation of the
marginal. If either p or q is zero, a one-way path makes the ratio infinite.

A two-state kernel always has detailed balance when both exit probabilities
are positive: its stationary adjoint equals the kernel, so this comparison
has ratio 1. The signed distance of the marginal from stationarity still
contracts by the exact factor 1 - a - b.

These are finite identities checked with fractions. They are not a Lean
proof and they do not change a topic or a scientific classification.
"""

from fractions import Fraction
from itertools import product


def three_cycle(clockwise: Fraction, counterclockwise: Fraction):
    stay = 1 - clockwise - counterclockwise
    if clockwise < 0 or counterclockwise < 0 or stay < 0:
        raise ValueError("probabilities must lie on the simplex")
    kernel = []
    for state in range(3):
        row = [Fraction(0), Fraction(0), Fraction(0)]
        row[(state + 1) % 3] = clockwise
        row[(state - 1) % 3] = counterclockwise
        row[state] = stay
        kernel.append(row)
    return kernel


def path_mass(kernel, initial, path) -> Fraction:
    mass = initial[path[0]]
    for origin, destination in zip(path, path[1:]):
        mass *= kernel[origin][destination]
    return mass


def current_exponent(path) -> int:
    exponent = 0
    for origin, destination in zip(path, path[1:]):
        if destination == (origin + 1) % 3:
            exponent += 1
        elif destination == (origin - 1) % 3:
            exponent -= 1
        elif destination != origin:
            raise AssertionError(path)
    return exponent


def check_three_cycle(clockwise, counterclockwise, initial, steps: int) -> None:
    forward = three_cycle(clockwise, counterclockwise)
    adjoint = three_cycle(counterclockwise, clockwise)
    for column in range(3):
        if sum(forward[row][column] for row in range(3)) != 1:
            raise AssertionError("the cycle is not doubly stochastic")
    uniform = (Fraction(1, 3),) * 3
    for state in range(3):
        arrived = sum(uniform[origin] * forward[origin][state] for origin in range(3))
        if arrived != Fraction(1, 3):
            raise AssertionError("uniform is not stationary")

    total = Fraction(0)
    expected = Fraction(0)
    for path in product(range(3), repeat=steps + 1):
        mass = path_mass(forward, initial, path)
        other = path_mass(adjoint, initial, path)
        total += mass
        exponent = current_exponent(path)
        expected += mass * exponent
        if mass == 0:
            continue
        if other == 0:
            if clockwise > 0 and counterclockwise > 0:
                raise AssertionError("a possible path has no adjoint mass", path)
            continue
        ratio = mass / other
        if counterclockwise == 0 or clockwise == 0:
            if exponent != 0 or ratio != 1:
                raise AssertionError(path, ratio, exponent)
        elif ratio != (clockwise / counterclockwise) ** exponent:
            raise AssertionError(path, ratio, exponent)
    if total != 1:
        raise AssertionError(total)
    if expected != steps * (clockwise - counterclockwise):
        raise AssertionError(expected, steps * (clockwise - counterclockwise))


def check_two_state(leave: Fraction, return_: Fraction, start: Fraction) -> None:
    if not (0 < leave <= 1 and 0 < return_ <= 1 and 0 <= start <= 1):
        raise ValueError("use a positive two-state exit pair")
    stationary = return_ / (leave + return_)
    # Adjoint edge 0 -> 1 is pi_1 * P(1 -> 0) / pi_0.
    other = 1 - stationary
    adjoint_leave = other * return_ / stationary
    adjoint_return = stationary * leave / other
    if adjoint_leave != leave or adjoint_return != return_:
        raise AssertionError(adjoint_leave, adjoint_return)
    updated = (1 - leave) * start + return_ * (1 - start)
    if updated - stationary != (start - stationary) * (1 - leave - return_):
        raise AssertionError(updated, stationary)
    if abs(updated - stationary) > abs(start - stationary):
        raise AssertionError("distance to stationarity grew")


def main() -> None:
    fractions = [
        Fraction(0),
        Fraction(1, 4),
        Fraction(1, 2),
        Fraction(3, 4),
        Fraction(1),
    ]
    initials = (
        (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(0)),
        (Fraction(1, 6), Fraction(1, 3), Fraction(1, 2)),
    )
    cases = 0
    for clockwise in fractions:
        for counterclockwise in fractions:
            if clockwise + counterclockwise > 1:
                continue
            for initial in initials:
                for steps in range(4):
                    check_three_cycle(clockwise, counterclockwise, initial, steps)
                    cases += 1
    # A one-way step is possible forward and impossible under the adjoint.
    forward = three_cycle(Fraction(1), Fraction(0))
    adjoint = three_cycle(Fraction(0), Fraction(1))
    if path_mass(forward, (1, 0, 0), (0, 1)) == 0:
        raise AssertionError("clockwise step should be certain")
    if path_mass(adjoint, (1, 0, 0), (0, 1)) != 0:
        raise AssertionError("the adjoint of a one-way cycle must forbid that step")

    exits = [Fraction(1, 5), Fraction(1, 2), Fraction(4, 5), Fraction(1)]
    starts = [Fraction(0), Fraction(1, 7), Fraction(1, 2), Fraction(1)]
    for leave in exits:
        for return_ in exits:
            for start in starts:
                check_two_state(leave, return_, start)
                cases += 1
    print(
        "Checked "
        f"{cases} three-cycle and two-state cases. "
        "Stationary current is n(p-q); the two-state adjoint adds none."
    )


if __name__ == "__main__":
    main()
