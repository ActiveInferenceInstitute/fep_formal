"""Circulant currents on cycles of size 3, 4 and 5, and one product witness.

A circulant cycle of size m moves clockwise with probability p,
counterclockwise with probability q, and stays with probability
r = 1 - p - q. The uniform law is stationary. Because that law is
uniform, the stationary adjoint is the transpose, which exchanges p
with q. On every positive-mass path the likelihood ratio against that
adjoint is (p/q) raised to the net clockwise count, whenever both
probabilities are positive. The expected net count is exactly
n(p - q) at horizon n. The identity holds for every initial law on
the checked grid, including a law that is not uniform and including
n = 0, so the current is not a relaxation of the marginal. If either
p or q is zero, a one-way step has adjoint mass 0.

The same exponent uses only the cycle coordinate of an independent
product with a two-state chain. When both two-state exits are
positive, that factor is reversible: its stationary adjoint equals
its own kernel, and the joint adjoint is the product of the swapped
cycle with that same kernel. The joint expectation of the cycle
exponent is still n(p - q).

These are finite identities checked with fractions and full
enumeration for horizons 0, 1 and 2. They are not a Lean proof and
they do not change a topic or a scientific classification.
"""

from fractions import Fraction
from itertools import product


def circulant_cycle(size: int, clockwise: Fraction, counterclockwise: Fraction):
    stay = 1 - clockwise - counterclockwise
    if size < 3 or clockwise < 0 or counterclockwise < 0 or stay < 0:
        raise ValueError("use a cycle of size at least 3 and a probability")
    kernel = []
    for state in range(size):
        row = [Fraction(0) for _ in range(size)]
        row[(state + 1) % size] = clockwise
        row[(state - 1) % size] = counterclockwise
        row[state] = stay
        kernel.append(row)
    return kernel


def path_mass(kernel, initial, path) -> Fraction:
    mass = initial[path[0]]
    for origin, destination in zip(path, path[1:]):
        mass *= kernel[origin][destination]
    return mass


def step_sign(size: int, origin: int, destination: int):
    if destination == (origin + 1) % size:
        return 1
    if destination == (origin - 1) % size:
        return -1
    if destination == origin:
        return 0
    return None


def net_clockwise_on(size: int, path):
    exponent = 0
    for origin, destination in zip(path, path[1:]):
        sign = step_sign(size, origin, destination)
        if sign is None:
            return None
        exponent += sign
    return exponent


def initial_grid(size: int):
    uniform = tuple(Fraction(1, size) for _ in range(size))
    point = tuple(Fraction(1 if state == 0 else 0) for state in range(size))
    pair = [Fraction(0) for _ in range(size)]
    pair[0] = Fraction(1, 2)
    pair[1] = Fraction(1, 2)
    weights = [Fraction(state + 1) for state in range(size)]
    total = sum(weights)
    tilted = tuple(weight / total for weight in weights)
    laws = (uniform, point, tuple(pair), tilted)
    for law in laws:
        if sum(law) != 1 or any(weight < 0 for weight in law):
            raise AssertionError(law)
    return laws


def check_cycle(size, clockwise, counterclockwise, initial, steps: int) -> None:
    forward = circulant_cycle(size, clockwise, counterclockwise)
    adjoint = circulant_cycle(size, counterclockwise, clockwise)
    for column in range(size):
        if sum(forward[row][column] for row in range(size)) != 1:
            raise AssertionError("the cycle is not doubly stochastic")
    for state in range(size):
        arrived = sum(
            Fraction(1, size) * forward[origin][state] for origin in range(size)
        )
        if arrived != Fraction(1, size):
            raise AssertionError("uniform is not stationary")
    total = Fraction(0)
    expected = Fraction(0)
    for path in product(range(size), repeat=steps + 1):
        mass = path_mass(forward, initial, path)
        other = path_mass(adjoint, initial, path)
        total += mass
        exponent = net_clockwise_on(size, path)
        if exponent is None:
            if mass != 0 or other != 0:
                raise AssertionError("a non-circulant step has mass", path)
            continue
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


def check_one_way(size: int) -> None:
    point = tuple(Fraction(1 if state == 0 else 0) for state in range(size))
    clockwise = circulant_cycle(size, Fraction(1), Fraction(0))
    clockwise_adjoint = circulant_cycle(size, Fraction(0), Fraction(1))
    if path_mass(clockwise, point, (0, 1)) == 0:
        raise AssertionError("clockwise step should have forward mass")
    if path_mass(clockwise_adjoint, point, (0, 1)) != 0:
        raise AssertionError("a one-way clockwise step must have adjoint mass 0")
    counterclockwise = circulant_cycle(size, Fraction(0), Fraction(1))
    counterclockwise_adjoint = circulant_cycle(size, Fraction(1), Fraction(0))
    backward = (0, size - 1)
    if path_mass(counterclockwise, point, backward) == 0:
        raise AssertionError("counterclockwise step should have forward mass")
    if path_mass(counterclockwise_adjoint, point, backward) != 0:
        raise AssertionError(
            "a one-way counterclockwise step must have adjoint mass 0"
        )


def two_state_row(leave: Fraction, return_: Fraction):
    if not (0 < leave <= 1 and 0 < return_ <= 1):
        raise ValueError("use a positive two-state exit pair")
    kernel = (
        (1 - leave, leave),
        (return_, 1 - return_),
    )
    stationary_zero = return_ / (leave + return_)
    stationary_one = leave / (leave + return_)
    adjoint_leave = stationary_one * return_ / stationary_zero
    adjoint_return = stationary_zero * leave / stationary_one
    if adjoint_leave != leave or adjoint_return != return_:
        raise AssertionError("the two-state stationary adjoint is not the kernel")
    return kernel, (stationary_zero, stationary_one)


def product_kernel(cycle, two):
    size = len(cycle)
    states = [(cycle_state, bit) for cycle_state in range(size) for bit in range(2)]
    kernel = {}
    for origin_cycle, origin_bit in states:
        for destination_cycle, destination_bit in states:
            kernel[(origin_cycle, origin_bit), (destination_cycle, destination_bit)] = (
                cycle[origin_cycle][destination_cycle]
                * two[origin_bit][destination_bit]
            )
    return states, kernel


def product_mass(kernel, initial, path) -> Fraction:
    mass = initial[path[0]]
    for origin, destination in zip(path, path[1:]):
        mass *= kernel[origin, destination]
    return mass


def product_exponent(path) -> int:
    exponent = 0
    for (origin, _), (destination, _) in zip(path, path[1:]):
        if destination == (origin + 1) % 3:
            exponent += 1
        elif destination == (origin - 1) % 3:
            exponent -= 1
        elif destination != origin:
            raise AssertionError(path)
    return exponent


def check_product(
    clockwise: Fraction,
    counterclockwise: Fraction,
    leave: Fraction,
    return_: Fraction,
    initial,
    steps: int,
) -> None:
    cycle = circulant_cycle(3, clockwise, counterclockwise)
    swapped = circulant_cycle(3, counterclockwise, clockwise)
    two, stationary_bit = two_state_row(leave, return_)
    states, forward = product_kernel(cycle, two)
    _, adjoint = product_kernel(swapped, two)
    cycle_stationary = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    for origin in states:
        for destination in states:
            origin_mass = cycle_stationary[origin[0]] * stationary_bit[origin[1]]
            destination_mass = (
                cycle_stationary[destination[0]] * stationary_bit[destination[1]]
            )
            # Joint adjoint from the product stationary law.
            reversed_mass = forward[destination, origin]
            if origin_mass == 0:
                raise AssertionError("stationary mass must be positive")
            from_balance = destination_mass * reversed_mass / origin_mass
            if from_balance != adjoint[origin, destination]:
                raise AssertionError(
                    "joint adjoint is not the swapped cycle times the same kernel",
                    origin,
                    destination,
                    from_balance,
                    adjoint[origin, destination],
                )
    total = Fraction(0)
    expected = Fraction(0)
    for path in product(states, repeat=steps + 1):
        mass = product_mass(forward, initial, path)
        other = product_mass(adjoint, initial, path)
        total += mass
        exponent = product_exponent(path)
        projected = tuple(state[0] for state in path)
        if exponent != net_clockwise_on(3, projected):
            raise AssertionError("cycle exponent used the two-state coordinate")
        flipped = tuple((state[0], 1 - state[1]) for state in path)
        if product_exponent(flipped) != exponent:
            raise AssertionError("flipping the two-state coordinate changed the count")
        expected += mass * exponent
        if mass == 0:
            continue
        if other == 0:
            if clockwise > 0 and counterclockwise > 0:
                raise AssertionError("a possible joint path has no adjoint mass", path)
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


def joint_initials(leave: Fraction, return_: Fraction):
    _, stationary_bit = two_state_row(leave, return_)
    uniform_cycle = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    point_cycle = (Fraction(1), Fraction(0), Fraction(0))
    tilted_cycle = (Fraction(1, 6), Fraction(1, 3), Fraction(1, 2))
    bit_start = Fraction(1, 5)

    def product_law(cycle_law, bit_zero: Fraction):
        law = {}
        for cycle_state in range(3):
            law[cycle_state, 0] = cycle_law[cycle_state] * bit_zero
            law[cycle_state, 1] = cycle_law[cycle_state] * (1 - bit_zero)
        return law

    # Not a product: three atoms, still a probability.
    mixed = {(cycle_state, bit): Fraction(0) for cycle_state in range(3) for bit in range(2)}
    mixed[0, 0] = Fraction(1, 2)
    mixed[1, 1] = Fraction(1, 3)
    mixed[2, 0] = Fraction(1, 6)
    laws = (
        product_law(uniform_cycle, stationary_bit[0]),
        product_law(point_cycle, Fraction(1)),
        product_law(tilted_cycle, bit_start),
        mixed,
    )
    for law in laws:
        if sum(law.values()) != 1 or any(weight < 0 for weight in law.values()):
            raise AssertionError(law)
    return laws


def check_joint_one_way() -> None:
    cycle = circulant_cycle(3, Fraction(1), Fraction(0))
    adjoint_cycle = circulant_cycle(3, Fraction(0), Fraction(1))
    two, _ = two_state_row(Fraction(1, 2), Fraction(1, 2))
    _, forward = product_kernel(cycle, two)
    _, adjoint = product_kernel(adjoint_cycle, two)
    initial = {(cycle_state, bit): Fraction(0) for cycle_state in range(3) for bit in range(2)}
    initial[0, 0] = Fraction(1)
    step = ((0, 0), (1, 1))
    if product_mass(forward, initial, step) == 0:
        raise AssertionError("the joint one-way step should have forward mass")
    if product_mass(adjoint, initial, step) != 0:
        raise AssertionError("a one-way cycle step keeps adjoint mass 0 in the product")
    if product_exponent(step) != 1:
        raise AssertionError("the one-way step must count as one clockwise move")


def main() -> None:
    fractions = [
        Fraction(0),
        Fraction(1, 4),
        Fraction(1, 2),
        Fraction(3, 4),
        Fraction(1),
    ]
    cases = 0
    for size in (3, 4, 5):
        check_one_way(size)
        cases += 1
        for clockwise in fractions:
            for counterclockwise in fractions:
                if clockwise + counterclockwise > 1:
                    continue
                for initial in initial_grid(size):
                    for steps in (0, 1, 2):
                        check_cycle(
                            size, clockwise, counterclockwise, initial, steps
                        )
                        cases += 1
    exits = (
        (Fraction(1, 5), Fraction(4, 5)),
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1), Fraction(1, 3)),
    )
    cycle_pairs = (
        (Fraction(1, 2), Fraction(1, 4)),
        (Fraction(1, 3), Fraction(1, 3)),
        (Fraction(0), Fraction(1, 2)),
        (Fraction(1, 5), Fraction(0)),
    )
    check_joint_one_way()
    cases += 1
    for clockwise, counterclockwise in cycle_pairs:
        for leave, return_ in exits:
            for initial in joint_initials(leave, return_):
                for steps in (0, 1, 2):
                    check_product(
                        clockwise,
                        counterclockwise,
                        leave,
                        return_,
                        initial,
                        steps,
                    )
                    cases += 1
    print(
        "Checked "
        f"{cases} circulant-cycle and product cases. "
        "For sizes 3, 4 and 5 the expected net clockwise count is n(p-q), "
        "and an independent two-state factor does not change it."
    )


if __name__ == "__main__":
    main()
