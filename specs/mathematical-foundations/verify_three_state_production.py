"""Exact stationary entropy production on a three-state kernel.

The kernel is a 3 by 3 row-stochastic matrix with rational entries.
A law pi is accepted only when it is the unique solution of
pi(P - I) = 0 with sum pi = 1 and every coordinate strictly positive.
Kernels without that law are skipped. No stationary law is invented.

The adjoint is the detailed-balance reversal Pdag_ji = pi_i P_ij / pi_j.
Stationarity makes Pdag row-stochastic; the witness checks each row.
For every step i -> j with P_ij > 0 and Pdag_ij > 0, the one-step
Radon-Nikodym weight is log(P_ij / Pdag_ij). The pi-expected weight is
sum pi_i P_ij log(pi_i P_ij / (pi_j P_ji)) over edges with P_ji > 0.
An edge with P_ij > 0 and P_ji = 0 is kept: production is infinite
and is not replaced by the finite part of the sum.

On this finite grid the expected weight is the zero log combination
if and only if pi_i P_ij = pi_j P_ji for every i, j. Ratios are compared
by clearing coefficients to a common denominator and testing integer
powers of the rational ratios. Float equality is never used.

A circulant three-cycle stays with probability r = 1 - p - q, steps
clockwise with p and counterclockwise with q, and has uniform pi.
When p > 0 and q > 0 the production rate is (p - q) log(p/q).
The rational multiplier of that single log(p/q) term is exactly
(p - q). That is also the one-step expected net clockwise count,
so the n-step factor (p/q) ** (n * (p - q)) is the exponential of
n times the rate. The witness checks this exponent identity with
integer powers of rationals, not with floating-point exp or log.
This is the stationary entropy-production identity for this kernel.
It matches the path-current expectation already checked in
verify_three_cycle_currents.py. It is not a new theorem family and
it is not a Lean proof.
"""

from fractions import Fraction
from math import lcm


def _same_ratio(left: Fraction, right: Fraction) -> bool:
    if left <= 0 or right <= 0:
        raise AssertionError("log ratios must be positive", left, right)
    return (
        left.numerator * right.denominator
        == left.denominator * right.numerator
    )


def _cleared_power(terms, denominator: int) -> Fraction:
    """Integer-power product for denominator * sum coeff * log(ratio)."""
    product = Fraction(1)
    for coeff, ratio in terms:
        if ratio <= 0:
            raise AssertionError("log argument must be positive", ratio)
        scaled = coeff * denominator
        if scaled.denominator != 1:
            raise AssertionError("coefficient did not clear", coeff)
        exponent = int(scaled)
        if exponent == 0 or ratio == 1:
            continue
        product *= ratio ** exponent
    return product


def log_sums_equal(left, right) -> bool:
    """Compare two sums of coeff * log(ratio) by integer powers."""
    coefficients = [coeff for coeff, _ in left] + [coeff for coeff, _ in right]
    denominator = 1
    for coeff in coefficients:
        denominator = lcm(denominator, coeff.denominator)
    return _cleared_power(left, denominator) == _cleared_power(
        right, denominator
    )


def _check_log_arithmetic() -> None:
    # (1/2) log 4 = log 2, and log 2 + log 3 = log 6.
    half_log_four = [(Fraction(1, 2), Fraction(4))]
    one_log_two = [(Fraction(1), Fraction(2))]
    if not log_sums_equal(half_log_four, one_log_two):
        raise AssertionError("integer powers missed a square")
    split = [(Fraction(1), Fraction(2)), (Fraction(1), Fraction(3))]
    joined = [(Fraction(1), Fraction(6))]
    if not log_sums_equal(split, joined):
        raise AssertionError("integer powers missed a product")
    if log_sums_equal(one_log_two, joined):
        raise AssertionError("distinct logs compared equal")


def _row_stochastic(kernel) -> None:
    if len(kernel) != 3:
        raise AssertionError("expected three states")
    for row in kernel:
        if len(row) != 3 or sum(row) != 1 or any(entry < 0 for entry in row):
            raise AssertionError(row)


def unique_positive_stationary(kernel):
    """Solve pi(P - I) = 0 and sum pi = 1, or return None."""
    _row_stochastic(kernel)
    matrix = []
    for column in range(3):
        equation = [
            kernel[row][column] - (1 if row == column else 0) for row in range(3)
        ]
        equation.append(Fraction(0))
        matrix.append(equation)
    matrix.append([Fraction(1), Fraction(1), Fraction(1), Fraction(1)])
    pivot_at = [-1, -1, -1]
    pivot_row = 0
    for column in range(3):
        selected = None
        for row in range(pivot_row, 4):
            if matrix[row][column] != 0:
                selected = row
                break
        if selected is None:
            continue
        matrix[pivot_row], matrix[selected] = matrix[selected], matrix[pivot_row]
        pivot = matrix[pivot_row][column]
        matrix[pivot_row] = [entry / pivot for entry in matrix[pivot_row]]
        for row in range(4):
            if row == pivot_row:
                continue
            factor = matrix[row][column]
            if factor == 0:
                continue
            matrix[row] = [
                matrix[row][index] - factor * matrix[pivot_row][index]
                for index in range(4)
            ]
        pivot_at[column] = pivot_row
        pivot_row += 1
    used = {row for row in pivot_at if row >= 0}
    for row in range(4):
        if row in used:
            continue
        if matrix[row][3] != 0 or any(matrix[row][col] != 0 for col in range(3)):
            raise AssertionError("stationary system is inconsistent", kernel)
    if any(row < 0 for row in pivot_at):
        return None
    law = tuple(matrix[pivot_at[column]][3] for column in range(3))
    if sum(law) != 1 or any(weight <= 0 for weight in law):
        return None
    for column in range(3):
        arrived = sum(law[row] * kernel[row][column] for row in range(3))
        if arrived != law[column]:
            raise AssertionError("solver missed stationarity", law, kernel)
    return law


def adjoint_kernel(kernel, law):
    """Pdag_ij = pi_j P_ji / pi_i, i.e. Pdag_ji = pi_i P_ij / pi_j."""
    adjoint = []
    for origin in range(3):
        row = []
        for destination in range(3):
            row.append(
                law[destination] * kernel[destination][origin] / law[origin]
            )
        adjoint.append(tuple(row))
    for destination in range(3):
        for origin in range(3):
            from_formula = (
                law[origin] * kernel[origin][destination] / law[destination]
            )
            if adjoint[destination][origin] != from_formula:
                raise AssertionError("adjoint index convention drifted")
    _row_stochastic(adjoint)
    return tuple(adjoint)


def detailed_balance(kernel, law) -> bool:
    for origin in range(3):
        for destination in range(3):
            forward = law[origin] * kernel[origin][destination]
            backward = law[destination] * kernel[destination][origin]
            if forward != backward:
                return False
    return True


def _production(kernel, law, adjoint):
    """Return ('infinite', mass) or ('finite', log terms)."""
    terms = []
    one_way = Fraction(0)
    for origin in range(3):
        for destination in range(3):
            forward = kernel[origin][destination]
            if forward == 0:
                continue
            weight = law[origin] * forward
            backward = kernel[destination][origin]
            if backward == 0:
                one_way += weight
                if adjoint[origin][destination] != 0:
                    raise AssertionError("one-way edge has adjoint mass")
                continue
            flux_ratio = (law[origin] * forward) / (law[destination] * backward)
            nikodym = forward / adjoint[origin][destination]
            # P / Pdag versus (pi_i P_ij) / (pi_j P_ji), cross-multiplied.
            if not _same_ratio(nikodym, flux_ratio):
                raise AssertionError(nikodym, flux_ratio)
            if adjoint[origin][destination] <= 0:
                raise AssertionError("two-way edge lost its adjoint mass")
            terms.append((weight, flux_ratio))
    finite = sum(coeff for coeff, _ in terms)
    if finite + one_way != 1:
        raise AssertionError("a positive edge was dropped", finite, one_way)
    if one_way > 0:
        return "infinite", one_way
    if one_way != 0:
        raise AssertionError(one_way)
    return "finite", terms


def circulant_rates(kernel):
    clockwise = kernel[0][1]
    counterclockwise = kernel[0][2]
    stay = kernel[0][0]
    if clockwise + counterclockwise + stay != 1:
        return None
    for state in range(3):
        if kernel[state][state] != stay:
            return None
        if kernel[state][(state + 1) % 3] != clockwise:
            return None
        if kernel[state][(state - 1) % 3] != counterclockwise:
            return None
    return clockwise, counterclockwise


def _power_of(ratio: Fraction, base: Fraction):
    if ratio == 1:
        return 0
    if base == 1:
        return None
    power = Fraction(1)
    for exponent in range(0, 8):
        if power == ratio:
            return exponent
        power *= base
    power = Fraction(1)
    inverse = 1 / base
    for exponent in range(1, 8):
        power *= inverse
        if power == ratio:
            return -exponent
    return None


def _rational_multiplier(terms, base: Fraction) -> Fraction:
    multiplier = Fraction(0)
    for coeff, ratio in terms:
        exponent = _power_of(ratio, base)
        if exponent is None:
            raise AssertionError("ratio is not a power of p/q", ratio, base)
        multiplier += coeff * exponent
    if not log_sums_equal(terms, [(multiplier, base)]):
        raise AssertionError("multiplier failed the power check", multiplier)
    return multiplier


def _expected_net_clockwise(kernel, law) -> Fraction:
    total = Fraction(0)
    for state in range(3):
        clockwise = kernel[state][(state + 1) % 3]
        counterclockwise = kernel[state][(state - 1) % 3]
        total += law[state] * (clockwise - counterclockwise)
    return total


def _check_circulant_rate(kernel, law, terms) -> None:
    rates = circulant_rates(kernel)
    if rates is None:
        return
    clockwise, counterclockwise = rates
    if clockwise <= 0 or counterclockwise <= 0:
        raise AssertionError("finite circulant rate needs both directions")
    if law != (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)):
        raise AssertionError("circulant stationary law is not uniform", law)
    current = _expected_net_clockwise(kernel, law)
    if current != clockwise - counterclockwise:
        raise AssertionError(current, clockwise, counterclockwise)
    if clockwise == counterclockwise:
        multiplier = Fraction(0)
        if not log_sums_equal(terms, []):
            raise AssertionError("equal circulant production is not zero")
    else:
        multiplier = _rational_multiplier(terms, clockwise / counterclockwise)
    if multiplier != clockwise - counterclockwise:
        raise AssertionError(multiplier, clockwise - counterclockwise)
    # e^{n * rate} corresponds to (p/q) ** (n * (p - q)).
    base = clockwise / counterclockwise
    for steps in (0, 1, 2, 3):
        scaled = [(steps * coeff, ratio) for coeff, ratio in terms]
        target = [(steps * (clockwise - counterclockwise), base)]
        if not log_sums_equal(scaled, target):
            raise AssertionError("n-step exponent identity failed", steps)


def check_kernel(kernel, expected_law=None):
    """Return 'balance', 'positive', 'infinite', or None when skipped."""
    law = unique_positive_stationary(kernel)
    if law is None:
        if expected_law is not None:
            raise AssertionError("expected a positive stationary law", kernel)
        return None
    if expected_law is not None and law != expected_law:
        raise AssertionError(law, expected_law)
    adjoint = adjoint_kernel(kernel, law)
    balanced = detailed_balance(kernel, law)
    if balanced != (adjoint == kernel):
        raise AssertionError("adjoint equals the kernel iff detailed balance")
    kind, payload = _production(kernel, law, adjoint)
    if kind == "infinite":
        if balanced or payload <= 0:
            raise AssertionError("one-way production was dropped", payload)
        return "infinite"
    terms = payload
    denominator = 1
    for coeff, _ratio in terms:
        denominator = lcm(denominator, coeff.denominator)
    product = _cleared_power(terms, denominator)
    is_zero = product == 1
    if is_zero != log_sums_equal(terms, []):
        raise AssertionError("zero test disagreed with itself")
    if is_zero != balanced:
        raise AssertionError(
            "production vanishes off detailed balance", law, kernel
        )
    if balanced and product != 1:
        raise AssertionError(product)
    if not balanced and product <= 1:
        raise AssertionError("finite production was not positive", product)
    rates = circulant_rates(kernel)
    if rates is not None and rates[0] > 0 and rates[1] > 0:
        _check_circulant_rate(kernel, law, terms)
    if balanced:
        return "balance"
    return "positive"


def _circulant(clockwise: Fraction, counterclockwise: Fraction):
    stay = 1 - clockwise - counterclockwise
    if clockwise < 0 or counterclockwise < 0 or stay < 0:
        raise ValueError("circulant probabilities must lie on the simplex")
    kernel = []
    for state in range(3):
        row = [Fraction(0), Fraction(0), Fraction(0)]
        row[(state + 1) % 3] = clockwise
        row[(state - 1) % 3] = counterclockwise
        row[state] = stay
        kernel.append(tuple(row))
    return tuple(kernel)


def _grid_kernels():
    for denominator in (1, 2, 3):
        rows = []
        for first in range(denominator + 1):
            for second in range(denominator - first + 1):
                third = denominator - first - second
                rows.append(
                    (
                        Fraction(first, denominator),
                        Fraction(second, denominator),
                        Fraction(third, denominator),
                    )
                )
        for left in rows:
            for middle in rows:
                for right in rows:
                    yield (left, middle, right)


def _explicit_kernels():
    # Birth-death chain. Flows balance at (2/7, 3/7, 2/7), not uniform.
    birth_death = (
        (Fraction(1, 2), Fraction(1, 2), Fraction(0)),
        (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),
        (Fraction(0), Fraction(1, 2), Fraction(1, 2)),
    )
    # One-way edges remain after conditioning on a positive stationary law.
    # The adjoint stays row-stochastic; it is not replaced by a substochastic
    # hand construction. The missing reverse edges make production infinite.
    one_way = (
        (Fraction(0), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(0), Fraction(0)),
    )
    examples = (
        (birth_death, (Fraction(2, 7), Fraction(3, 7), Fraction(2, 7))),
        (one_way, (Fraction(2, 5), Fraction(1, 5), Fraction(2, 5))),
        (_circulant(Fraction(1, 2), Fraction(1, 2)), None),
        (_circulant(Fraction(1, 3), Fraction(1, 3)), None),
        (_circulant(Fraction(2, 3), Fraction(1, 3)), None),
        (_circulant(Fraction(1, 2), Fraction(1, 4)), None),
        (_circulant(Fraction(3, 4), Fraction(1, 4)), None),
        (_circulant(Fraction(1, 4), Fraction(1, 2)), None),
        (_circulant(Fraction(1), Fraction(0)), None),
        (_circulant(Fraction(0), Fraction(1)), None),
        (_circulant(Fraction(1, 2), Fraction(0)), None),
    )
    return examples


def main() -> None:
    _check_log_arithmetic()
    counts = {"balance": 0, "positive": 0, "infinite": 0}
    seen = set()
    saw_equal_circulant = False
    saw_unequal_circulant = False
    saw_one_way_circulant = False
    saw_nonuniform_balance = False

    def consider(kernel, expected_law=None):
        nonlocal saw_equal_circulant, saw_unequal_circulant
        nonlocal saw_one_way_circulant, saw_nonuniform_balance
        key = tuple(
            (entry.numerator, entry.denominator)
            for row in kernel
            for entry in row
        )
        kind = check_kernel(kernel, expected_law)
        if kind is None or key in seen:
            return
        seen.add(key)
        counts[kind] += 1
        law = unique_positive_stationary(kernel)
        rates = circulant_rates(kernel)
        if kind == "balance" and law != (Fraction(1, 3),) * 3:
            saw_nonuniform_balance = True
        if rates is None:
            return
        clockwise, counterclockwise = rates
        if clockwise > 0 and counterclockwise > 0 and clockwise != counterclockwise:
            saw_unequal_circulant = True
        if clockwise > 0 and clockwise == counterclockwise:
            saw_equal_circulant = True
        if (clockwise == 0) ^ (counterclockwise == 0):
            saw_one_way_circulant = True

    for kernel, expected in _explicit_kernels():
        consider(kernel, expected)
    for kernel in _grid_kernels():
        consider(kernel)

    if not saw_nonuniform_balance:
        raise AssertionError("detailed-balance chain was not checked")
    if not saw_equal_circulant or not saw_unequal_circulant:
        raise AssertionError("circulant p=q and p!=q were not both checked")
    if not saw_one_way_circulant or counts["infinite"] == 0:
        raise AssertionError("no one-way edge with positive stationary law")
    if counts["positive"] == 0 or counts["balance"] == 0:
        raise AssertionError(counts)
    cases = sum(counts.values())
    print(
        "Checked "
        f"{cases} three-state kernels with a unique positive stationary law. "
        f"{counts['balance']} have zero production under detailed balance, "
        f"{counts['positive']} have positive finite production, and "
        f"{counts['infinite']} one-way kernels have infinite production. "
        "The circulant multiplier of log(p/q) is (p-q)."
    )


if __name__ == "__main__":
    main()
