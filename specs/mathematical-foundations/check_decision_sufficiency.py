"""Independent exact decision checks and a floating-point policy example.

Masses in the decision checks have denominator 16 at Y and 32 at Z.
Prices and reverse probabilities use exact fractions.
"""

from fractions import Fraction
from itertools import product
from math import exp, isclose, log

X = Y = A = range(3)
Z = range(2)
PRIORS = ((4, 0, 0), (2, 2, 0), (1, 1, 2), (1, 3, 0))
CHANNELS = (
    ((4, 0, 0), (0, 4, 0), (0, 0, 4)),
    ((3, 1, 0), (1, 3, 0), (0, 4, 0)),
    ((3, 1, 0), (1, 1, 2), (0, 1, 3)),
    ((1, 1, 2),) * 3,
)
LOSSES = (
    ((0, 1, 1), (1, 0, 1), (1, 1, 0)),
    ((1, 0, 0), (0, 1, 0), (0, 0, 1)),
    ((-2, -2, 1), (0, -1, 2), (1, 4, -1)),
    ((1, 2, 3), (2, 2, 4), (-3, 0, -2)),
)


def optimal(rows):
    """Search all deterministic rules directly."""
    return min(
        sum(row[a] for row, a in zip(rows, rule, strict=True))
        for rule in product(range(len(rows[0])), repeat=len(rows))
    )


def decoder_exists(p, k, coarse):
    """Solve for any common reverse channel using two distinct occupied rows."""
    first = next(x for x in X if p[x])
    other = next((x for x in X if p[x] and coarse[x] != coarse[first]), None)
    if other is None:
        return all(k[x] == k[first] for x in X if p[x])
    # With two outputs, K(y|x) is affine in the probability of output zero.
    for y in Y:
        slope = Fraction(k[other][y] - k[first][y], coarse[other][0] - coarse[first][0])
        intercept = k[first][y] - slope * coarse[first][0]
        if min(intercept, intercept + 8 * slope) < 0:
            return False
        if any(p[x] and k[x][y] != intercept + slope * coarse[x][0] for x in X):
            return False
    # Both affine endpoint rows sum to four by normalization at two points.
    return True


def check(p, k, g):
    coarse = [[sum(k[x][y] * g[y][z] for y in Y) for z in Z] for x in X]
    fine = [[p[x] * k[x][y] for x in X] for y in Y]
    merged = [[p[x] * coarse[x][z] for x in X] for z in Z]
    reverse = [
        [
            Fraction(sum(fine[y]) * g[y][z], sum(merged[z]))
            if sum(merged[z])
            else Fraction(sum(fine[y]), 16)
            for y in Y
        ]
        for z in Z
    ]
    local = [0] * len(X)
    tests = [0] * len(X)
    errors = [0] * len(X)
    for x in X:
        residuals = []
        for z in Z:
            price = (
                Fraction(merged[z][x], sum(merged[z]))
                if sum(merged[z])
                else Fraction(p[x], 4)
            )
            residual = [g[y][z] * (fine[y][x] - price * sum(fine[y])) for y in Y]
            residuals.append(residual)
            part = sum(max(0, d) for d in residual)
            before = optimal([(row[x], price * sum(row)) for row in fine])
            after = optimal([(row[x], price * sum(row)) for row in merged])
            if (
                sum(residual)
                or 2 * part != sum(map(abs, residual))
                or part > after - 2 * before
            ):
                raise ArithmeticError("ticket", p, k, g, x, z)
            local[x] += part
            tests[x] += after - 2 * before
        for y in Y:
            decoded = sum(merged[z][x] * reverse[z][y] for z in Z)
            error = 2 * fine[y][x] - decoded
            if error != sum(row[y] for row in residuals):
                raise ArithmeticError("residual", p, k, g, x, y)
            errors[x] += abs(error)
        if errors[x] > 2 * local[x]:
            raise ArithmeticError("row bound", p, k, g, x)
    recoverable = decoder_exists(p, k, coarse)
    if (not any(tests)) != recoverable or (not any(errors)) != recoverable:
        raise ArithmeticError("recovery", p, k, g)

    tight = 0
    for loss in LOSSES:

        def risks(rows, table=loss):
            return [[sum(row[x] * table[x][a] for x in X) for a in A] for row in rows]

        risks_y = risks(fine)
        drop = optimal(risks(merged)) - 2 * optimal(risks_y)
        routed = [
            [
                sum(g[y][z] * (row[a] - min(row)) for y, row in enumerate(risks_y))
                for a in A
            ]
            for z in Z
        ]
        common = all(
            any(
                all(not g[y][z] or row[a] == min(row) for y, row in enumerate(risks_y))
                for a in A
            )
            for z in Z
        )
        if drop != sum(map(min, routed)) or (drop == 0) != common:
            raise ArithmeticError("routed regret", p, k, g, loss)
        bounds = [
            sum((max(row) - min(row)) * cost[x] for x, row in enumerate(loss))
            for cost in (errors, local, tests)
        ]
        if not 0 <= 2 * drop <= bounds[0] <= 2 * bounds[1] <= 2 * bounds[2]:
            raise ArithmeticError("range", p, k, g, loss)
        tight += 0 < drop == bounds[2]
    return recoverable, tight


def check_policy():
    """Recompute EFE as outcome KL plus ambiguity at unit precision."""
    probabilities = []
    for channel in (((1, 0), (0, 1)), ((1, 0, 0), (0, 0.5, 0.5))):
        columns = list(zip(*channel, strict=True))
        preference = [sum(col) / 2 for col in columns]
        weights = []
        for state, prior in (((0.75, 0.25), 3 / 7), ((0.25, 0.75), 4 / 7)):
            outcome = [sum(state[x] * col[x] for x in Z) for col in columns]
            risk = sum(q * log(q / r) for q, r in zip(outcome, preference, strict=True))
            ambiguity = -sum(state[x] * t * log(t) for x in Z for t in channel[x] if t)
            info = -sum(q * log(q) for q in outcome) - ambiguity
            if not isclose(info, -sum(s * log(s) for s in state), abs_tol=1e-14):
                raise ArithmeticError("information")
            weights.append(prior * exp(-risk - ambiguity))
        probabilities.append(weights[1] / sum(weights))
    before, after = probabilities
    if not (
        before > 0.5 > after
        and isclose(before, 4 / 7, rel_tol=1e-14)
        and isclose(log(after / (1 - after)), log(4 / 3) - log(2) / 2, rel_tol=1e-14)
    ):
        raise ArithmeticError("policy", before, after)
    print(f"Unit precision P(true): {before:.10f} -> {after:.10f}")


def check_adjusted_preferences():
    """Compare refined cross-entropy with original for 75 binary forecasts."""
    preference = (0.3, 0.7)
    for split in (0.1, 0.25, 0.5):
        entropy = -split * log(split) - (1 - split) * log(1 - split)
        weights = (preference[0], preference[1] * exp(entropy))
        normalizer = sum(weights)
        refined = (
            weights[0] / normalizer,
            weights[1] * split / normalizer,
            weights[1] * (1 - split) / normalizer,
        )
        for i in range(25):
            p = i / 24
            original = -(1 - p) * log(preference[0]) - p * log(preference[1])
            forecast = (1 - p, p * split, p * (1 - split))
            after = -sum(a * log(b) for a, b in zip(forecast, refined, strict=True))
            if not isclose(after - original, log(normalizer), rel_tol=1e-13):
                raise ArithmeticError("preference adjustment", split, p)
    print("Common preference shift checked on 75 split and forecast pairs.")


if __name__ == "__main__":
    results = [
        check(p, k, g)
        for p, k, g in product(
            PRIORS, CHANNELS, product(((2, 0), (1, 1), (0, 2)), repeat=3)
        )
    ]
    recovered, attained = map(sum, zip(*results, strict=True))
    if not 0 < recovered < len(results) or not attained:
        raise ArithmeticError("missing boundary case")
    print(
        f"{len(results)} experiments, {recovered} recoverable, "
        f"{len(results) * len(X) * len(Z)} tickets, {len(results) * len(LOSSES)} "
        f"three-action comparisons, {attained} positive tight test bounds."
    )
    check_policy()
    check_adjusted_preferences()
