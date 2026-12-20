"""Independent checks of finite-to-continuous EFE on the unit interval.

Only the standard library is used. Continuous values use antiderivatives.
Finite values use outcome KL plus conditional entropy, a second route to EFE.
"""

from math import exp, fsum, isclose, log

TOL = 5e-12


def close(x, y):
    if not isclose(x, y, rel_tol=0, abs_tol=TOL):
        raise ArithmeticError(x, y)


def bound(error, maximum):
    if not abs(error) <= maximum + TOL:
        raise ArithmeticError(error, maximum)


def cost(c, d):
    """Exact integral of -f_c log f_d, where f_c(x) = 1+c(2x-1)."""
    if not (abs(c) < 1 and abs(d) < 1):
        raise ValueError(
            "The positive-density family requires slopes below 1 in magnitude"
        )
    if d == 0:
        return 0.0

    def primitive(t):
        return (
            (c / d) * t**2 * (log(t) / 2 - 0.25) + (1 - c / d) * t * (log(t) - 1)
        ) / (2 * d)

    return primitive(1 - d) - primitive(1 + d)


def continuous(rows, q, w):
    x, y = rows
    m = w * x + (1 - w) * y
    information = cost(m, m) - w * cost(x, x) - (1 - w) * cost(y, y)
    return cost(m, q) - information, information, m


def cells(level, unequal):
    """For unequal partitions, split every right-half cell once more."""
    n = 2**level
    for offset, count in [(0, n), (0.5, 2 * n if unequal else n)]:
        h = 0.5 / count
        for i in range(count):
            yield offset + (i + 0.5) * h, h


def entropy(p):
    return -fsum(x * log(x) for x in p)


def kl(p, q):
    return fsum(x * log(x / y) for x, y in zip(p, q, strict=True))


def finite(rows, q, w, mesh):
    def hist(c):
        # Exact cell integration for an affine density.
        return [h * (1 + c * (2 * x - 1)) for x, h in mesh]

    p, r = (hist(c) for c in rows)
    m = [w * x + (1 - w) * y for x, y in zip(p, r, strict=True)]
    pref = hist(q)
    for law in (p, r, m, pref):
        close(fsum(law), 1)
    ambiguity = w * entropy(p) + (1 - w) * entropy(r)
    information = entropy(m) - ambiguity
    raw = kl(m, pref) + ambiguity
    volume = fsum(x * log(h) for x, (_, h) in zip(m, mesh, strict=True))
    averages = [x / h for x, (_, h) in zip(pref, mesh, strict=True)]
    z = fsum(averages)
    normalized = kl(m, [x / z for x in averages]) + ambiguity
    close(normalized - log(z), raw + volume)
    close(information, w * kl(p, m) + (1 - w) * kl(r, m))
    return raw, volume, information


def odds(scores, gamma):
    weights = [p * exp(-gamma * s) for p, s in zip((11, 10), scores, strict=True)]
    x, y = (v / fsum(weights) for v in weights)
    return log(x / y)


def slope_bound(c):
    return 2 * abs(c) / (1 - abs(c))


def check_family(rows, q, policies, unequal):
    targets = [continuous(rows, q, w) for w in policies]
    width = max(slope_bound(c) for c in rows)
    for level in range(10):
        mesh = list(cells(level, unequal))
        h = 2 ** (-1 - level)
        err = (slope_bound(q) + 2 * width) * h
        raw, adjusted, true = [], [], []
        for w, (g, info, m) in zip(policies, targets, strict=True):
            r, v, i = finite(rows, q, w, mesh)
            close(v, log(h) - (0.5 + m / 4) * log(2) * unequal)
            bound(i - info, 2 * width * h)
            bound(r + v - g, err)
            raw.append(r)
            adjusted.append(r + v)
            true.append(g)
        for gamma in (-0.5, 0.0, 1.0, 2.5):
            bound(odds(adjusted, gamma) - odds(true, gamma), 2 * abs(gamma) * err)
            shift = -gamma * unequal * (targets[0][2] - targets[1][2]) * log(2) / 4
            close(odds(raw, gamma) - odds(adjusted, gamma), shift)
    return odds(raw, 1), odds(adjusted, 1), odds(true, 1)


def main():
    families = [
        ((0.75, -0.75), 0, (5 / 6, 1 / 6)),
        ((0.75, -0.5), 0.5, (0.8, 0.35)),
        ((-0.25, 0.625), -0.5, (0, 1)),
        ((0.5, 0.5), -0.75, (0.75, 0.25)),
    ]
    for family in families:
        for unequal in (False, True):
            raw, adjusted, truth = check_family(*family, unequal)
            if family == families[0] and unequal:
                close(truth, log(1.1))
                close(raw - adjusted, -log(2) / 4)
                if not raw < 0 < adjusted:
                    raise ArithmeticError(
                        "expected the unequal cells to reverse the raw odds"
                    )
                print(
                    f"Log odds at level 9: raw {raw:.9f}, corrected {adjusted:.9f}, limit {truth:.9f}"
                )
    print(
        "80 partitions across four families, 160 policy scores, 320 log-odds comparisons"
    )


if __name__ == "__main__":
    main()
