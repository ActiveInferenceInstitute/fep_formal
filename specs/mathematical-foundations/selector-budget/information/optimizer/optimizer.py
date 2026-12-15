"""Decimal reference for one fair binary selector. Use with a local decimal context.

Arguments a,b are P(A=1 | S=0) and P(A=1 | S=1), as in the enumeration.
Use their complements for the channel fields in InformationPrice.lean.
"""

from dataclasses import dataclass
from decimal import Decimal as D

ONE, HALF, QUARTER = D(1), D(".5"), D(".25")
THREE_QUARTERS = 1 - QUARTER


def logit(p):
    return p.ln() - (1 - p).ln()


def sigmoid(v):
    if v < 0:
        e = v.exp()
        return e / (1 + e)
    return ONE / (1 + (-v).exp())


def target(v):
    """Nearest attainable forecast. Compare logits before exponentiating."""
    j = D(3).ln()
    if v >= j:
        return THREE_QUARTERS
    if v <= -j:
        return QUARTER
    return sigmoid(v)


def risk(p, v):
    """D(p || sigmoid(v)) without subtracting a probability close to 1."""
    normalizer = (1 + (-abs(v)).exp()).ln()
    return p * (p.ln() + max(-v, 0)) + (1 - p) * ((1 - p).ln() + max(v, 0)) + normalizer


def term(x, y):
    return x * (x / y).ln() if x else D(0)


def kl(p, q):
    if not 0 <= p <= 1 or not 0 < q < 1:
        raise ValueError("invalid binary KL inputs")
    return term(p, q) + term(1 - p, 1 - q)


def physical(a, b):
    """Return forecast, ambiguity and MI by direct enumeration of four cells."""
    if not (0 <= a <= 1 and 0 <= b <= 1):
        raise ValueError("invalid action probabilities")
    joint = (((1 - a) / 2, a / 2), ((1 - b) / 2, b / 2))
    mass = [sum(row[i] for row in joint) for i in (0, 1)]
    h = D(2).ln()
    p = ambiguity = info = D(0)
    for s in (0, 1):
        for i in (0, 1):
            w = joint[s][i]
            p += w * (D(1 - s) if i == s else HALF)
            if i != s:
                ambiguity += w * h
            info += term(w, mass[i] / 2)
    return p, ambiguity, info


@dataclass(frozen=True)
class Solution:
    u: D
    z: D
    a: D
    b: D
    r0: D
    x1: D
    forecast: D
    dual_forecast: D
    slope: D
    lower: D
    cost: D
    gain: D
    width: D
    steps: int


class Selector:
    def __init__(self, price, logit_difference):
        self.t, self.v = D(price), D(logit_difference)
        if not self.t.is_finite() or not self.v.is_finite() or self.t <= 0:
            raise ValueError("positive finite price and finite logit required")
        self.h = D(2).ln()
        self.m = self.h / self.t
        self.k = ((self.m.exp() + (-self.m).exp()) / 2).ln()
        if not 0 < self.k < self.m:
            raise ArithmeticError("raise decimal precision")
        self.cut = D(3).ln() + 2 * self.t * self.k
        self.blind = risk(target(self.v), self.v) + self.h / 2

    def mass(self, u):
        """Monotonically increasing policy mass for u in [-k,k]."""
        a = 1 - (-self.k - u).exp()
        b = 1 - (u - self.k).exp()
        return a / (a + b)

    def dual(self, u):
        return target(self.v + 2 * self.t * u)

    def residual(self, u):
        return self.mass(u) - (D("1.5") - 2 * self.dual(u))

    def evaluate(self, u, width, steps):
        m, k, t, h = self.m, self.k, self.t, self.h
        if not -k <= u <= k:
            raise ValueError("dual argument outside bracket")
        z = self.mass(u)
        tail = (-2 * m).exp()
        r0 = HALF if u == -k else ((-m - u).exp() - tail) / (1 - tail)
        x1 = HALF if u == k else ((u - m).exp() - tail) / (1 - tail)
        if not (0 < r0 <= HALF and 0 < x1 <= HALF):
            raise ArithmeticError("increase precision for posterior targets")
        a, b = 2 * z * x1, 2 * z * (1 - x1)
        p, ambiguity, info = physical(a, b)
        cost = risk(p, self.v) + ambiguity + t * info
        dual_p = self.dual(u)
        z_dual = D("1.5") - 2 * dual_p
        slope = (self.v - logit(dual_p)) / 2 + t * u
        offset = t * ((2 * r0).ln() + (2 * (1 - r0)).ln()) / 2
        lower = risk(dual_p, self.v) + h / 2 + offset + t * z_dual * u
        return Solution(
            u,
            z,
            a,
            b,
            r0,
            x1,
            p,
            dual_p,
            slope,
            lower,
            cost,
            self.blind - cost,
            width,
            steps,
        )

    def solve(self, steps=312):
        if steps < 0:
            raise ValueError("negative iteration count")
        if not self.v:
            return self.evaluate(D(0), D(0), 0)
        if abs(self.v) >= self.cut:
            return self.evaluate(-self.k if self.v > 0 else self.k, D(0), 0)
        lo, hi = -self.k, self.k
        if not self.residual(lo) < 0 < self.residual(hi):
            raise ArithmeticError("cannot separate threshold at this precision")
        for _ in range(steps):
            mid = (lo + hi) / 2
            if self.residual(mid) <= 0:
                lo = mid
            else:
                hi = mid
        return self.evaluate((lo + hi) / 2, hi - lo, steps)
