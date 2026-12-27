"""Independent Decimal examples for FeedbackImpact.lean. Only finite laws."""

import json
from decimal import Decimal as D
from decimal import localcontext

CANDIDATE = (D(".8"), D(".2"), D(0))
REFERENCE = (D(".5"), D(".5"), D(0))
BACKGROUNDS = {
    "regular": REFERENCE,
    "mixed": (D(1), D(0), D(0)),
    "disjoint": (D(0), D(0), D(1)),
}


def relative_entropy(p, q):
    """Direct log ratios. Check domination before using the zero-mass convention."""
    if not p or len(p) != len(q):
        raise ValueError("expected a common nonempty alphabet")
    for law in (p, q):
        if any(not x.is_finite() or x < 0 for x in law) or sum(law) != 1:
            raise ValueError("invalid probability law")
    if any(x and not y for x, y in zip(p, q, strict=True)):
        raise ValueError("support mismatch")
    return sum((x * (x / y).ln() for x, y in zip(p, q, strict=True) if x), D(0))


def response(s, w, p=CANDIDATE, q=REFERENCE):
    """Unlabelled replacement. No coin labels survive aggregation."""
    if not w.is_finite() or not 0 <= w <= 1:
        raise ValueError("replacement probability outside [0,1]")
    relative_entropy(s, s)
    relative_entropy(p, q)

    def blend(r):
        return tuple((1 - w) * x + w * y for x, y in zip(s, r, strict=True))

    return relative_entropy(blend(p), blend(q))


def examples():
    """Estimate derivatives independently using one-sided differences at two scales."""
    with localcontext() as ctx:
        ctx.prec = 72
        d = relative_entropy(CANDIDATE, REFERENCE)
        summary = {}
        for label, s in BACKGROUNDS.items():
            # Closed forms for this ternary example, independent of the path enumerator.
            slope, curvature = {
                "regular": (D(0), D(".36")),
                "mixed": (D(".2") * D(".4").ln() + D(".3"), D(".09")),
                "disjoint": (d, D(0)),
            }[label]
            prev = D(0)
            tol = D("1e-68")
            for i in range(101):
                w = D(i) / 100
                f = response(s, w)
                if not (prev - tol <= f <= w * d + tol and w * slope - tol <= f):
                    raise ArithmeticError("monotonicity or contraction failure")
                if w < 1 and f > w * slope + w * w / (1 - w) * curvature + tol:
                    raise ArithmeticError("mixed bound failure")
                if not curvature and abs(f - w * d) > tol:
                    raise ArithmeticError("linearity failure")
                prev = f
            if prev != d or response(s, D(0)) != 0:
                raise ArithmeticError("endpoint failure")
            h = D("1e-18")
            first, second = response(s, h), response(s, 2 * h)
            estimate = (4 * first - second) / (2 * h)
            accel = (second - 2 * first) / (h * h)
            if abs(estimate - slope) > D("1e-34") or abs(accel - curvature) > D(
                "1e-17"
            ):
                raise ArithmeticError("derivative check failed")
            summary[label] = {
                "slope": slope,
                "curvature": curvature,
                "slope_estimate": estimate,
                "curvature_estimate": accel,
                "fifth": response(s, D(".2")),
                "full": d,
            }
        return summary


if __name__ == "__main__":
    print(json.dumps(examples(), default=str, indent=2))
