"""Check the two selectors by calculating KL plus ambiguity from scratch."""

import json
from decimal import Decimal as D
from decimal import getcontext
from fractions import Fraction as F

getcontext().prec = 75
half = D("0.5")
sensor = ((D(1), D(0)), (D(0), D(1)), (half, half))
actions = ((0, 2), (2, 1))


def forecast(choices):
    x = tuple(
        sum((half for s, a in enumerate(choices) if actions[a][s] == k), D(0))
        for k in range(3)
    )
    p = tuple(
        sum(w * row[i] for w, row in zip(x, sensor, strict=True)) for i in range(2)
    )
    ambiguity = -sum(
        w * v * v.ln() for w, row in zip(x, sensor, strict=True) for v in row if v
    )
    assert sum(x) == sum(p) == 1
    return x, p, ambiguity


models = [forecast(choices) for choices in ((0, 0), (1, 1), (0, 1), (1, 0))]


def margins(shift):
    weights = (D(16), shift.exp())
    pi = tuple(w / sum(weights) for w in weights)

    def cost(x, p, ambiguity):
        return ambiguity + sum(
            v * (v / y).ln() for v, y in zip(p, pi, strict=True) if v
        )

    c0, c1, clear, noisy = [cost(*model) for model in models]
    return tuple(min(c0 - c, c1 - c) for c in (clear, noisy))


def log_bounds(y, n=80):
    # Positive series for ln y at z = (y - 1)/(y + 1).
    z = (y - 1) / (y + 1)
    assert F(0) < z < F(1)
    lower = sum(2 * z ** (2 * i + 1) / (2 * i + 1) for i in range(n))
    return lower, lower + 2 * z ** (2 * n + 1) / ((2 * n + 1) * (1 - z * z))


def check():
    h = D(2).ln()
    j = 3 * D(3).ln() / 4 - h
    onset = D(16).ln()
    tie = 3 * (D(4) / 3).ln()
    assert abs(2 * h - 4 * j - tie) < D("1e-72")
    hl, hu = log_bounds(F(2))
    gl, gu = log_bounds(F(3))
    jl, ju = 3 * gl / 4 - hu, 3 * gu / 4 - hl
    tl, tu = log_bounds(F(4, 3))
    assert 0 < jl < ju < hl / 2
    assert F(863, 1000) < 3 * tl < 3 * tu < F(864, 1000) < 1 < 2 * hl
    assert F(2772, 1000) < 4 * hl < 4 * hu < F(2773, 1000)
    assert models[2][1] == models[3][1] == (half, half)
    assert models[0][1] == (D(".75"), D(".25")) == models[1][1][::-1]
    assert all(
        abs(m[2] - a) < D("1e-72")
        for m, a in zip(models, [h / 2, h / 2, D(0), h], strict=True)
    )
    err = D(0)
    rows = []
    counts = {"loss": 0, "tie": 0, "win": 0}
    for i in range(4203):
        L = [tie, onset][i - 4201] if i >= 4201 else D(i) / 1000
        # The minimum of two affine functions on an interval maximizes
        # at an endpoint or at their intersection.
        probes = [-L, L] + ([onset] if onset <= L else [])
        values = list(zip(*(margins(d) for d in probes), strict=True))
        clear, noisy = [max(v) for v in values]
        witness = margins(min(L, onset))
        for k, m in enumerate((clear, noisy)):
            expected = j + (1 - 2 * k) * h / 2 - max(onset - L, D(0)) / 4
            err = max(err, abs(m - expected), abs(witness[k] - m))
        assert noisy < 0
        assert abs(clear - noisy - h) < D("1e-71")
        if tie == L:
            assert abs(clear) < D("1e-71")
        else:
            assert (clear > 0) == (tie < L)
        counts["tie" if tie == L else "win" if clear > 0 else "loss"] += 1
        if i in [0, 863, 864, 1000, 2772, 2773, 4200, 4201, 4202]:
            rows.append([str(L), str(clear), str(noisy)])
    assert err < D("1e-71")
    assert margins(D(1))[0] > 0 > h / 2 - (onset - 1) / 4
    return {
        "precision": getcontext().prec,
        "prior": (half, half),
        "sensor": sensor,
        "actions": actions,
        "next_outcome_ambiguity": models,
        "J": j,
        "clear_tie": tie,
        "first_plateau": onset,
        "grid_points": 4201,
        "extra_symbolic_points": 2,
        "max_error": err,
        "clear": counts,
        "noisy_losses": 4203,
        "sample_L_clear_noisy": rows,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(check(), default=str, indent=2))
