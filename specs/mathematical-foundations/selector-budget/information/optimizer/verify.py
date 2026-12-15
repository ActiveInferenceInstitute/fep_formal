"""Run with python3 -IB verify.py. Read-only numerical audit, no external packages."""

import json
import sys
from decimal import Decimal as D
from decimal import localcontext
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from optimizer import HALF, Selector, kl, logit, physical, risk

PREC = 145
STEPS = 352
PRICES = ("0.01", "0.25", "1", "2", "1000")
EPS = D("1e-24")
RESIDUALS = {}


def ensure(condition, *values):
    if not condition:
        raise ArithmeticError(*values)


def check(label, value, tolerance=D("1e-88")):
    ensure(value.is_finite() and abs(value) <= tolerance, label, value)
    RESIDUALS[label] = max(RESIDUALS.get(label, D(0)), abs(value))


def entropy(x):
    return -sum(y * y.ln() for y in (x, 1 - x) if y)


def score(a, b, t, v):
    """Independent entropy and log-partition calculation in audit coordinates."""
    z = (a + b) / 2
    p = D(".75") - z / 2
    h = D(2).ln()
    amb = h * (1 + a - b) / 2
    info = entropy(z) - (entropy(a) + entropy(b)) / 2
    return (1 + v.exp()).ln() - p * v - entropy(p) + amb + t * info


def compare(model, x, a, b):
    """Check full primal-minus-dual identity, including skipped zero mass rows."""
    v, t = model.v, model.t
    r, ambiguity, info = physical(a, b)
    direct = risk(r, v) + ambiguity + t * info
    check("independent_cost", direct - score(a, b, t, v))
    z = (a + b) / 2
    mass = D("1.5") - 2 * x.dual_forecast
    posterior = D(0)
    if z:
        posterior += z * kl(a / (2 * z), x.x1)
    if z < 1:
        posterior += (1 - z) * kl((1 - b) / (2 * (1 - z)), x.r0)
    boundary = x.slope * (z - mass)
    rhs = kl(r, x.dual_forecast) + t * posterior + boundary
    check("regret_identity", direct - x.lower - rhs, D("1e-70"))
    ensure(min(boundary, posterior, rhs) >= D("-1e-72"))
    return direct


def audit(t, label, v):
    model = Selector(t, v)
    x = model.solve(STEPS)
    h = model.h
    check("dual_mass", model.residual(x.u))
    check("duality_gap", x.cost - x.lower)
    check("forecast", x.forecast - x.dual_forecast)
    check("channel_mass", (x.a + x.b) / 2 - x.z)
    check("state_balance", (1 - x.z) * x.r0 + x.z * (1 - x.x1) - HALF)
    check("posterior_tilt_1", (1 - x.x1).ln() - x.r0.ln() - x.u - model.m)
    check("posterior_tilt_0", x.x1.ln() - (1 - x.r0).ln() - x.u + model.m)
    check("lean_a", 1 - x.a - 2 * (1 - x.z) * (1 - x.r0))
    check("lean_b", 1 - x.b - 2 * (1 - x.z) * x.r0)
    if abs(v) < model.cut:
        ensure(0 < x.a < x.b < 1 and x.gain > 0)
        check("interior_slope", x.slope)
        check("alpha_stationarity", logit(x.a) - logit(x.z) - x.u + model.m, D("1e-49"))
        check("beta_stationarity", logit(x.b) - logit(x.z) - x.u - model.m, D("1e-49"))
    else:
        ensure(x.a == x.b == x.z == int(v < 0) and x.gain == 0)
    if v == 0:
        w = 1 / (1 + model.m.exp())
        check("neutral", x.a - w)
        check("neutral_gain", x.gain - h / 2 - t * ((1 + (-model.m).exp()) / 2).ln())
    # These include both deterministic state channels, both null actions, three
    # blind mixtures and an asymmetric point. Also test the solution itself.
    for a, b in (
        (D(0), D(0)),
        (D(1), D(1)),
        (D(0), D(1)),
        (D(1), D(0)),
        (HALF, HALF),
        (D(".75"), D(".75")),
        (D(".25"), D(".25")),
        (D(".125"), D(".625")),
        (x.a, x.b),
    ):
        control = compare(model, x, a, b)
        ensure(control + D("1e-85") >= x.cost, t, v, a, b)
    return {
        "price": t,
        "case": label,
        "v": v,
        "cut": model.cut,
        "u": x.u,
        "z": x.z,
        "alpha": x.a,
        "beta": x.b,
        "forecast": x.forecast,
        "cost": x.cost,
        "gain": x.gain,
        "primal_minus_dual": x.cost - x.lower,
        "steps": x.steps,
    }


def grid_audit():
    """Direct four-cell oracle for each probability pair, no stationarity inputs."""
    mesh = 32
    cells = []
    for i in range(mesh + 1):
        for j in range(mesh + 1):
            a, b = D(i) / mesh, D(j) / mesh
            cells.append((a, b, *physical(a, b)))
    records = []
    for price in PRICES:
        t = D(price)
        cut = Selector(t, 0).cut
        for fraction in (D("-.975"), D("-.5"), D(0), HALF, D(".975")):
            v = cut * fraction
            q = 1 / (1 + (-v).exp())
            model = Selector(t, v)
            xs = model.solve(STEPS)
            risks = {kl_p: kl(kl_p, q) for kl_p in {c[2] for c in cells}}
            best, a, b = min(
                (risks[p] + amb + t * info, a, b) for a, b, p, amb, info in cells
            )
            candidate = score(xs.a, xs.b, t, v)
            ensure(candidate <= best + D("1e-90"))
            records.append(
                {
                    "price": t,
                    "v_over_cut": fraction,
                    "grid_a": a,
                    "grid_b": b,
                    "grid_gain": model.blind - best,
                    "gain": model.blind - candidate,
                    "improvement": best - candidate,
                }
            )
    return {"mesh": mesh, "channels_per_case": len(cells), "records": records}


def convergence():
    records = []
    for t in (D(".25"), D(1), D(1000)):
        cut = Selector(t, 0).cut
        for v in (cut * D(".975"), cut - EPS):
            model = Selector(t, v)
            best = model.solve(STEPS)
            for steps in (4, 16, 48, 96, 192, STEPS):
                x = model.solve(steps)
                check("width", x.width - 2 * model.k / D(2) ** steps, D("1e-130"))
                compare(model, x, x.a, x.b)
                ensure(x.lower <= best.cost + D("1e-90"))
                ensure(best.cost <= x.cost + D("1e-90"))
                ensure(abs(x.u - best.u) <= x.width / 2 + D("1e-100"))
                records.append(
                    {
                        "price": t,
                        "v": v,
                        "steps": steps,
                        "width": x.width,
                        "mass_error": abs(model.residual(x.u)),
                        "primal_minus_dual": x.cost - x.lower,
                    }
                )
    return records


def run():
    rows = []
    j = D(3).ln()
    for price in PRICES:
        t = D(price)
        cut = Selector(t, D(0)).cut
        if t == 1:
            check("unit_threshold", cut - (D(75) / 16).ln())
        rows.append(audit(t, "neutral", D(0)))
        for label, v in (
            ("half", cut / 2),
            ("blind boundary", j),
            ("near", D(".975") * cut),
            ("inside", cut - EPS),
            ("critical", cut),
            ("outside", cut + EPS),
            ("anchor", 4 * D(2).ln()),
            ("large", D(1000)),
        ):
            plus, minus = audit(t, label, v), audit(t, label, -v)
            rows.extend([plus, minus])
            for k1, k2 in (
                ("alpha", "beta"),
                ("beta", "alpha"),
                ("forecast", "forecast"),
            ):
                check("complement", plus[k1] + minus[k2] - 1)
            check("gain_symmetry", plus["gain"] - minus["gain"])
    grid = grid_audit()
    ladder = convergence()
    return {
        "precision": PREC,
        "bisections": STEPS,
        "threshold_offset": EPS,
        "python": sys.version.split()[0],
        "sha256": {
            f: sha256((HERE / f).read_bytes()).hexdigest()
            for f in ("optimizer.py", "verify.py")
        },
        "max_abs_residual": RESIDUALS,
        "cases": rows,
        "direct_enumeration": grid,
        "convergence": ladder,
    }


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = PREC
        print(json.dumps(run(), indent=2, default=str))
