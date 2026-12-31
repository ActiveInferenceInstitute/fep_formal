"""Exact arithmetic for the tiny finite examples in the pinned ontology exchange.

The caller verifies source custody before passing an example. Indices run
state → report and state → cell. The reverse kernel runs cell → state.
A row of zeros is an internal placeholder for an undefined conditional.
"""

from fractions import Fraction as F
from math import lcm
from typing import Any

Vector = list[F]
Matrix = list[Vector]
# Each (weight, argument) contributes weight times the natural log of argument.
Terms = list[tuple[F, F]]


def _require(condition: bool, field: str) -> None:
    if not condition:
        raise ValueError(f"finite exchange mismatch: {field}")


def _fields(value: Any, keys: str) -> dict[str, Any]:
    if not isinstance(value, dict) or value.keys() != set(keys.split()):
        raise ValueError(f"expected fields {keys}")
    return value


def _fraction(token: Any, limit: int) -> F:
    _require(
        isinstance(token, str)
        and 1 <= len(token) <= limit
        and all(c in "0123456789/" for c in token),
        "rational syntax",
    )
    try:
        value = F(token)
    except ZeroDivisionError as error:
        raise ValueError("invalid denominator") from error
    _require(str(value) == token, "canonical rational")
    return value


def _law(raw: Any, size: int | None = None, *, joint: bool = False) -> Vector:
    _require(isinstance(raw, list) and 1 <= len(raw) <= 3, "vector size")
    _require(size is None or len(raw) == size, "vector dimension")
    values = [_fraction(token, 5) for token in raw]
    _require(all(p.denominator <= 100 for p in values), "probability denominator")
    total = sum(values, F(0))
    _require(0 < total <= 1 if joint else total == 1, "mass")
    return values


def _kernel(raw: Any, rows: int, cols: int) -> Matrix:
    _require(isinstance(raw, list) and len(raw) == rows, "kernel height")
    return [_law(row, cols) for row in raw]


def _push(law: Vector, kernel: Matrix) -> Vector:
    return [
        sum((x * y for x, y in zip(law, col, strict=True)), F(0))
        for col in zip(*kernel, strict=True)
    ]


def _reverse(prior: Vector, kernel: Matrix, marginal: Vector) -> Matrix:
    rows = []
    for i, mass in enumerate(marginal):
        weights = [p * row[i] for p, row in zip(prior, kernel, strict=True)]
        _require(sum(weights) == mass, "conditional mass")
        rows.append([x / mass for x in weights] if mass else weights)
    _require(_push(marginal, rows) == prior, "reverse marginal")
    return rows


def _display(row: Vector) -> list[str] | None:
    return list(map(str, row)) if any(row) else None


def _term(terms: Terms, weight: F, top: F, bottom: F) -> None:
    if weight:
        _require(top > 0 and bottom > 0, "positive log support")
        terms.append((weight, top / bottom))


def _kl(law: Vector, reference: Vector) -> Terms:
    terms: Terms = []
    for p, q in zip(law, reference, strict=True):
        _term(terms, p, p, q)
    return terms


def _future(law: Vector, channel: Matrix, pref: Vector) -> Terms:
    """Report risk plus conditional entropy, evaluated on the joint law."""
    report = _push(law, channel)
    terms: Terms = []
    for p, row in zip(law, channel, strict=True):
        for y, a in enumerate(row):
            _term(terms, p * a, report[y], pref[y] * a)
    return terms


def _scores(
    recognition: Vector,
    joint: Vector,
    prediction: Vector,
    candidate: Vector,
    channel: Matrix,
    preference: Vector,
) -> dict[str, Terms]:
    vfe = _kl(recognition, joint)
    return {
        "VFE": vfe,
        "EFE": _future(prediction, channel, preference),
        "GFE": vfe
        + _kl(candidate, prediction)
        + _future(candidate, channel, preference),
    }


def _check(field: str, expected: Any, terms: Terms) -> None:
    """Compare log(ratio)/d with the weighted sum at one exact integer scale."""
    cert = _fields(expected, "ratio denominator")
    d = cert["denominator"]
    _require(type(d) is int and 1 <= d <= 720, field)
    ratio = _fraction(cert["ratio"], 512)
    _require(ratio > 0, field)
    scale = lcm(d, *(w.denominator for w, _ in terms))
    _require(scale <= 720, "log product size")
    product = F(1)
    for weight, argument in terms:
        exponent = weight.numerator * (scale // weight.denominator)
        product *= argument**exponent
    _require(product == ratio ** (scale // d), field)


def verify_example(case: dict[str, Any]) -> dict[str, Any]:
    """Reconstruct both scales and check 14 log certificates and every posterior."""
    _fields(case, "inputs costs posterior_gain")
    raw = _fields(
        case["inputs"],
        "candidate channel grouping joint prediction preference recognition",
    )
    p = _law(raw["prediction"])
    r = _law(raw["candidate"])
    pref = _law(raw["preference"])
    q = _law(raw["recognition"], len(p))
    joint = _law(raw["joint"], len(p), joint=True)
    channel = _kernel(raw["channel"], len(p), len(pref))
    group = _kernel(raw["grouping"], len(p), len(r))
    cells = _push(p, group)
    lift = _reverse(p, group, cells)
    candidate = _push(r, lift)
    _require(sum(candidate) == 1, "candidate on null cell")
    coarse_channel = [_push(row, channel) for row in lift]
    masses = _push(p, channel)
    _require(_push(cells, coarse_channel) == masses, "predictive report marginal")
    _require(
        _push(r, coarse_channel) == _push(candidate, channel),
        "candidate report marginal",
    )
    reports = []
    gain: Terms = []
    for mass, post in zip(masses, _reverse(p, channel, masses), strict=True):
        reports.append({"mass": str(mass), "posterior": _display(post)})
        gain.extend((mass * w, arg) for w, arg in _kl(post, p))
    posterior = _fields(case["posterior_gain"], "reports mean_kl")
    _require(reports == posterior["reports"], "posterior rows")
    _check("mean_kl", posterior["mean_kl"], gain)

    qc, jc = _push(q, group), _push(joint, group)
    fine = _scores(q, joint, p, candidate, channel, pref)
    coarse = _scores(qc, jc, cells, r, coarse_channel, pref)
    delta = {key: coarse[key] + [(-w, arg) for w, arg in fine[key]] for key in fine}
    costs = _fields(case["costs"], "coarse fine coarse_minus_fine components")
    for name, group_scores in (
        ("fine", fine),
        ("coarse", coarse),
        ("coarse_minus_fine", delta),
    ):
        expected = _fields(costs[name], "VFE EFE GFE")
        for key, terms in group_scores.items():
            _check(f"{name}.{key}", expected[key], terms)

    # Independently disintegrate the two KL losses and the two information
    # terms. Overlapping cells require their actual assignment probabilities.
    names = "observed_kl state_kl_loss candidate_information predictive_information"
    components: dict[str, Terms] = {key: [] for key in names.split()}
    for s, row in enumerate(group):
        for c, g in enumerate(row):
            u = r[c] * lift[c][s]
            _term(components["observed_kl"], q[s] * g, q[s] * jc[c], joint[s] * qc[c])
            _term(components["state_kl_loss"], u, u, candidate[s] * g)
            for y, a in enumerate(channel[s]):
                b = coarse_channel[c][y]
                _term(components["candidate_information"], u * a, a, b)
                _term(components["predictive_information"], p[s] * g * a, a, b)
    expected = _fields(costs["components"], names)
    for key, terms in components.items():
        _check(key, expected[key], terms)
    return {
        "reports": reports,
        "lift": [_display(row) for row in lift],
        "certificates": 14,
    }
