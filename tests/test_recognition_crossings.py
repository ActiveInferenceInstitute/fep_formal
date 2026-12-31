"""Check the rays using marginal KLs and a separate logarithm expansion."""

import hashlib
import json
import subprocess
import sys
from copy import deepcopy
from fractions import Fraction as Q
from importlib import import_module
from pathlib import Path

import pytest

from fep_formal.methods.probes import BoundaryProbeError

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "specs/ontology-bridge/fixtures/formal-exchange.json"
TICKS = 10**8
EPS = Q(1, 10**25)

# First ticks in the two enclosing pairs, and all reversing steps out of 128.
ANCHORS = {
    "overlap-asymmetric": (39_042_005, 39_292_348, range(50, 51)),
    "overlap-blind": (0, TICKS, range(1, 128)),
    "partition-mismatch": (48_670_216, 79_870_888, range(63, 103)),
    "partition-posterior": (48_670_216, 79_870_888, range(63, 103)),
    "partition-predictive": (71_240_719, 79_870_888, range(92, 103)),
}
EMPTY = {"null-cell", "overlap-revealing", "revealing-optimum"}


@pytest.fixture(scope="module")
def reader():
    return import_module("specs.ontology-bridge.crossings")


@pytest.fixture(scope="module")
def report(reader):
    return reader.report()


def _reduced(x):
    """Use -log(1-v) on 0 <= v <= 1/2, rounding down after each product.

    The power error stays below two units by contraction. Each summand
    loses less than three units and the tail is at most 2**-120.
    """
    v = (x - 1) / x
    power = 10**36
    total = 0
    for k in range(1, 121):
        power = power * v.numerator // v.denominator
        total += power // k
    return Q(total, 10**36)


def _ln(value):
    x = Q(value)
    assert x > 0
    shift = 0
    while x < 1:
        x *= 2
        shift -= 1
    while x > 2:
        x /= 2
        shift += 1
    return _reduced(x) + shift * _reduced(Q(2))


def _lost(p, cells, q):
    def push(law):
        return tuple(
            sum(w * v for w, v in zip(law, col, strict=True))
            for col in zip(*cells, strict=True)
        )

    def kl(a, b):
        return sum(u * _ln(u / v) for u, v in zip(a, b, strict=True) if u)

    return kl(q, p) - kl(push(q), push(p))


def _root_pair(n, polynomial):
    # These rational endpoints are also checked in AlgebraicRoots.lean.in.
    a, b = Q(n, 10**30), Q(n + 1, 10**30)
    assert 0 < a < b < 1 and polynomial(a) < 0 < polynomial(b)
    return a, b


def _oracle(name):
    """Independently enclose exp(k*y) without a numerical minimization."""
    if name.startswith("partition-"):
        a, b = _root_pair(
            812198440869924696939737855655, lambda z: 4 * z**4 + 2 * z**3 - z - 2
        )

        def factor(z):
            return (1 + z + z**2) ** 4 / (2 * (z + 2) ** 2)

        return 2, factor(a), factor(b)
    if name == "overlap-asymmetric":
        u, w = _root_pair(
            530977063893708400208394451277,
            lambda x: 52488 * x**15 - 36 * x**6 - 27 * x**5 - 2,
        )
        v, z = _root_pair(
            509354087344991832668154347906,
            lambda y: (
                5**5 * 7**7 * y**20 * (7 + 3 * y) ** 3 - 2**13 * 3**20 * (1 - y) ** 23
            ),
        )

        def fine(x):
            return 16 * (27 * x**5) ** 3 / (1 + 27 * x**5 + 54 * x**6) ** 2

        def coarse(y):
            return Q(256, 75) * y**4 * (7 + 3 * y) ** 2

        # Both factors increase. The larger fine factor gives the lower ratio.
        return 3, coarse(v) / fine(w) ** 3, coarse(z) / fine(u) ** 3
    if name == "overlap-revealing":
        return 1, Q(2), Q(2)
    assert name in {"null-cell", "overlap-blind", "revealing-optimum"}
    return 1, Q(1), Q(1)


def _penalties(name, case, given, row):
    fixed = case["costs"]["coarse_minus_fine"]["GFE"]
    trial = given + _ln(fixed["ratio"]) / fixed["denominator"]
    k, a, b = _oracle(name)
    lower, upper = map(Q, row["minimum_penalty"])
    d = row["scale"]
    # Do not round a cost or assume that d is a multiple of k.
    assert 1 <= lower <= upper
    if k > 1:
        # Also test the two exact enclosures checked in Lean. Neither the
        # rounded band nor the independent root factors require logs here.
        n = {2: 2360352651103868096925025989, 3: 1778236494201096822288059532}[k]
        left, right = Q(n, 10**27), Q(n + 1, 10**27)
        assert left <= a <= b <= right
        assert lower**k <= left**d <= right**d <= upper**k
    else:
        assert lower**k <= a**d <= b**d <= upper**k
    # Validate the reported brackets against the actual published interval.
    return trial, _ln(lower) / d, _ln(upper) / d


def test_crossings_cli_bytes_and_exchange(reader, report):
    data = subprocess.check_output(
        [sys.executable, "-B", "-m", reader.__name__], cwd=ROOT, timeout=45
    )
    assert data == (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    assert report["schema"] == "fep-formal/recognition-crossings/v1"
    assert report["exchange_sha256"] == hashlib.sha256(FIXTURE.read_bytes()).hexdigest()
    assert report["ticks"] == TICKS
    assert report["series_terms"] == 26 and report["log_units_per_nat"] == 10**24
    assert report["examples"].keys() == ANCHORS.keys() | EMPTY


def _check_brackets(row, name, loss, penalties):
    trial, lo, hi = penalties
    begin, finish, steps = ANCHORS[name]
    start, end, width = (tuple(map(Q, row[k])) for k in ("start", "end", "width"))
    assert start == (Q(begin, TICKS), Q(begin + (begin != 0), TICKS))
    assert end == (Q(finish, TICKS), Q(finish + (finish != TICKS), TICKS))
    assert width == (end[0] - start[1], end[1] - start[0])
    assert 0 < width[0] <= width[1] <= 1
    bands = [(trial, trial), (lo, hi)]
    if hi < trial:
        bands.reverse()
        assert row["direction"] == "minimum-favors-grouping"
    else:
        assert trial < lo and row["direction"] == "trial-favors-grouping"
    for (a, b), (lower, upper) in zip((start, end), bands, strict=True):
        if a == b:
            assert a in (0, 1)
            assert abs(loss(a) - lower) < EPS and abs(loss(a) - upper) < EPS
        else:
            assert loss(a) + EPS < lower <= upper < loss(b) - EPS

    # No sampled point falls in an uncertainty strip. Check both limits.
    for a, b in ((start[1], end[0]), (start[0], end[1])):
        assert [j for j in range(129) if a < Q(j, 128) < b] == list(steps)


def test_a_loose_asymmetric_interval_does_not_justify_the_crossings(report):
    altered = deepcopy(report)
    altered["examples"]["overlap-asymmetric"]["minimum_penalty"][0] = "1"
    with pytest.raises(AssertionError):
        _check_crossings(altered)


def test_each_crossing_and_all_grid_positions(report):
    _check_crossings(report)


def _check_crossings(report):
    examples = json.loads(FIXTURE.read_bytes())["examples"]
    assert examples.keys() == report["examples"].keys()
    count = 0
    for name, case in examples.items():
        row = report["examples"][name]
        inputs = case["inputs"]
        joint = tuple(map(Q, inputs["joint"]))
        p = tuple(w / sum(joint) for w in joint)
        cells = tuple(tuple(map(Q, c)) for c in inputs["grouping"])
        points = {
            i: _lost(p, cells, tuple(Q(j == i) for j in range(len(p))))
            for i, w in enumerate(p)
            if w
        }
        cap = max(points.values())
        state = min(i for i, value in points.items() if cap - value < EPS)
        assert row["state"] == state
        assert row["shared_cells"] == [
            z
            for z, c in enumerate(cells[state])
            if c and any(j != state and p[j] * r[z] for j, r in enumerate(cells))
        ]
        given = _lost(p, cells, tuple(map(Q, inputs["recognition"])))
        trial, lo, hi = _penalties(name, case, given, row)
        factors = [row["maximum_loss"], row["trial_penalty"]]
        for factor, cost in zip(factors, (cap, trial), strict=True):
            assert abs(_ln(factor) / row["scale"] - cost) < EPS

        def loss(t, p=p, cells=cells, state=state):
            q = tuple((1 - t) * w + t * (j == state) for j, w in enumerate(p))
            return _lost(p, cells, q)

        if name == "overlap-asymmetric":
            # Pushing the fine optimizer through the grouping can give a
            # spurious reversal here even while matching the entire 1/128 grid.
            assert trial < lo <= hi < loss(Q(13, 33)) - EPS

        hits = []
        for j in range(129):
            value = loss(Q(j, 128))
            if trial + EPS < value < lo - EPS or hi + EPS < value < trial - EPS:
                hits.append(j)
        if name in EMPTY:
            assert min(trial, lo) >= cap - EPS
            assert row["status"] == "empty" and not hits
            assert {"start", "end", "width", "direction"}.isdisjoint(row)
        else:
            assert row["status"] == "open" and hits == list(ANCHORS[name][2])
            _check_brackets(row, name, loss, (trial, lo, hi))
        count += len(hits)
    assert count == 219


def test_logarithm_enclosures_and_input_limits(reader):
    assert reader.log_bounds(1) == (0, 0)
    # At most 141 reduced logarithms, each within 361 units of 10**-36.
    error = Q(1, 10**30)
    for x in (Q(2), Q(3, 2), Q(75, 73), Q(2**110, 3), Q(1, 10**42)):
        a, b = reader.log_bounds(x)
        assert a + error < _ln(x) < b - error
        assert b - a <= Q(150, 10**24)
        assert reader.log_bounds(1 / x) == (-b, -a)
    near = 1 + Q(1, 10**30)
    assert reader.log_bounds(near) == (0, Q(1, 10**24))
    for invalid in (0, -1, True, "1", 1.0, 1 << 4096, Q(1, 1 << 4096)):
        with pytest.raises(BoundaryProbeError, match="bounded positive rational"):
            reader.log_bounds(invalid)


def test_sparse_path_ignores_null_pairs_and_absent_cells(reader):
    p = (Q(1, 2), Q(1, 2), Q(0))
    rows = ((Q(1), Q(0)), (Q(1), Q(0)), (Q(0), Q(1)))
    for t, factor in ((Q(0), 1), (Q(1, 2), Q(27, 16)), (Q(1), 16)):
        low, high = reader._loss(p, rows, 0, t)
        assert low <= _ln(factor) / 4 <= high
        assert high - low < Q(1, 10**22)


def test_endpoint_ties_unreachable_thresholds_and_uncertainty(reader):
    # Fair binary posterior with a single cell. At scale four the maximum
    # is 16, and t=1/2 gives the exact interior factor 27/16.
    def loss(t):
        return reader._loss((Q(1, 2),) * 2, ((Q(1),),) * 2, 0, t)

    def interval(x, a, b, scale=4):
        return reader._interval(16, x, reader.Interval(a, b), scale, loss)

    for x, a, b in ((16, 16, 17), (17, 16, 16), (2, 2, 2)):
        assert interval(x, a, b) == {"status": "empty"}
    tied = interval(1, 16, 16)
    included = interval(1, 17, 18)
    assert tied["status"] == "open"
    assert included == {**tied, "status": "upper-included"}
    assert tied["start"] == ["0.00000000"] * 2
    assert tied["end"] == tied["width"] == ["1.00000000"] * 2
    flipped = interval(17, 1, 1)
    assert flipped == {**included, "direction": "minimum-favors-grouping"}
    interior = interval(2, 8, 8)
    assert interior["status"] == "open"
    assert interval(8, 2, 2) == {**interior, "direction": "minimum-favors-grouping"}
    extended = interval(2, 17, 18)
    assert extended["status"] == "upper-included"
    assert extended["start"] == interior["start"] and extended["end"] == tied["end"]
    for key, factor in (("start", 2), ("end", 8)):
        left, right = map(Q, interior[key])
        assert 0 < left < right < 1 and right - left == Q(1, TICKS)
        assert loss(left)[1] < _ln(factor) / 4 < loss(right)[0]

    for x, a, b in (
        (2, 1, 3),
        (16, 1, 2),
        (1, 15, 16),
        (1, 16, 17),
        (1, 15, 17),
        (1, 2, 8),
        (Q(27, 16), 16, 16),
        (2, 2 + Q(1, 10**30), 2 + Q(1, 10**30)),
    ):
        result = interval(x, a, b)
        assert result["status"] == "unresolved"
        assert result.keys() == {"status", "reason"} and result["reason"]
    for scale in (True, 0, 121, Q(4)):
        with pytest.raises(BoundaryProbeError, match="scale"):
            interval(1, 16, 16, scale)
    for invalid in ((True, 2, 2), (1, 0, 1), (1, 3, 2), (1 << 4096, 2, 2)):
        with pytest.raises(BoundaryProbeError, match="penalty"):
            interval(*invalid)


def test_replay_rejects_altered_input(reader):
    case = json.loads(FIXTURE.read_bytes())["examples"]["overlap-blind"]
    changed = deepcopy(case)
    changed["inputs"]["recognition"] = ["1", "0"]
    with pytest.raises(BoundaryProbeError, match="exact product mismatch"):
        reader.path(changed)
    assert reader.path(case)["state"] == 0
