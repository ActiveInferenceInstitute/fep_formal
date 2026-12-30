"""Independent checks for varying one recognition law at fixed future inputs."""

import json
import subprocess
import sys
from fractions import Fraction as Q
from importlib import import_module
from itertools import pairwise, product
from math import prod
from pathlib import Path

import pytest

from fep_formal.methods.probes import BoundaryProbeError


@pytest.fixture(scope="module")
def reader():
    # Private catalogue fixtures collect tests without these slice-local files.
    return import_module("specs.ontology-bridge.recognition")


@pytest.fixture(scope="module")
def examples(reader):
    return reader.reviewed_exchange()[2]["examples"]


def _kl(a, b, scale):
    assert sum(a) == sum(b) == 1
    assert all((scale * u).denominator == 1 for u in a)
    return prod((u / v) ** int(scale * u) for u, v in zip(a, b, strict=True) if u)


def _loss(case, q, k):
    """Use a difference of two marginal KLs, independent of the decoder."""
    j = tuple(map(Q, case["joint"]))
    p = tuple(v / sum(j) for v in j)
    cells = tuple(zip(*case["grouping"], strict=True))

    def push(a):
        return tuple(
            sum(u * Q(v) for u, v in zip(a, column, strict=True)) for column in cells
        )

    return _kl(q, p, k) / _kl(push(q), push(p), k)


def test_recognition_cli_and_rational_witnesses(reader, examples):
    data = subprocess.check_output(
        [sys.executable, "-B", "-m", reader.__name__],
        cwd=Path(__file__).resolve().parents[1],
        timeout=45,
    )
    report = reader.report()
    assert data == (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    assert report["schema"] == "fep-formal/recognition-range/v1"
    assert report["examples"].keys() == examples.keys()
    verified = report["rational_witnesses"]
    assert examples.keys() - verified.keys() == {
        "null-cell",
        "overlap-revealing",
        "revealing-optimum",
    }
    for name, record in report["examples"].items():
        inputs = examples[name]["inputs"]
        decision = record["strict_reversal"]
        d = record["scale"]
        points = []
        for i, joint in enumerate(map(Q, inputs["joint"])):
            delta = tuple(Q(i == j) for j in range(len(inputs["joint"])))
            points.append(str(_loss(inputs, delta, d)) if joint else None)
        assert record["point_losses"] == points
        top = max(Q(v) for v in points if v)
        assert Q(record["maximum_loss"]) == top
        if name == "overlap-asymmetric":
            assert record["maximizing_states"] == [1] and top**2 == 15**d
        if name == "null-cell":
            assert points == [None, "1"]
        given = record["given"]
        q = tuple(map(Q, inputs["recognition"]))
        assert _loss(inputs, q, d) == Q(given["loss"])
        assert Q(given["loss"]) * Q(given["conditional_entropy"]) == Q(
            given["average_point_loss"]
        )
        fixed = Q(record["trial_range"][1])
        lo, hi = map(Q, record["minimum_range"]["right"])
        if name not in verified:
            assert decision == {"status": "impossible", "loss": None, "direction": None}
            assert top <= min(lo, fixed)
            continue
        assert decision["status"] == "possible"
        interior = Q(decision["loss"])
        assert 1 < interior < top
        assert fixed < interior < lo or hi < interior < fixed
        item = verified[name]
        s = item["scale"]
        q = tuple(map(Q, item["recognition"]))
        loss = _loss(inputs, q, s)
        assert Q(item["loss"]) == loss
        trial = Q(item["trial_gap"])
        left, right = map(Q, item["minimum_gap"])
        for gap, penalty in ((trial, fixed), (left, lo), (right, hi)):
            assert (gap * loss) ** d == penalty**s
        assert trial < 1 < left or right < 1 < trial
        assert (
            (decision["direction"] == "minimum-favors-grouping")
            == (trial > 1)
            == (name == "overlap-blind")
        )


def test_strictness_and_closed_enclosures(reader):
    # The only breakpoints are the bounds, trial and cap. Include the
    # midpoints between distinct breakpoints to probe all open pieces.
    for top, trial, low, high in product(map(Q, range(1, 6)), repeat=4):
        if low > high:
            continue
        result = reader.reversal(top, trial, reader.Interval(low, high))
        knots = sorted({low, high} | {x for x in (trial, top) if low < x < high})
        cases = knots + [(x + y) / 2 for x, y in pairwise(knots)]
        can = {trial != y and min(trial, y) < top for y in cases}
        if can == {True}:
            assert result["status"] == "possible"
            witness = Q(result["loss"])
            assert 1 < witness < top
            assert all((trial - witness) * (y - witness) < 0 for y in cases)
        else:
            assert result["status"] == (
                "impossible" if can == {False} else "unresolved"
            )
            assert result["loss"] is result["direction"] is None
    close = Q(1) + Q(1, 10**80)
    assert (
        reader.reversal(close, Q(1), reader.Interval(close, close))["status"]
        == "possible"
    )
    assert reader.reversal(2, 1, reader.Interval(2, 2))["loss"] == "3/2"
    with pytest.raises(BoundaryProbeError, match="rational penalty"):
        reader.reversal(Q(2), 1.0, reader.Interval(Q(2), Q(2)))
    with pytest.raises(BoundaryProbeError, match="invalid penalty"):
        reader.reversal(Q(2), Q(1), reader.Interval(close, Q(1)))


def test_null_state_can_hide_a_structural_tie(reader):
    thresholds = import_module("specs.ontology-bridge.thresholds")
    case = thresholds.balanced_control(2)
    assert reader.profile(case)["strict_reversal"]["status"] == "impossible"
    # A fifth state is never observed or predicted. The perfect-sensor
    # bijection no longer applies, so only the outer band is available.
    x = case["inputs"]
    for key in ("joint", "recognition", "prediction"):
        x[key].append("0")
    x["channel"].append(x["channel"][0].copy())
    x["grouping"].append(["1", "0"])
    for report in case["posterior_gain"]["reports"]:
        report["posterior"].append("0")
    with pytest.raises(BoundaryProbeError, match="undecided optimized sign"):
        thresholds.thresholds(case)
    profile = reader.profile(case)
    low, high = map(Q, profile["minimum_range"]["left"])
    assert low < 1 < high and profile["strict_reversal"]["status"] == "unresolved"
    assert profile["point_losses"][-1] is None
    x["grouping"][-1] = ["1/121", "120/121"]
    assert reader.profile(case) == profile


def test_observed_law_validation_and_ties(reader, examples):
    case = examples["overlap-blind"]
    for law in (["1", "0"], ["1/2", "1/2"]):
        with pytest.raises(BoundaryProbeError, match="opposite strict signs"):
            reader.witness(case, law)
    with pytest.raises(BoundaryProbeError, match="invalid witness support"):
        reader.witness(examples["null-cell"], ["1", "0"])
    with pytest.raises(BoundaryProbeError, match="witness power budget"):
        reader.witness(case, ["1/121", "120/121"])
    with pytest.raises(BoundaryProbeError, match="exact product mismatch"):
        reader.profile(
            {**case, "inputs": {**case["inputs"], "recognition": ["1", "0"]}}
        )


def test_shared_middle_state_has_no_lower_grouped_minimum(reader):
    reference = import_module("specs.ontology-bridge.reference")
    for swap in (False, True):
        value = reader.profile(reference.overlap(swap=swap))
        factor = str(2 ** value["scale"])
        assert value["point_losses"] == [factor] * 3
        assert value["given"]["conditional_entropy"] == "1"
        assert value["trial_range"] == ["1", factor]
        lo, hi = map(Q, value["minimum_range"]["left"])
        assert (1 < lo <= hi) if swap else (lo == hi == 1)
        assert value["strict_reversal"]["status"] == "impossible"


def test_perfect_report_uses_both_lists_and_ignores_null_cells(reader):
    fair = ["1/2", "1/2"]
    erase = [["1/2", "0", "1/2"], ["0", "1/2", "1/2"]]
    erased = reader.perfect(fair, erase)
    k = erased["scale"]
    assert erased["constant_on_states"] and not erased["constant_on_cells"]
    assert erased["point_losses"] == [str(2 ** (k // 2))] * 2
    assert erased["cell_entropies"] == ["1", "1", str(2**k)]
    assert erased["counterexample_state"] == 0

    pooled = reader.perfect(["1/3", "2/3"], [["1"], ["1"]])
    assert not pooled["constant_on_states"] and pooled["constant_on_cells"]
    assert pooled["point_losses"] == ["27", "27/8"]
    assert pooled["conditional_entropy"] == "27/4"
    assert pooled["counterexample_state"] == 0
    for case in (erased, pooled):
        assert not case["grouped_minimum_never_lower"]

    rows = [["3/4", "1/4", "0"], ["1/4", "3/4", "0"], ["0", "0", "1"]]
    noisy = reader.perfect([*fair, "0"], rows)
    assert noisy["grouped_minimum_never_lower"]
    assert noisy["counterexample_state"] is None
    assert noisy["point_losses"] == noisy["cell_entropies"]
    assert noisy["point_losses"][-1] is None
    assert Q(noisy["conditional_entropy"]) ** 4 == Q(256, 27) ** noisy["scale"]
    rows[-1] = ["1/121", "0", "120/121"]
    assert noisy["grouping"][-1] == ["0", "0", "1"]
    assert reader.perfect([*fair, "0"], rows) == {**noisy, "grouping": rows}
    with pytest.raises(BoundaryProbeError, match="perfect report power budget"):
        reader.perfect(fair, [["1/121", "120/121"], fair])
