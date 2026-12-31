"""Exact replay separates arithmetic consistency from experimental identity."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import pytest

from fep_formal.methods import BoundaryProbeError, probes

ROOT = Path(__file__).resolve().parents[1]
EXCHANGE = ROOT / "specs/ontology-bridge/fixtures/formal-exchange.json"


@pytest.fixture
def exchange():
    return json.loads(EXCHANGE.read_bytes())


def _reject_replayable_change(exchange, name, message):
    cases = exchange["examples"]
    # Every supplied product and report still checks for the edited experiment.
    probes._replay_case(cases[name])
    with pytest.raises(BoundaryProbeError, match=message):
        probes._resolution_examples(exchange["convention"], cases)


@pytest.mark.parametrize(
    "experiment, block, key",
    (
        ("revealing-optimum", "fine", "GFE"),
        ("partition-posterior", "coarse_minus_fine", "GFE"),
        ("partition-posterior", "coarse_minus_fine", "EFE"),
        ("partition-mismatch", "fine", "VFE"),
    ),
)
def test_cross_case_comparisons_accept_equivalent_long_products(
    exchange, experiment, block, key
):
    cases = exchange["examples"]
    cert = cases[experiment]["costs"][block][key]
    # log(r²)/(2d) represents exactly the same score as log(r)/d.
    while len(cert["ratio"]) <= 16:
        assert Fraction(cert["ratio"]) != 1 and cert["denominator"] < 500_000
        cert["ratio"] = str(Fraction(cert["ratio"]) ** 2)
        cert["denominator"] *= 2
    result = probes._resolution_examples(exchange["convention"], cases)
    assert result["verified_products"] == 112
    assert result["joint_policy"]["optimal_trial_mass"] == {
        "fine": "3/7",
        "coarse": "3/5",
    }
    with pytest.raises(BoundaryProbeError, match="bounded rational"):
        probes._exact_mass(cert["ratio"])


def test_symmetric_states_do_not_make_the_mismatch_label_interchangeable(exchange):
    case = exchange["examples"]["partition-mismatch"]
    q = case["inputs"]["recognition"]
    q[0], q[1] = q[1], q[0]
    _reject_replayable_change(exchange, "partition-mismatch", "first state")


def test_posterior_recognition_is_checked_against_the_observed_joint(exchange):
    cases = exchange["examples"]
    # Posterior and Predictive still recognize the forecast. It is no
    # longer the posterior inferred from this joint slice.
    for name in ("partition-mismatch", "partition-posterior", "partition-predictive"):
        cases[name]["inputs"]["joint"] = ["1/8", "1/4", "1/8"]
    with pytest.raises(BoundaryProbeError, match="exact recognition"):
        probes._compare_cases(cases)


def test_predictive_control_requires_the_cell_forecast(exchange):
    cases = exchange["examples"]
    cases["partition-predictive"] = cases["partition-posterior"]
    _reject_replayable_change(exchange, "partition-predictive", "cell forecast")


def test_identical_reverse_rows_do_not_hide_an_uncontrolled_trial(exchange):
    exchange["examples"]["overlap-blind"]["inputs"]["candidate"].reverse()
    _reject_replayable_change(exchange, "overlap-blind", "uncontrolled overlap")


def test_matched_point_trials_can_use_either_identical_cell(exchange):
    cases = exchange["examples"]
    for name in ("overlap-blind", "overlap-revealing"):
        cases[name]["inputs"]["candidate"].reverse()
    checked = probes._resolution_examples(exchange["convention"], cases)
    assert checked["verified_products"] == 112


def test_asymmetric_cells_must_overlap_on_a_reachable_state(exchange):
    cases = exchange["examples"]
    cases["overlap-asymmetric"] = cases["partition-posterior"]
    _reject_replayable_change(exchange, "overlap-asymmetric", "overlapping cells")


@pytest.mark.parametrize(
    ("name", "message"),
    [("null-cell", "index 1"), ("overlap-asymmetric", "overlapping cells")],
)
def test_cell_permutations_preserve_products_but_change_the_worked_indices(
    exchange, name, message
):
    inputs = exchange["examples"][name]["inputs"]
    for row in inputs["grouping"]:
        row.reverse()
    inputs["candidate"].reverse()
    _reject_replayable_change(exchange, name, message)


@pytest.mark.parametrize("axis", ["grouping", "channel"])
def test_null_case_requires_both_kinds_of_impossibility(exchange, axis):
    case = exchange["examples"]["null-cell"]
    case["inputs"][axis] = [["1/2", "1/2"], ["1/2", "1/2"]]
    if axis == "grouping":
        case["inputs"]["candidate"] = ["1/2", "1/2"]
    else:
        case["posterior_gain"]["reports"] = [
            {"mass": "1/2", "posterior": ["1", "0"]},
            {"mass": "1/2", "posterior": ["1", "0"]},
        ]
    _reject_replayable_change(exchange, "null-cell", "empty cell and an impossible")


def test_revealing_optimum_preserves_the_preferred_outcome(exchange):
    inputs = exchange["examples"]["revealing-optimum"]["inputs"]
    inputs["candidate"].reverse()
    inputs["preference"].reverse()
    _reject_replayable_change(exchange, "revealing-optimum", "second state")


def test_reversing_only_the_observed_asymmetric_joint_preserves_costs(exchange):
    name = "overlap-asymmetric"
    exchange["examples"][name]["inputs"]["joint"].reverse()
    _reject_replayable_change(exchange, name, "asymmetric posterior")


def test_permuted_reports_keep_the_scores_but_change_the_posterior_query(exchange):
    name = "overlap-asymmetric"
    case = exchange["examples"][name]
    inputs = case["inputs"]
    for row in (
        *inputs["channel"],
        inputs["preference"],
        case["posterior_gain"]["reports"],
    ):
        row[0], row[1] = row[1], row[0]
    _reject_replayable_change(exchange, name, "asymmetric report order")


def test_shifted_blind_control_is_not_the_fair_baseline(exchange):
    cases = exchange["examples"]
    for name in ("overlap-blind", "overlap-revealing"):
        inputs = cases[name]["inputs"]
        inputs.update(joint=["3/8", "1/8"], recognition=["3/4", "1/4"])
        probes._replay_case(cases[name])
    with pytest.raises(BoundaryProbeError, match="fair posterior"):
        probes._resolution_examples(exchange["convention"], cases)


def test_partition_permutation_preserves_the_mismatch_but_moves_the_fair_row(exchange):
    cases = exchange["examples"]
    for name in ("partition-mismatch", "partition-posterior", "partition-predictive"):
        case = cases[name]
        for key in ("joint", "recognition", "prediction", "channel", "grouping"):
            row = case["inputs"][key]
            row[1], row[2] = row[2], row[1]
        for report in case["posterior_gain"]["reports"]:
            row = report["posterior"]
            row[1], row[2] = row[2], row[1]
        probes._replay_case(case)
    with pytest.raises(BoundaryProbeError, match="first two deterministic states"):
        probes._resolution_examples(exchange["convention"], cases)


def test_null_report_does_not_allow_merging_the_observed_states(exchange):
    name = "null-cell"
    exchange["examples"][name]["inputs"].update(
        joint=["1/6", "1/6"], recognition=["1/2", "1/2"], grouping=[["1", "0"]] * 2
    )
    _reject_replayable_change(exchange, name, "empty cell and an impossible")


def test_splitting_a_revealing_state_preserves_zero_costs_within_budget():
    # The first two cells identify the same state. At either resolution
    # the report law equals the preferences and every sensor row is pure.
    def zeros(*labels):
        return {key: {"ratio": "1", "denominator": 1} for key in labels}

    fair = ["1/2", "1/2"]
    case = {
        "inputs": {
            "joint": fair,
            "recognition": fair,
            "prediction": fair,
            "preference": fair,
            "channel": [["1", "0"], ["0", "1"]],
            "grouping": [["1/4096", "4095/4096", "0"], ["0", "0", "1"]],
            "candidate": ["1/8192", "4095/8192", "1/2"],
        },
        "posterior_gain": {
            "reports": [
                {"mass": "1/2", "posterior": ["1", "0"]},
                {"mass": "1/2", "posterior": ["0", "1"]},
            ],
            "mean_kl": {"ratio": "2", "denominator": 1},
        },
        "costs": {
            "fine": zeros("VFE", "EFE", "GFE"),
            "coarse": zeros("VFE", "EFE", "GFE"),
            "coarse_minus_fine": zeros("VFE", "EFE", "GFE"),
            "components": zeros(
                "observed_kl",
                "predictive_information",
                "candidate_information",
                "state_kl_loss",
            ),
        },
    }
    derived = probes._replay_case(case)["derived"]
    assert derived["coarse_prediction"] == case["inputs"]["candidate"]
    assert derived["coarse_sensor"] == [["1", "0"], ["1", "0"], ["0", "1"]]
    case["costs"]["coarse"]["EFE"]["ratio"] = "2"
    with pytest.raises(
        BoundaryProbeError, match=r"coarse\.EFE: exact product mismatch"
    ):
        probes._replay_case(case)


@pytest.mark.parametrize(
    ("weight", "reason"),
    [
        (Fraction(1, 10_000_001), "exponent budget"),
        (Fraction(15_000), "product budget"),
    ],
)
def test_log_products_still_reject_oversized_powers(weight, reason):
    # 2 log 2 = log 4, but the requested expansion exceeds a guard.
    terms = ((2 * weight, Fraction(2)), (-weight, Fraction(4)))
    with pytest.raises(BoundaryProbeError, match=reason):
        probes._check_log_product(terms, {"ratio": "1", "denominator": 1}, "test")


@pytest.mark.parametrize(
    ("total", "last_mass"), [(16384, "2047/4096"), (20000, "2499/5000")]
)
def test_equal_sensor_and_report_masses_cancel_across_columns(total, last_mass):
    # Each row puts eight tickets in the first four columns. Within that
    # block the log terms reduce to 4 log 4 - 4 log 2 per eight tickets.
    # In the other block half the rows are deterministic and half are fair.
    # Both blocks give log(2)/2, so the future cost is log(6) - log(2)/2.
    rest = total - 8
    half = rest // 2
    tickets = [
        [4, 0, 1, 3, rest, 0],
        [0, 4, 1, 3, 0, rest],
        [0, 4, 3, 1, half, half],
        [0, 4, 3, 1, half, half],
    ]
    fair = ["1/4"] * 4
    reports = [
        (f"1/{total}", ["1", "0", "0", "0"]),
        (f"3/{total}", ["0", "1/3", "1/3", "1/3"]),
        (f"1/{total // 2}", ["1/8", "1/8", "3/8", "3/8"]),
        (f"1/{total // 2}", ["3/8", "3/8", "1/8", "1/8"]),
        (last_mass, ["1/2", "0", "1/4", "1/4"]),
        (last_mass, ["0", "1/2", "1/4", "1/4"]),
    ]
    zero = {"ratio": "1", "denominator": 1}
    future = {"ratio": "18", "denominator": 2}
    costs = {"VFE": zero, "EFE": future, "GFE": future}
    case = {
        "inputs": {
            "joint": fair,
            "recognition": fair,
            "prediction": fair,
            "candidate": fair,
            "preference": ["1/6"] * 6,
            "channel": [[str(Fraction(n, total)) for n in row] for row in tickets],
            "grouping": [["1" if i == j else "0" for j in range(4)] for i in range(4)],
        },
        "posterior_gain": {
            "reports": [
                {"mass": mass, "posterior": posterior} for mass, posterior in reports
            ],
            "mean_kl": {"ratio": "2", "denominator": 2},
        },
        "costs": {
            "fine": costs,
            "coarse": costs,
            "coarse_minus_fine": dict.fromkeys(costs, zero),
            "components": {
                "observed_kl": zero,
                "predictive_information": zero,
                "candidate_information": zero,
                "state_kl_loss": zero,
            },
        },
    }
    # At 16,384 tickets the ratio form costs 106,508 units. At 20,000,
    # the joint form also exceeds the 100,000-unit budget by two units.
    derived = probes._replay_case(case)["derived"]
    assert derived["predicted_reports"] == [mass for mass, _ in reports]
    case["posterior_gain"]["mean_kl"]["ratio"] = "3"
    with pytest.raises(
        BoundaryProbeError, match="mutual information: exact product mismatch"
    ):
        probes._replay_case(case)


def test_splitting_reports_preserves_a_revealing_sensor():
    # Every positive likelihood is twice its marginal. Expanding the two
    # separately would retain the rare report's out-of-budget denominator.
    rare = Fraction(1, 10_000_001)
    fair = (Fraction(1, 2),) * 2
    row = (rare, 1 - rare, Fraction(0), Fraction(0))
    terms = probes._information_terms(fair, (row, row[::-1]))
    probes._check_log_product(terms, {"ratio": "2", "denominator": 1}, "test")


def test_joint_masses_can_cancel_across_unequal_state_weights():
    # The reports have masses 2/3 and 1/3. Collecting joint and independent
    # masses leaves (log(1/3) - log(4/15))/3. The equivalent certificate
    # below needs a fivefold larger scale if the state masses are canceled.
    prior = (Fraction(1, 5), Fraction(2, 5), Fraction(2, 5))
    first = (Fraction(1, 3), Fraction(2, 3), Fraction(5, 6))
    channel = tuple((p, 1 - p) for p in first)
    terms = probes._information_terms(prior, channel)
    copies = 4096
    cert = {"ratio": str(Fraction(5, 4) ** copies), "denominator": 3 * copies}
    probes._check_log_product(terms, cert, "test")


@pytest.mark.parametrize(
    ("denominator", "reason"),
    [(10_000_001, "exponent budget"), (16384, "product budget")],
)
def test_information_rejects_when_every_expansion_exceeds_a_guard(denominator, reason):
    rare = Fraction(1, denominator)
    first = (Fraction(1), Fraction(0))
    terms = probes._information_terms((rare, 1 - rare), (first, first[::-1]))
    with pytest.raises(BoundaryProbeError, match=reason):
        probes._check_log_product(terms, {"ratio": "1", "denominator": 1}, "test")
