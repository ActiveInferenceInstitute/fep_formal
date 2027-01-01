"""Replay the eight generated finite examples and reject a changed certificate."""

from __future__ import annotations

import json
from collections.abc import Callable
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest

HERE = Path(__file__).resolve().parent
EXAMPLES = json.loads(
    (HERE.parent / "ontology-bridge/fixtures/formal-exchange.json").read_bytes()
)["examples"]
Verify = Callable[[dict[str, Any]], dict[str, Any]]

PARTITION = [["1/2", "1/2", "0"], ["0", "0", "1"]]
OVERLAP = [["1/2", "1/2"], ["1/2", "1/2"]]
LIFTS = {
    "null-cell": [["1", "0"], None],
    "overlap-asymmetric": [["2/3", "1/3", "0"], ["0", "1/5", "4/5"]],
    "overlap-blind": OVERLAP,
    "overlap-revealing": OVERLAP,
    "partition-mismatch": PARTITION,
    "partition-posterior": PARTITION,
    "partition-predictive": PARTITION,
    "revealing-optimum": [["1", "0"], ["0", "1"]],
}
CERTIFICATES = [
    *(
        ("costs", group, score)
        for group in ("fine", "coarse", "coarse_minus_fine")
        for score in ("EFE", "GFE", "VFE")
    ),
    *(
        ("costs", "components", name)
        for name in (
            "candidate_information",
            "observed_kl",
            "predictive_information",
            "state_kl_loss",
        )
    ),
    ("posterior_gain", "mean_kl"),
]


@pytest.fixture
def verify(monkeypatch: pytest.MonkeyPatch) -> Verify:
    monkeypatch.syspath_prepend(str(HERE))
    from finite_scores import verify_example

    return verify_example


def test_complete_exchange_roster() -> None:
    assert EXAMPLES.keys() == LIFTS.keys()
    assert len(CERTIFICATES) == 14


@pytest.mark.parametrize("name", LIFTS)
def test_exact_report_and_lift_rows(verify: Verify, name: str) -> None:
    case = EXAMPLES[name]
    result = verify(deepcopy(case))
    assert result["certificates"] == 14
    assert result["reports"] == case["posterior_gain"]["reports"]
    assert result["lift"] == LIFTS[name]


def test_asymmetric_channel_and_empty_report(verify: Verify) -> None:
    asymmetric = verify(deepcopy(EXAMPLES["overlap-asymmetric"]))
    assert asymmetric["reports"] == [
        {"mass": "1/8", "posterior": ["1", "0", "0"]},
        {"mass": "13/24", "posterior": ["3/13", "6/13", "4/13"]},
        {"mass": "1/3", "posterior": ["0", "0", "1"]},
    ]
    null = verify(deepcopy(EXAMPLES["null-cell"]))
    assert null["reports"][1] == {"mass": "0", "posterior": None}
    assert null["lift"][1] is None


def test_equivalent_log_ratios_and_a_near_miss(verify: Verify) -> None:
    case = deepcopy(EXAMPLES["overlap-blind"])
    cert = case["costs"]["coarse_minus_fine"]["GFE"]
    assert cert == {"ratio": "4", "denominator": 2}
    # log(8)/3 equals log(4)/2. Altering the ratio by 10^-20 changes the cost.
    cert.update(ratio="8", denominator=3)
    assert verify(deepcopy(case))["certificates"] == 14
    cert["ratio"] = str(8 + Fraction(1, 10**20))
    with pytest.raises(ValueError):
        verify(case)


@pytest.mark.parametrize("path", CERTIFICATES, ids=[".".join(p) for p in CERTIFICATES])
@pytest.mark.parametrize("field", ["ratio", "denominator"])
def test_rejects_each_changed_log_certificate(
    verify: Verify, path: tuple[str, ...], field: str
) -> None:
    case = deepcopy(EXAMPLES["overlap-asymmetric"])
    certificate = case
    for key in path:
        certificate = certificate[key]
    # Keep the replacement well-formed, positive and numerically different.
    assert certificate["ratio"] != "1"
    if field == "ratio":
        certificate[field] = str(2 * Fraction(certificate[field]))
    else:
        certificate[field] += 1
    with pytest.raises(ValueError):
        verify(case)


def test_rejects_wrong_but_normalized_reports(verify: Verify) -> None:
    case = deepcopy(EXAMPLES["overlap-asymmetric"])
    reports = case["posterior_gain"]["reports"]
    reports[0]["mass"], reports[1]["mass"] = "1/4", "5/12"
    with pytest.raises(ValueError):
        verify(case)

    case = deepcopy(EXAMPLES["overlap-asymmetric"])
    case["posterior_gain"]["reports"][1]["posterior"] = ["6/13", "3/13", "4/13"]
    with pytest.raises(ValueError):
        verify(case)

    case = deepcopy(EXAMPLES["null-cell"])
    case["posterior_gain"]["reports"][1]["posterior"] = ["1", "0"]
    with pytest.raises(ValueError):
        verify(case)


@pytest.mark.parametrize(
    ("name", "mass"),
    [
        ("prediction", ["1/4", "1/4", "1/4"]),
        ("candidate", ["-1/4", "5/4"]),
        ("joint", ["1/2", "1/2", "1/4"]),
        ("recognition", ["1/2", "1/2", "1/2"]),
        ("preference", ["1/2", "1/3", "0"]),
        ("channel", [["1/2", "1", "0"], ["0", "1", "0"], ["0", "1/3", "2/3"]]),
        ("grouping", [["1", "0"], ["1/2", "0"], ["0", "1"]]),
    ],
)
def test_rejects_invalid_probability_mass(
    verify: Verify, name: str, mass: list[str] | list[list[str]]
) -> None:
    case = deepcopy(EXAMPLES["overlap-asymmetric"])
    case["inputs"][name] = mass
    with pytest.raises(ValueError):
        verify(case)


def test_rejects_candidate_on_a_null_cell(verify: Verify) -> None:
    case = deepcopy(EXAMPLES["null-cell"])
    case["inputs"]["candidate"] = ["1/2", "1/2"]
    with pytest.raises(ValueError):
        verify(case)
