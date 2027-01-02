"""Exact term IDs, source drift and the separation of executed and observed pins."""

import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

from fep_formal.bridge import ontology_bindings

HERE = Path(__file__).resolve().parent
CLI = HERE / "exchange.py"


def run_review(*args: str, error: str | None = None) -> dict[str, Any]:
    result = subprocess.run(
        [sys.executable, "-B", str(CLI), *args],
        text=True,
        capture_output=True,
        check=False,
        timeout=90,
    )
    if error is not None:
        assert result.returncode == 2 and error in result.stderr, result
        assert not result.stdout
        return {}
    assert result.returncode == 0, result.stderr
    parsed = json.loads(result.stdout)
    assert isinstance(parsed, dict)
    return parsed


def test_offline_lookup_compares_the_shared_execution_pin_to_the_exchange() -> None:
    result = run_review("--term-id", "term-policy", "--example", "overlap-asymmetric")
    source = result["sources"]
    assert source["external_owners_checked"] == 0
    reviewed = "551b942263b2a745f3b5f7d5b46a696cf8393dbf"
    assert (
        source["gnn_crosswalk_revision"] == source["gnn_execution_revision"] == reviewed
    )
    assert (
        source["gnn_comparison_revision"] == "92f9ce9159c9702a7d7019c8a560ac70a32dbad3"
    )
    assert result["vocabulary"] == {
        "declared": 64,
        "reviewed_resolved": 17,
        "comparison_resolved": 17,
        "changes": {},
    }
    for label, variable, target in (
        ("LikelihoodMatrix", "A", "term-likelihood"),
        ("PriorOverHiddenStates", "D", "term-prior"),
    ):
        lookup = ontology_bindings(label=label)
        assert lookup["annotations"] == [
            {"model": "finite", "variable": variable, "label": label}
        ]
        row = lookup["labels"][label]
        assert row["gnn_term_id"] == row["ontology_term_id"] == target
    assert result["certificates"] == 112 and len(result["examples"]) == 8
    assert result["example"]["reports"][1] == {
        "mass": "13/24",
        "posterior": ["3/13", "6/13", "4/13"],
    }
    summary = result["term_coverage"]
    assert (
        summary["terms"],
        summary["mapped"],
        summary["symbols"],
        summary["relationships"],
    ) == (27, 18, 44, 46)
    assert summary["audit_sha256"] is None
    rows = result["term"]["bindings"]
    assert all(r["scope"] and "axioms" not in r for r in rows)
    assert "FEPComposed.PortfolioTarget.average_target" in {r["symbol"] for r in rows}


def test_exchange_term_without_an_exact_mapping_is_never_aliased() -> None:
    result = run_review("--term-id", "term-kullback-leibler-divergence")
    assert result["term"]["bindings"] == []
    assert result["term"]["id"] in result["term_coverage"]["unmapped"]
    assert "term-relative-entropy" not in result["term_coverage"]["unmapped"]


@pytest.mark.parametrize(
    ("option", "message"),
    [
        ("--term-id", "unknown exchange term"),
        ("--example", "unknown exchange example"),
        ("--gnn-root", "supply both roots"),
        ("--ontology-root", "supply both roots"),
    ],
)
def test_invalid_selector_or_partial_roots_stop(option: str, message: str) -> None:
    run_review(option, "absent", error=message)


def test_missing_owner_and_unreadable_audit_do_not_claim_evidence(
    tmp_path: Path,
) -> None:
    run_review(
        "--ontology-root",
        str(tmp_path),
        "--gnn-root",
        str(tmp_path),
        error="missing or uncontained owner",
    )
    invalid = tmp_path / "invalid.json"
    invalid.write_text("[]", encoding="utf-8")
    run_review("--formalism-audit", str(invalid), error="invalid formalism audit")
