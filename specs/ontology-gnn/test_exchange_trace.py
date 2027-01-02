"""Exact term IDs, source drift and the separation of executed and observed pins."""

import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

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


def test_offline_lookup_keeps_the_execution_pin_and_the_adoption_distinct() -> None:
    result = run_review("--term-id", "term-policy", "--example", "overlap-asymmetric")
    source = result["sources"]
    assert source["external_owners_checked"] == 0
    assert source["execution_gnn_owners_checked"] == 0
    assert (
        source["gnn_crosswalk_w2_revision"]
        == "16188499178b1c6249eb16315900a8961108b850"
    )
    assert (
        source["gnn_execution_revision"] == "b7b963ea1b88d511f61fd7134e4ff38803668a2a"
    )
    assert (
        len(
            {
                source[k]
                for k in (
                    "gnn_crosswalk_revision",
                    "gnn_crosswalk_w2_revision",
                    "gnn_execution_revision",
                    "gnn_comparison_revision",
                )
            }
        )
        == 4
    )
    vocabulary = result["vocabulary"]
    assert (
        vocabulary["declared"],
        vocabulary["reviewed_resolved"],
        vocabulary["comparison_resolved"],
    ) == (64, 15, 17)
    assert {
        label: (
            row["reviewed_gnn"],
            row["comparison_gnn"],
            [(x["model"], x["variable"]) for x in row["variables"]],
        )
        for label, row in vocabulary["changes"].items()
    } == {
        "LikelihoodMatrix": (None, "term-likelihood", [("finite", "A")]),
        "PriorOverHiddenStates": (None, "term-prior", [("finite", "D")]),
    }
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
    run_review("--execution-root", str(tmp_path), error="execution reader:")
    invalid = tmp_path / "invalid.json"
    invalid.write_text("[]", encoding="utf-8")
    run_review("--formalism-audit", str(invalid), error="invalid formalism audit")
