"""Check GNN annotation evidence joins without running GNN or FEP code."""

from __future__ import annotations

import hashlib
import json
from importlib import import_module
from pathlib import Path

import pytest

annotations = import_module("specs.ontology-bridge.annotations")
read_trace = import_module("specs.ontology-bridge.read_trace")
ROOT = Path(__file__).resolve().parents[1]
EXPORT = ROOT / "docs/mathematical-positioning"
FINITE = ROOT / "specs/gnn-bridge-p1-finite-spike/gnn-input/FepLeanSymmetricBool.md"
CONTINUOUS = (
    ROOT / "specs/gnn-bridge-p4b-continuous-emission/gnn-input/FepLeanContinuousOU.md"
)


def _pin():
    return hashlib.sha256((EXPORT / "ontology-trace.json").read_bytes()).hexdigest()


def _by_variable(report):
    return {row["variable"]: row for row in report["annotations"]}


def _document(tmp_path, text, name="model.md"):
    path = tmp_path / name
    path.write_text(text, encoding="utf-8")
    return path


def _gnn_root(tmp_path, exchange):
    base = tmp_path / "gnn" / "src" / "gnn" / "ontology"
    base.mkdir(parents=True)
    declared = {}
    for label, target in exchange["gnn"]["declared"].items():
        if label in {"LikelihoodMatrix", "PriorOverHiddenStates"} or target is None:
            declared[label] = {"status": "unresolved", "id": None}
        else:
            declared[label] = {"status": "resolved", "id": target}
    resolved = sum(entry["status"] == "resolved" for entry in declared.values())
    owners = exchange["owners_sha256"]
    bridge = {
        "schema": "active-inference-ontology/gnn-terms/v1",
        "release": "v5",
        "declared": declared,
        "terms": {"placeholder": {}},
        "source": {"sha256": owners["ontology.source.json"]},
        "export": {"sha256": owners["ontology.json"]},
        "counts": {
            "declaredLabels": len(declared),
            "resolvedDeclaredLabels": resolved,
            "unresolvedDeclaredLabels": len(declared) - resolved,
            "terms": 1,
        },
    }
    bridge_raw = (json.dumps(bridge, sort_keys=True) + "\n").encode()
    (base / "active_inference_ontology_terms.json").write_bytes(bridge_raw)
    pin = {
        "repository": "ActiveInferenceInstitute/Active_Inference_Ontology",
        "commit": "8ae7cd4bbf15c62954419ec55d04055c1d828956",
        "release": "v5",
        "path": "GNN/act_inf_ontology_terms.json",
        "schema": bridge["schema"],
        "sha256": hashlib.sha256(bridge_raw).hexdigest(),
        "sourceSha256": owners["ontology.source.json"],
        "exportSha256": owners["ontology.json"],
    }
    (base / "ontology-pin.json").write_text(
        json.dumps(pin, sort_keys=True) + "\n", encoding="utf-8"
    )
    return tmp_path / "gnn"


def test_finite_bridge_document_maps_annotations_to_reviewed_evidence() -> None:
    report = annotations.annotation_evidence(FINITE, EXPORT, expect_sha256=_pin())
    assert report["schema"] == "fep-formal/gnn-annotation-evidence/v1"
    assert report["document"]["name"] == FINITE.name
    assert report["document"]["size"] == FINITE.stat().st_size
    assert (
        report["document"]["sha256"] == hashlib.sha256(FINITE.read_bytes()).hexdigest()
    )
    assert report["counts"] == {
        "annotations": 12,
        "linked": 5,
        "outside-selection": 4,
        "unresolved": 3,
        "absent": 0,
        "not-declared": 0,
        "distinct_declarations": 16,
    }
    rows = _by_variable(report)
    assert rows["A"]["label"] == "LikelihoodMatrix"
    assert rows["A"]["status"] == "linked"
    assert rows["A"]["term_id"] == "term-likelihood"
    assert rows["A"]["role"] == "component"
    assert [row["name"] for row in rows["A"]["declarations"]] == [
        "FEP.ActiveInference.posteriorState_mul_evidence",
        "FEP.DecisionRisk.bayesReverse_joint",
    ]
    assert rows["A"]["declarations"][0]["source_line"] == 194
    assert rows["D"]["term_id"] == "term-prior"
    assert rows["B"]["status"] == "outside-selection"
    assert rows["B"]["term_id"] == "term-transition"
    assert rows["B"]["declarations"] == []
    assert rows["E"]["status"] == "unresolved"
    assert rows["E"]["term_id"] is None
    assert rows["π"]["status"] == "unresolved"


def test_continuous_bridge_document_preserves_unpublished_annotation_gaps() -> None:
    report = annotations.annotation_evidence(CONTINUOUS, EXPORT, expect_sha256=_pin())
    assert report["counts"] == {
        "annotations": 9,
        "linked": 0,
        "outside-selection": 1,
        "unresolved": 2,
        "absent": 0,
        "not-declared": 6,
        "distinct_declarations": 0,
    }
    rows = _by_variable(report)
    assert rows["F"]["status"] == "unresolved"
    assert rows["H"]["status"] == "unresolved"
    assert rows["Q"]["status"] == "not-declared"
    assert rows["t"]["status"] == "outside-selection"
    assert rows["t"]["term_id"] == "term-time"


def test_annotation_statuses_stay_distinct(tmp_path: Path) -> None:
    document = _document(
        tmp_path,
        "## ActInfOntologyAnnotation\n"
        "a=LikelihoodMatrix\n"
        "b=TransitionMatrix\n"
        "c=ExpectedFreeEnergyPerPolicy\n"
        "d=GeneralizedFreeEnergy\n"
        "e=UnknownSpelling\n",
    )
    report = annotations.annotation_evidence(document, EXPORT, expect_sha256=_pin())
    assert [row["status"] for row in report["annotations"]] == [
        "linked",
        "outside-selection",
        "unresolved",
        "absent",
        "not-declared",
    ]
    assert report["counts"] == {
        "annotations": 5,
        "linked": 1,
        "outside-selection": 1,
        "unresolved": 1,
        "absent": 1,
        "not-declared": 1,
        "distinct_declarations": 2,
    }
    assert all(
        row["selected"] for row in report["annotations"] if row["status"] == "linked"
    )
    assert not any(
        row["selected"] for row in report["annotations"] if row["status"] != "linked"
    )


def test_heading_whitespace_comments_and_pi_alias_are_normalized(
    tmp_path: Path,
) -> None:
    document = _document(
        tmp_path,
        "## ActInf Ontology Annotation\n"
        "# leading comment\n"
        "A = LikelihoodMatrix   # inline comment\n"
        "pi=PolicyVector\n",
    )
    report = annotations.annotation_evidence(document, EXPORT, expect_sha256=_pin())
    rows = _by_variable(report)
    assert list(rows) == ["A", "π"]
    assert rows["A"]["status"] == "linked"
    assert rows["π"]["status"] == "unresolved"


@pytest.mark.parametrize(
    ("text", "reason"),
    [
        ("# no annotation section\n", "expected exactly one"),
        (
            "## ActInfOntologyAnnotation\nA=LikelihoodMatrix\n## ActInfOntologyAnnotation\nB=TransitionMatrix\n",
            "expected exactly one",
        ),
        ("## ActInfOntologyAnnotation\n# comment only\n", "empty"),
        (
            "## ActInfOntologyAnnotation\nA=LikelihoodMatrix\nnot-a-mapping\n",
            "malformed",
        ),
        (
            "## ActInfOntologyAnnotation\nA=LikelihoodMatrix\nA=TransitionMatrix\n",
            "duplicate",
        ),
        ("## ActInfOntologyAnnotation\nA=Two Words\n", "invalid"),
        ("## ActInfOntologyAnnotation\n=LikelihoodMatrix\n", "invalid"),
    ],
)
def test_malformed_annotation_sections_are_rejected(
    tmp_path: Path, text: str, reason: str
) -> None:
    document = _document(tmp_path, text)
    with pytest.raises(ValueError, match=reason):
        annotations.annotation_evidence(document, EXPORT, expect_sha256=_pin())


def test_optional_gnn_pin_comparison_reports_stale_unresolved_labels(
    tmp_path: Path,
) -> None:
    exchange = json.loads((EXPORT / "formal-exchange.json").read_bytes())
    root = _gnn_root(tmp_path, exchange)
    report = annotations.annotation_evidence(
        FINITE, EXPORT, expect_sha256=_pin(), gnn_root=root
    )
    pin = report["gnn_pin"]
    assert pin["verified"] is True and pin["errors"] == []
    assert pin["pinned_declared_labels"] == 64
    assert pin["pinned_resolved_labels"] == 15
    assert pin["source_matches_reviewed_exchange"] is True
    assert pin["export_matches_reviewed_exchange"] is True
    assert pin["consistency_counts"] == {"agree": 10, "stale-unresolved": 2}
    stale = [
        row for row in pin["annotation_consistency"] if row["comparison"] != "agree"
    ]
    assert {(row["variable"], row["label"]) for row in stale} == {
        ("A", "LikelihoodMatrix"),
        ("D", "PriorOverHiddenStates"),
    }
    assert all(row["comparison"] == "stale-unresolved" for row in stale)


def test_gnn_pin_comparison_detects_tampered_copy_and_stale_export(
    tmp_path: Path,
) -> None:
    exchange = json.loads((EXPORT / "formal-exchange.json").read_bytes())
    root = _gnn_root(tmp_path, exchange)
    base = root / "src" / "gnn" / "ontology"
    bridge_path = base / "active_inference_ontology_terms.json"
    pin_path = base / "ontology-pin.json"
    bridge = json.loads(bridge_path.read_bytes())
    pin = json.loads(pin_path.read_bytes())
    pin["exportSha256"] = "0" * 64
    bridge["export"]["sha256"] = "0" * 64
    bridge["counts"]["resolvedDeclaredLabels"] = 99
    raw = (json.dumps(bridge, sort_keys=True) + "\n").encode()
    bridge_path.write_bytes(raw)
    pin["sha256"] = hashlib.sha256(raw).hexdigest()
    pin_path.write_text(json.dumps(pin, sort_keys=True) + "\n", encoding="utf-8")
    report = annotations.annotation_evidence(
        FINITE, EXPORT, expect_sha256=_pin(), gnn_root=root
    )
    gnn = report["gnn_pin"]
    assert gnn["verified"] is False
    assert any("counts disagree" in error for error in gnn["errors"])
    assert gnn["export_matches_reviewed_exchange"] is False
    bridge_path.write_bytes(raw + b"\n")
    report = annotations.annotation_evidence(
        FINITE, EXPORT, expect_sha256=_pin(), gnn_root=root
    )
    assert report["gnn_pin"]["verified"] is False
    assert any("SHA-256" in error for error in report["gnn_pin"]["errors"])


def test_annotation_evidence_matches_read_trace_and_cli(tmp_path: Path, capsys) -> None:
    query = read_trace.read_trace(
        EXPORT, expect_sha256=_pin(), label="LikelihoodMatrix"
    )
    report = annotations.annotation_evidence(FINITE, EXPORT, expect_sha256=_pin())
    row = _by_variable(report)["A"]
    linked = query["links"]["term-likelihood"]
    assert row["scope"] == linked["scope"] and row["role"] == linked["role"]
    assert [d["name"] for d in row["declarations"]] == linked["declarations"]
    annotations.main([str(FINITE), str(EXPORT), "--expect-sha256", _pin()])
    parsed = json.loads(capsys.readouterr().out)
    assert parsed == report
    with pytest.raises(SystemExit) as error:
        annotations.main([str(FINITE), str(EXPORT), "--expect-sha256", "0" * 64])
    assert error.value.code == 2
    assert "SHA-256 mismatch" in capsys.readouterr().err


def test_annotation_schema_pins_required_structure() -> None:
    schema = json.loads(
        (
            ROOT / "specs/ontology-bridge/gnn-annotation-evidence-v1.schema.json"
        ).read_bytes()
    )
    assert schema["$schema"] == "https://json-schema.org/draft/2020-12/schema"
    assert (
        schema["properties"]["schema"]["const"]
        == "fep-formal/gnn-annotation-evidence/v1"
    )
    assert set(schema["required"]) <= {
        "schema",
        "document",
        "trace_sha256",
        "exchange_sha256",
        "bindings_sha256",
        "release",
        "gnn_revision",
        "counts",
        "annotations",
        "gnn_pin",
    }
    assert (
        schema["$defs"]["annotation"]["properties"]["status"]["$ref"]
        == "#/$defs/status"
    )
