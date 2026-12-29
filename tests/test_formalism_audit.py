"""Declaration and axiom audits fail closed independently of topic receipts."""

from __future__ import annotations

import hashlib
import json
import subprocess
from importlib import import_module
from pathlib import Path

import pytest

from fep_formal.catalogue.registry import BODIES
from fep_formal.formal.manifest import FORMAL_MODULES
from fep_formal.verification import formalism_audit

PROJECT_ROOT = Path(__file__).resolve().parents[1]
LEAN_VERSION = (
    "Lean (version "
    + (PROJECT_ROOT / "lean" / "lean-toolchain")
    .read_text()
    .strip()
    .rsplit(":", 1)[-1]
    .lstrip("v")
    + ", x86_64-unknown-linux-gnu, commit fixture, Release)"
)


@pytest.fixture(autouse=True)
def _stable_actual_lean_version(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(
        formalism_audit,
        "_probe_lean_version",
        lambda *_args, **_kwargs: (LEAN_VERSION, ""),
    )


def _complete_axiom_stdout(*, first_axiom: str = "propext") -> str:
    declarations, _ = formalism_audit._declaration_sources(PROJECT_ROOT)
    lines = [
        f"'{declaration}' depends on axioms: [{first_axiom if index == 0 else 'propext'}]"
        for index, declaration in enumerate(declarations)
    ]
    return "\n".join(lines) + "\n"


def test_axiom_parser_accepts_lean_hard_wrapped_output() -> None:
    declaration = "fep_fep012.FEP012.fep012_entropyRegularizedCost_le_expectedCost"
    output = (
        f"'{declaration}' depends on axioms: [propext,\n"
        " Classical.choice,\n"
        " Quot.sound]\n"
    )
    parsed, errors = formalism_audit.parse_axiom_output(output)
    assert errors == ()
    assert parsed == {declaration: ("propext", "Classical.choice", "Quot.sound")}


def test_axiom_parser_preserves_primed_declaration_names() -> None:
    declaration = "FEPComposed.posterior_predictive'"
    output = f"'{declaration}' depends on axioms: [propext]\n"
    parsed, errors = formalism_audit.parse_axiom_output(
        output,
        expected=(declaration,),
    )
    assert parsed == {declaration: ("propext",)}
    assert errors == ()


@pytest.mark.parametrize(
    ("output", "expected_error"),
    [
        (
            (
                "'FEP.a' depends on axioms: [propext]\n"
                "'FEP.a' depends on axioms: [Classical.choice]\n"
            ),
            "duplicate axiom evidence for FEP.a",
        ),
        (
            (
                "'FEP.a' depends on axioms: [propext]\n"
                "'FEP.unknown' does not depend on any axioms\n"
            ),
            "unexpected axiom evidence for FEP.unknown",
        ),
        (
            "'FEP.a' depends on axioms: [propext\n",
            "unterminated axiom list for FEP.a",
        ),
        (
            "'FEP.a' depends on axioms: [propext, ???]\n",
            "malformed axiom name for FEP.a: ???",
        ),
        (
            "'FEP.a' depends on axioms: [propext, propext]\n",
            "duplicate axiom name for FEP.a",
        ),
        (
            "'FEP.a' depends on axioms: [propext, ]\n",
            "malformed axiom name for FEP.a: ",
        ),
    ],
)
def test_axiom_parser_rejects_ambiguous_or_malformed_evidence(
    output: str,
    expected_error: str,
) -> None:
    _, errors = formalism_audit.parse_axiom_output(output, expected=("FEP.a",))
    assert expected_error in errors


def test_axiom_parser_bounds_bad_records_and_continues_after_them() -> None:
    limit = formalism_audit._MAX_AXIOM_RECORD_CHARS
    output = (
        "'" + "x" * limit + "' depends on axioms: [propext]\n"
        "'FEP.long' depends on axioms: [\n" + (" , " * limit) + "]\n"
        "'FEP.unexpected' depends on axioms: [" + "," * 500 + "]\n"
        "'FEP.bad' depends on axioms: [" + "," * 500 + "]\n"
        "'FEP.ok' does not depend on any axioms\n"
    )
    records, errors = formalism_audit.parse_axiom_output(
        output, expected=("FEP.ok", "FEP.long", "FEP.bad")
    )
    assert records == {"FEP.ok": ()}
    assert "oversized axiom evidence line" in errors
    assert "oversized axiom list for FEP.long" in errors
    assert "unexpected axiom evidence for FEP.unexpected" in errors
    assert sum("malformed axiom name" in e for e in errors) == 1
    assert len("".join(errors)) < 512
    _, errors = formalism_audit.parse_axiom_output(
        "\n".join(f"'FEP.{i}' depends on axioms: [,]" for i in range(500))
    )
    assert len(errors) == formalism_audit._MAX_AXIOM_ERRORS + 1
    assert errors[-1] == "additional axiom errors omitted"


def test_native_audit_rejects_duplicate_and_unknown_axiom_records(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    stdout = _complete_axiom_stdout()
    stdout += "'FEP.unknown' depends on axioms: [propext]\n"
    declaration = formalism_audit._declaration_sources(PROJECT_ROOT)[0][0]
    stdout += f"'{declaration}' depends on axioms: [propext]\n"
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
    monkeypatch.setattr(
        formalism_audit,
        "run_process_group",
        lambda *args, **kwargs: subprocess.CompletedProcess(
            args=args[0], returncode=0, stdout=stdout, stderr=""
        ),
    )
    result = formalism_audit.run_formalism_audit(PROJECT_ROOT)
    assert result.complete is False
    assert "duplicate axiom evidence" in result.failure_reason
    assert "unexpected axiom evidence" in result.failure_reason
    assert result.axiom_parse_errors


def test_probe_resolves_primaries_and_prints_evidence_axioms() -> None:
    probe, primary, evidence = formalism_audit.build_formalism_probe(PROJECT_ROOT)
    imports = formalism_audit.formal_module_imports()
    assert probe.startswith(f"module\nimport {imports[0]}\n")
    assert imports[0] == "FepSketches.finite_probability"
    assert imports[-1] == "FepSketches.composed"
    assert imports == tuple(module.lean_module for module in FORMAL_MODULES)
    assert len(primary) == len(BODIES)
    assert "fep_fep009.FEP009.fep009_condIndep_symm" in primary
    assert "FEPComposed.fep002_vfe_compProd_chain_rule" in evidence
    assert "FEPComposed.fep031_zeroBeta_binary_maxEntropy" in evidence
    assert "FEP.ActiveInference.expectedFreeEnergy_eq_risk_add_ambiguity" in evidence
    assert "FEP.InformationGeometry.pullbackMetric_pos" in evidence
    assert probe.count("#check ") == len(set(primary) | set(evidence))
    assert probe.count("#print axioms ") == len(set(primary) | set(evidence))


@pytest.mark.parametrize(
    ("variant", "returncode", "complete", "sorry_ax", "warning_count", "resolved"),
    [
        ("clean", 0, True, False, 0, True),
        ("sorry", 0, False, True, 0, True),
        ("warning", 0, False, False, 1, True),
        ("missing_axioms", 0, False, False, 0, False),
        ("unapproved_axiom", 0, False, False, 0, True),
        ("error", 1, False, False, 0, False),
        ("diagnostic", 0, False, False, 0, False),
    ],
)
def test_native_audit_evaluation_is_fail_closed(
    monkeypatch: pytest.MonkeyPatch,
    variant: str,
    returncode: int,
    complete: bool,
    sorry_ax: bool,
    warning_count: int,
    resolved: bool,
) -> None:
    first_axiom = {
        "sorry": "sorryAx",
        "unapproved_axiom": "Unsafe.customAxiom",
    }.get(variant, "propext")
    stdout = _complete_axiom_stdout(first_axiom=first_axiom)
    if variant == "warning":
        stdout += "audit.lean:1:0: warning: probe warning\n"
    elif variant == "missing_axioms":
        stdout = ""
    elif variant == "error":
        stdout = "unknown constant\n"
    stderr = (
        "probe.lean:2:1: error: compiler diagnostic" if variant == "diagnostic" else ""
    )
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
    monkeypatch.setattr(
        formalism_audit,
        "run_process_group",
        lambda *args, **kwargs: subprocess.CompletedProcess(
            args=args[0], returncode=returncode, stdout=stdout, stderr=stderr
        ),
    )
    result = formalism_audit.run_formalism_audit(PROJECT_ROOT)
    assert result.complete is complete
    if variant == "diagnostic":
        assert stderr in result.failure_reason
    assert result.sorry_ax_detected is sorry_ax
    assert len(result.warnings) == warning_count
    assert result.declaration_count >= len(BODIES)
    assert result.evidence_count >= 2
    assert result.schema_version == 4
    assert len(result.declaration_evidence) == result.declaration_count
    assert all(record.resolved is resolved for record in result.declaration_evidence)
    assert result.declarations_resolved == (result.declaration_count if resolved else 0)


@pytest.mark.parametrize("drift", ["source", "projection"])
def test_native_probe_refuses_drift_while_lean_runs(monkeypatch, drift):
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
    original_digest = formalism_audit._source_digest(PROJECT_ROOT)
    output = _complete_axiom_stdout()

    def changed_during_probe(args, **kwargs):
        if drift == "source":
            monkeypatch.setattr(formalism_audit, "_source_digest", lambda _: "f" * 64)
        else:
            monkeypatch.setattr(
                formalism_audit,
                "formal_projection_drift",
                lambda _: (Path("stale.lean"),),
            )
        return subprocess.CompletedProcess(args, 0, stdout=output, stderr="")

    monkeypatch.setattr(formalism_audit, "run_process_group", changed_during_probe)
    result = formalism_audit.run_formalism_audit(PROJECT_ROOT)
    assert result.returncode == 0 and not result.complete
    assert result.source_sha256 == original_digest
    assert "changed during the audit" in result.failure_reason


def test_missing_lake_is_an_explicit_audit_failure(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: None)
    result = formalism_audit.run_formalism_audit(PROJECT_ROOT)
    assert not result.complete
    assert result.failure_reason == "pinned lake executable is unavailable"


def test_missing_mathlib_revision_is_an_explicit_audit_failure(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
    monkeypatch.setattr(formalism_audit, "_mathlib_revision", lambda *_: "")
    result = formalism_audit.run_formalism_audit(PROJECT_ROOT)
    assert not result.complete
    assert result.failure_reason == (
        "resolved Mathlib revision is unavailable from lake-manifest.json"
    )


def test_lean_version_probe_failure_is_an_explicit_audit_failure(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
    monkeypatch.setattr(
        formalism_audit,
        "_probe_lean_version",
        lambda *_args, **_kwargs: ("", "resolved compiler probe failed"),
    )
    result = formalism_audit.run_formalism_audit(PROJECT_ROOT)
    assert not result.complete
    assert result.failure_reason == "resolved compiler probe failed"


def test_mismatched_lean_version_is_an_explicit_audit_failure(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
    monkeypatch.setattr(
        formalism_audit,
        "_probe_lean_version",
        lambda *_args, **_kwargs: (
            "Lean (version 4.28.0, fixture, Release)",
            "",
        ),
    )
    result = formalism_audit.run_formalism_audit(PROJECT_ROOT)
    assert not result.complete
    assert result.failure_reason == (
        "resolved Lean compiler version does not match the pinned toolchain"
    )


def test_audit_rejects_stale_whole_catalogue_projection(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
) -> None:
    """A same-named stale topic body must fail before any Lean subprocess."""
    aggregate = tmp_path / "lean" / "FepSketches" / "fep_all.lean"
    aggregate.parent.mkdir(parents=True)
    aggregate.write_text("namespace fep_fep001\nend fep_fep001\n", encoding="utf-8")
    monkeypatch.setattr(
        formalism_audit,
        "build_formalism_probe",
        lambda _root: ("", ("fep_fep001.FEP001.primary",), ()),
    )
    monkeypatch.setattr(formalism_audit, "formal_projection_drift", lambda _root: ())
    monkeypatch.setattr(
        formalism_audit, "_declaration_records", lambda *args, **kwargs: ()
    )
    monkeypatch.setattr(
        formalism_audit,
        "run_process_group",
        lambda *args, **kwargs: pytest.fail("Lean must not run against stale bytes"),
    )

    result = formalism_audit.run_formalism_audit(tmp_path)

    assert result.complete is False
    assert result.failure_reason == "whole-catalog Lean projection is stale"


def test_declaration_evidence_records_preserve_semantic_source_roles(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
    monkeypatch.setattr(
        formalism_audit,
        "run_process_group",
        lambda *args, **kwargs: subprocess.CompletedProcess(
            args=args[0], returncode=0, stdout=_complete_axiom_stdout(), stderr=""
        ),
    )

    result = formalism_audit.run_formalism_audit(PROJECT_ROOT)
    records = {record.declaration: record for record in result.declaration_evidence}

    primary = records["fep_fep017.FEP017.fep017_posterior_joint_reconstruction"]
    assert primary.source_roles == ("topic_primary",)
    assert primary.source_ids == ("fep-017",)
    assert primary.formal_module == "FepSketches.families.core_bayesian_mechanics"
    composed = records["FEPComposed.fep002_vfe_compProd_chain_rule"]
    assert composed.source_roles == ("formal_module", "formal_relation")
    assert composed.source_ids == (
        "FepSketches.compositions.core",
        "fep-002->fep-014",
    )
    assert composed.formal_module == "FepSketches.compositions.core"
    pairing = records["FEPComposed.fep038_fisherRao_separation"]
    assert pairing.source_roles == (
        "capability_evidence",
        "formal_module",
        "formal_pairing",
    )
    assert pairing.source_ids == (
        "cap-statistical-manifold",
        "FepSketches.compositions.core",
        "fep-038->fep-018",
    )
    assert pairing.formal_module == "FepSketches.compositions.core"
    foundation = records["FEP.ActiveInference.expectedFreeEnergy_eq_risk_add_ambiguity"]
    assert foundation.source_roles == (
        "capability_evidence",
        "capability_evidence",
        "formal_module",
    )
    assert foundation.formal_module == "FepSketches.active_inference"


@pytest.fixture
def audit_fixture(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> Path:
    """Use simulated compiler output only to exercise the receipt reader."""
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
    monkeypatch.setattr(
        formalism_audit,
        "run_process_group",
        lambda *args, **kwargs: subprocess.CompletedProcess(
            args=args[0], returncode=0, stdout=_complete_axiom_stdout(), stderr=""
        ),
    )
    result = formalism_audit.run_formalism_audit(PROJECT_ROOT)
    return formalism_audit.write_formalism_audit_receipt(
        tmp_path / "formalism-audit.json", result
    )


def test_audit_receipt_validator_recomputes_digest_and_declaration_closure(
    audit_fixture: Path,
) -> None:
    receipt = audit_fixture
    assert formalism_audit.validate_formalism_audit_receipt(receipt, PROJECT_ROOT) == ()

    payload = json.loads(receipt.read_text(encoding="utf-8"))
    payload["source_sha256"] = "0" * 64
    payload["declaration_evidence"].pop()
    receipt.write_text(json.dumps(payload), encoding="utf-8")
    errors = formalism_audit.validate_formalism_audit_receipt(receipt, PROJECT_ROOT)
    assert "receipt source_sha256 does not match canonical owners" in errors
    assert "receipt declaration evidence does not match canonical closure" in errors


def test_linked_audit_joins_only_reviewed_names_and_hashes_validated_bytes(
    audit_fixture: Path,
) -> None:
    replay = import_module("specs.ontology-bridge.replay")
    raw = audit_fixture.read_bytes()
    payload = json.loads(raw)
    result = replay.audit(formalism_audit=audit_fixture)
    evidence = result["formalism_audit"]
    _, index, _ = replay.reviewed_exchange()
    assert evidence["receipt_sha256"] == hashlib.sha256(raw).hexdigest()
    assert evidence["bindings_sha256"] == index["bindings_sha256"]
    assert evidence["source_sha256"] == payload["source_sha256"]
    assert evidence["terms"].keys() == index["links"].keys()
    names = set()
    for key, row in index["links"].items():
        assert evidence["terms"][key] == {
            k: row[k] for k in ("scope", "role", "declarations")
        }
        names.update(row["declarations"])
    assert len(names) == result["declarations"] == 74
    assert evidence["declarations"] == {
        r["declaration"]: r
        for r in payload["declaration_evidence"]
        if r["declaration"] in names
    }
    assert set(evidence["declarations"]) == names
    snapshot, errors = formalism_audit._validated_formalism_audit(
        audit_fixture, PROJECT_ROOT
    )
    assert snapshot is not None and not errors
    audit_fixture.write_bytes(b'{"complete":true}')
    assert replay._linked_evidence(index, snapshot) == evidence
    index["links"]["term-policy"]["declarations"].append("FEP.imaginary")
    index["declaration_count"] += 1
    with pytest.raises(ValueError, match="missing from formalism audit.*FEP.imaginary"):
        replay._linked_evidence(index, snapshot)


def test_empty_receipt_revision_cannot_match_an_unavailable_pin(
    audit_fixture: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    payload = json.loads(audit_fixture.read_bytes())
    payload["mathlib_revision"] = ""
    audit_fixture.write_text(json.dumps(payload), encoding="utf-8")
    monkeypatch.setattr(formalism_audit, "_mathlib_revision", lambda _: "")
    errors = formalism_audit.validate_formalism_audit_receipt(
        audit_fixture, PROJECT_ROOT
    )
    assert "receipt mathlib_revision does not match lake-manifest.json" in errors


def test_audit_rejects_ambiguous_types_unhashable_names_and_hidden_lines(
    audit_fixture: Path,
) -> None:
    payload = json.loads(audit_fixture.read_bytes())
    payload["axiom_policy_version"] = True
    payload["declaration_count"] = float(payload["declaration_count"])
    payload["schema_version"] = 4.0
    payload["verified"] = True
    payload["declaration_evidence"][0]["declaration"] = []
    payload["declaration_evidence"][1]["extra"] = {}
    payload["axiom_output"][0] += "\nignored text"
    audit_fixture.write_text(json.dumps(payload), encoding="utf-8")
    snapshot, errors = formalism_audit._validated_formalism_audit(
        audit_fixture, PROJECT_ROOT
    )
    assert snapshot is None
    assert {
        "receipt axiom_policy_version must be an integer",
        "receipt declaration_count must be an integer",
        "receipt schema_version must be an integer",
        "receipt fields do not match the formalism audit schema",
        "receipt record fields do not match the evidence schema",
        "receipt declaration evidence does not match canonical closure",
        "receipt axiom output is not in canonical form",
    } <= set(errors)


@pytest.mark.parametrize(
    "raw",
    [
        b'{"complete": false, "complete": true}',
        b'{"declaration_evidence": [{"resolved": false, "resolved": true}]}',
        b'{"returncode": NaN}',
        b'{"name": "\xff"}',
        b"[" * 2000,
    ],
)
def test_invalid_audit_bytes_return_structured_errors(
    tmp_path: Path, raw: bytes
) -> None:
    path = tmp_path / "bad.json"
    path.write_bytes(raw)
    errors = formalism_audit.validate_formalism_audit_receipt(path, PROJECT_ROOT)
    assert len(errors) == 1 and errors[0].startswith(
        "cannot read formalism audit receipt"
    )


def test_nested_arrays_cannot_be_a_receipt(tmp_path: Path) -> None:
    path = tmp_path / "nested.json"
    path.write_bytes(b"[" * 2000 + b"]" * 2000)
    errors = formalism_audit.validate_formalism_audit_receipt(path, PROJECT_ROOT)
    # JSON parsers differ in whether they reach the root type check.
    assert errors in (
        ("formalism audit receipt must be a JSON object",),
        ("cannot read formalism audit receipt: JSON nesting exceeds the parser limit",),
    )


def test_audit_input_must_be_regular_and_bounded(tmp_path: Path) -> None:
    target = tmp_path / "large"
    with target.open("wb") as handle:
        handle.truncate(formalism_audit._AUDIT_MAX_BYTES + 1)
    errors = formalism_audit.validate_formalism_audit_receipt(target, PROJECT_ROOT)
    assert len(errors) == 1 and "oversized" in errors[0]
    link = tmp_path / "link"
    link.symlink_to(target)
    for path in (link, tmp_path, tmp_path / "missing"):
        errors = formalism_audit.validate_formalism_audit_receipt(path, PROJECT_ROOT)
        assert len(errors) == 1 and "regular file" in errors[0]


def test_audit_receipt_validator_returns_structured_error_for_incomplete_root(
    tmp_path: Path,
) -> None:
    receipt = tmp_path / "formalism-audit.json"
    receipt.write_text("{}\n", encoding="utf-8")
    incomplete_root = tmp_path / "incomplete-project"
    incomplete_root.mkdir()

    errors = formalism_audit.validate_formalism_audit_receipt(receipt, incomplete_root)

    assert len(errors) == 1
    assert errors[0].startswith("live formalism owners cannot be loaded:")


def test_audit_receipt_validator_rejects_fail_open_evidence_fields(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
    monkeypatch.setattr(
        formalism_audit,
        "run_process_group",
        lambda *args, **kwargs: subprocess.CompletedProcess(
            args=args[0], returncode=0, stdout=_complete_axiom_stdout(), stderr=""
        ),
    )
    result = formalism_audit.run_formalism_audit(PROJECT_ROOT)
    receipt = formalism_audit.write_formalism_audit_receipt(
        tmp_path / "formalism-audit.json", result
    )
    payload = json.loads(receipt.read_text(encoding="utf-8"))
    payload["returncode"] = 1
    payload["warnings"] = ["warning: tampered"]
    payload["lean_toolchain"] = "leanprover/lean4:v0.0.0"
    payload["failure_reason"] = "tampered failure"
    payload["declaration_evidence"][0]["resolved"] = False
    payload["declaration_evidence"][1]["uses_sorry_ax"] = True
    payload["axiom_output"].pop()
    receipt.write_text(json.dumps(payload), encoding="utf-8")

    errors = formalism_audit.validate_formalism_audit_receipt(receipt, PROJECT_ROOT)

    expected = (
        "receipt returncode must be 0",
        "receipt warnings must be empty",
        "receipt lean_toolchain does not match the live pin",
        "receipt declarations_resolved does not match resolved evidence",
        "receipt contains unresolved declaration evidence",
        "receipt declaration evidence reports sorryAx",
        "receipt axiom output does not cover the declaration closure",
        "receipt failure_reason must be empty",
    )
    assert all(message in errors for message in expected), errors


def test_audit_receipt_rejects_unapproved_axiom_even_when_surfaces_agree(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
) -> None:
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
    monkeypatch.setattr(
        formalism_audit,
        "run_process_group",
        lambda *args, **kwargs: subprocess.CompletedProcess(
            args=args[0], returncode=0, stdout=_complete_axiom_stdout(), stderr=""
        ),
    )
    result = formalism_audit.run_formalism_audit(PROJECT_ROOT)
    receipt = formalism_audit.write_formalism_audit_receipt(
        tmp_path / "formalism-audit.json", result
    )
    payload = json.loads(receipt.read_text(encoding="utf-8"))
    declaration = payload["declaration_evidence"][0]["declaration"]
    payload["declaration_evidence"][0]["axioms"] = ["Unsafe.customAxiom"]
    payload["axiom_output"][0] = (
        f"'{declaration}' depends on axioms: [Unsafe.customAxiom]"
    )
    receipt.write_text(json.dumps(payload), encoding="utf-8")

    errors = formalism_audit.validate_formalism_audit_receipt(receipt, PROJECT_ROOT)

    assert f"receipt axioms violate policy for {declaration}" in errors
    assert "receipt axiom output violates the trusted policy" in errors


def test_audit_receipt_validation_rejects_live_projection_drift(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
) -> None:
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
    monkeypatch.setattr(
        formalism_audit,
        "run_process_group",
        lambda *args, **kwargs: subprocess.CompletedProcess(
            args=args[0], returncode=0, stdout=_complete_axiom_stdout(), stderr=""
        ),
    )
    result = formalism_audit.run_formalism_audit(PROJECT_ROOT)
    receipt = formalism_audit.write_formalism_audit_receipt(
        tmp_path / "formalism-audit.json", result
    )
    monkeypatch.setattr(
        formalism_audit,
        "fep_all_projection_drift",
        lambda _root: (PROJECT_ROOT / "lean" / "FepSketches" / "fep_all.lean",),
    )
    monkeypatch.setattr(
        formalism_audit,
        "formal_projection_drift",
        lambda _root: (PROJECT_ROOT / "lean" / "FepSketches" / "composed.lean",),
    )
    monkeypatch.setattr(
        formalism_audit,
        "formal_aggregate_drift",
        lambda _root: (
            PROJECT_ROOT / "src" / "fep_formal" / "formal" / "composed.lean",
        ),
    )

    errors = formalism_audit.validate_formalism_audit_receipt(receipt, PROJECT_ROOT)

    assert "live whole-catalog Lean projection is stale" in errors
    assert "live formal composition aggregate is stale" in errors
    assert "live formal Lean workspace projection is stale" in errors


def test_native_declaration_owner_rejects_unmanifested_topics() -> None:
    with pytest.raises(ValueError, match="no manifested module owner"):
        formalism_audit._declaration_module("fep_fep999.FEP999.invented", {})
    with pytest.raises(ValueError, match="no manifested module owner"):
        formalism_audit._declaration_module("Unowned.invented", {})


@pytest.mark.parametrize("unapproved", [None, "Unsafe.customAxiom", "sorryAx"])
def test_native_semigroup_callsite_checks_unquoted_axiom_names(
    tmp_path, monkeypatch, unapproved
):
    """Exercise the real native-test acceptance path without starting a compiler."""
    import re

    from tests import test_horizon2_markov_semigroup as native

    calls = []

    def captured_output(probe, **kwargs):
        names = re.findall(r"(?m)^#print axioms (\S+)$", probe.read_text())
        assert names
        calls.append(names)
        axioms = ["propext", "Classical.choice", "Quot.sound"]
        if unapproved is not None:
            axioms.append(unapproved)
        output = "\n".join(
            f"'{name}' depends on axioms: [{', '.join(axioms)}]" for name in names
        )
        return subprocess.CompletedProcess([], 0, output, "")

    monkeypatch.setattr(
        native, "lake_executable", lambda **kwargs: "unused-test-compiler"
    )
    monkeypatch.setattr(native, "run_lean_compile_probe", captured_output)
    if unapproved is None:
        native.test_h2_4b_bridge_and_dissipation_use_standard_axioms(tmp_path)
    else:
        with pytest.raises(AssertionError):
            native.test_h2_4b_bridge_and_dissipation_use_standard_axioms(tmp_path)
    assert len(calls) == 1
