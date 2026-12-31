"""Declaration and axiom audits fail closed independently of topic receipts."""

from __future__ import annotations

import hashlib
import json
import os
import py_compile
import subprocess
import sys
from importlib import import_module
from pathlib import Path
from types import SimpleNamespace

import pytest

from fep_formal.catalogue.registry import BODIES
from fep_formal.formal import declarations, manifest, projection
from fep_formal.formal.manifest import FORMAL_MODULES
from fep_formal.verification import formalism_audit
from tests._support.lake import lake_executable
from tests._support.lean_runner import run_lean_compile_probe

pytest_plugins = ["tests._support.catalogue_project"]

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
def _stable_native_prerequisites(
    monkeypatch: pytest.MonkeyPatch, request: pytest.FixtureRequest
) -> None:
    if request.node.get_closest_marker("serial_lean"):
        return
    monkeypatch.setattr(formalism_audit, "_check_mathlib_built", lambda _: (True, ""))
    monkeypatch.setattr(
        formalism_audit,
        "_probe_lean_version",
        lambda *_args, **_kwargs: (LEAN_VERSION, ""),
    )


def _copy_audit_python_owners(root: Path) -> None:
    """Keep import parity active even in the reduced Lean fixtures."""
    for relative in formalism_audit._DIGEST_PATHS:
        if relative.endswith(".py"):
            target = root / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes((PROJECT_ROOT / relative).read_bytes())


@pytest.fixture
def small_workspace(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """A Lean core project with one transitive proof and a real projection."""
    _copy_audit_python_owners(tmp_path)
    lean = tmp_path / "lean"
    lean.mkdir()
    (lean / "lean-toolchain").write_bytes(
        (PROJECT_ROOT / "lean/lean-toolchain").read_bytes()
    )
    (lean / "lakefile.lean").write_text(
        "import Lake\nopen Lake DSL\npackage FepSketches\n"
        "lean_lib FepSketches where\n  globs := #[.andSubmodules `FepSketches]\n",
        encoding="utf-8",
    )
    lock = json.loads((PROJECT_ROOT / "lean/lake-manifest.json").read_bytes())
    lock["packages"] = []
    (lean / "lake-manifest.json").write_text(json.dumps(lock), encoding="utf-8")

    # Keep the real source scanner, projection, aggregate, probe and receipt.
    # This fixture uses only Lean core and has no catalogue or Mathlib.
    modules = tuple(
        row
        for row in FORMAL_MODULES
        if row.resource in {"compositions/core.lean", "composed.lean"}
    )
    for owner in (manifest, declarations, projection):
        monkeypatch.setattr(owner, "FORMAL_MODULES", modules)
    monkeypatch.setattr(
        formalism_audit, "load_theorem_maturity", lambda _: SimpleNamespace(records=())
    )
    monkeypatch.setattr(
        formalism_audit,
        "load_formalism_graph",
        lambda _: SimpleNamespace(capabilities=(), edges=()),
    )
    monkeypatch.setattr(formalism_audit, "BODY_MODULE_MANIFEST", ())
    monkeypatch.setattr(formalism_audit, "fep_all_projection_drift", lambda _: ())
    monkeypatch.setattr(formalism_audit, "_mathlib_revision", lambda _: "a" * 40)
    monkeypatch.setattr(formalism_audit, "_check_mathlib_built", lambda _: (True, ""))
    monkeypatch.setattr(
        formalism_audit, "formal_module_imports", lambda: ("FepSketches.composed",)
    )
    source = tmp_path / "src/fep_formal/formal/compositions/core.lean"
    source.parent.mkdir(parents=True)
    source.write_text(
        "module\n\n@[expose] public section\n\nnamespace FEPComposed\n"
        "theorem cached : (0 : Nat) = 0 := Eq.refl 0\nend FEPComposed\n",
        encoding="utf-8",
    )
    projection.write_formal_aggregate(tmp_path)
    projection.write_formal_projections(tmp_path)
    return tmp_path


@pytest.mark.serial_lean
def test_audit_rejects_an_unmanifested_transitive_proof(
    small_workspace: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    lake_executable()
    root = small_workspace
    helper = root / "lean/FepSketches/LocalHelper.lean"
    helper.write_text(
        "module\n\n@[expose] public section\n"
        "theorem helperZero : (0 : Nat) = 0 := Eq.refl 0\n",
        encoding="utf-8",
    )
    source, _ = projection.formal_projection_pairs(root)[0]
    text = source.read_text(encoding="utf-8").replace(
        "module\n", "module\npublic import FepSketches.LocalHelper\n", 1
    )
    source.write_text(text.replace("Eq.refl 0", "helperZero"), encoding="utf-8")
    projection.write_formal_projections(root)
    assert projection.formal_projection_drift(root) == ()

    # Reproduce the old acceptance path with a real Lake build. The probe
    # imports only composed, and the helper has no digest entry of its own.
    with monkeypatch.context() as legacy:
        legacy.setattr(formalism_audit, "_local_import_error", lambda _: "")
        previous = formalism_audit.run_formalism_audit(root)
    assert previous.complete, previous.failure_reason
    receipt = formalism_audit.write_formalism_audit_receipt(
        root / "audit.json", previous
    )
    monkeypatch.setattr(
        formalism_audit,
        "find_executable",
        lambda *_: pytest.fail("reject unmanifested imports before loading Lake"),
    )
    for present in (True, False):
        if not present:
            helper.unlink()
        assert formalism_audit._source_digest(root) == previous.source_sha256
        result = formalism_audit.run_formalism_audit(root)
        assert not result.complete and result.declarations_resolved == 0
        assert "FepSketches.compositions.core" in result.failure_reason
        assert "unmanifested Lean module" in result.failure_reason
        assert "FepSketches.LocalHelper" in result.failure_reason
        assert formalism_audit.validate_formalism_audit_receipt(receipt, root) == (
            result.failure_reason,
        )


@pytest.mark.parametrize(
    "header",
    [
        "module\nimport all FepSketches.LocalHelper",
        "module\npublic meta import /- comment -/ FepSketches.LocalHelper",
        "module import FepSketches.LocalHelper",
    ],
)
def test_audit_rejects_unowned_or_unsupported_imports_before_lake(
    small_workspace: Path, monkeypatch: pytest.MonkeyPatch, header: str
) -> None:
    root = small_workspace
    source, _ = projection.formal_projection_pairs(root)[0]
    source.write_text(
        source.read_text(encoding="utf-8").replace("module", header, 1),
        encoding="utf-8",
    )
    projection.write_formal_projections(root)
    monkeypatch.setattr(
        formalism_audit, "find_executable", lambda *_: pytest.fail("unexpected Lake")
    )
    result = formalism_audit.run_formalism_audit(root)
    assert not result.complete and "FepSketches.LocalHelper" in result.failure_reason


@pytest.mark.serial_lean
def test_audit_rechecks_same_name_proof_in_warm_import_closure(
    small_workspace: Path,
) -> None:
    lake = lake_executable()
    root = small_workspace
    lean = root / "lean"
    warm = formalism_audit.run_formalism_audit(root)
    assert warm.complete, warm.failure_reason
    assert warm.declarations_resolved == 1
    assert (lean / ".lake/build/lib/lean/FepSketches/compositions/core.olean").is_file()

    # Preserve the theorem name, statement, byte count, timestamps and parity.
    # The aggregate and the probe still import exactly the same module names.
    source, target = projection.formal_projection_pairs(root)[0]
    for path in (source, target):
        before = path.stat()
        path.write_bytes(path.read_bytes().replace(b"Eq.refl 0", b"Eq.refl 1"))
        os.utime(path, ns=(before.st_atime_ns, before.st_mtime_ns))
        assert path.stat().st_mtime_ns == before.st_mtime_ns
    assert b"Eq.refl 1" in source.read_bytes()
    assert formalism_audit.formal_projection_drift(root) == ()
    probe, _, evidence = formalism_audit.build_formalism_probe(root)
    assert evidence == ("FEPComposed.cached",)
    control = lean / "control.lean"
    control.write_text(probe, encoding="utf-8")
    stale = run_lean_compile_probe(control, cwd=lean, executable=lake, timeout_s=60)
    assert stale.returncode == 0, stale.stderr
    assert warm.axiom_output[0] in stale.stdout

    rejected = formalism_audit.run_formalism_audit(root)
    assert not rejected.complete
    assert rejected.source_sha256 != warm.source_sha256
    assert rejected.returncode != 0
    assert "core.lean" in rejected.failure_reason
    assert rejected.declarations_resolved == 0
    assert not rejected.axiom_output
    assert not list((lean / "FepSketches").glob("formalism_audit_*"))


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
            monkeypatch.setattr(
                formalism_audit, "_source_binding", lambda _: ("f" * 64, "")
            )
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


@pytest.mark.parametrize(
    ("failure", "returncode", "message"),
    [
        ("nonzero", 2, "exit status 2"),
        ("error", 0, "error: invalid proof"),
        ("warning", 1, "warning: declaration uses `sorry`"),
        ("timeout", 124, "timed out"),
        ("launch", 126, "cannot start Lake"),
    ],
)
def test_failed_import_build_produces_no_declaration_evidence(
    small_workspace: Path,
    monkeypatch: pytest.MonkeyPatch,
    failure: str,
    returncode: int,
    message: str,
) -> None:
    lean = small_workspace / "lean"
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
    monkeypatch.setattr(formalism_audit, "subprocess_env", lambda _: {"LANG": "C"})

    def fail_build(args, *, cwd, env, timeout, check):
        assert cwd == lean and timeout == 17 and check is False
        assert env == {
            "LANG": "C",
            "GIT_ALLOW_PROTOCOL": "",
            "TMPDIR": str((lean / args[-1]).parent),
        }
        (Path(env["TMPDIR"]) / "setup.json").write_text("{}")
        assert args[0] == "/bin/lake" and args[-2] == "lean"
        assert {"--wfail", "--no-cache", "--no-ansi"} <= set(args)
        assert not {"env", "--old", "--update"}.intersection(args)
        assert (
            (lean / args[-1])
            .read_text()
            .startswith("module\nimport FepSketches.composed\n")
        )
        if failure == "timeout":
            raise subprocess.TimeoutExpired(args, timeout)
        if failure == "launch":
            raise OSError("cannot start Lake")
        if failure == "nonzero":
            return subprocess.CompletedProcess(args, returncode, "", "")
        # A build log can contain text indistinguishable from the probe.
        log = f"{message}\n'FEPComposed.cached' does not depend on any axioms"
        return subprocess.CompletedProcess(args, returncode, "", log)

    monkeypatch.setattr(formalism_audit, "run_process_group", fail_build)
    result = formalism_audit.run_formalism_audit(small_workspace, timeout=17)
    assert not result.complete and result.returncode == returncode
    assert message in result.failure_reason
    assert result.warnings == ((message,) if failure == "warning" else ())
    assert result.lean_version == LEAN_VERSION
    assert result.declarations_resolved == 0
    assert not result.axiom_output and not result.axiom_parse_errors
    assert not result.declaration_evidence[0].resolved
    assert not list((lean / "FepSketches").glob("formalism_audit_*"))


def test_audit_requires_prepared_mathlib_before_loading_lake(
    small_workspace: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
    monkeypatch.setattr(
        formalism_audit, "_check_mathlib_built", lambda _: (False, "missing olean")
    )
    monkeypatch.setattr(
        formalism_audit,
        "_probe_lean_version",
        lambda *args, **kwargs: pytest.fail("must not load an unprepared workspace"),
    )
    result = formalism_audit.run_formalism_audit(small_workspace)
    assert not result.complete and result.declarations_resolved == 0
    assert "fep-formal setup" in result.failure_reason
    assert "missing olean" in result.failure_reason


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
    _copy_audit_python_owners(tmp_path)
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


def test_audit_checks_the_manifested_gnn_projection_and_ignores_unrelated_files(
    catalogue_project: Path, audit_fixture: Path
) -> None:
    root = catalogue_project
    workspace = root / "lean/FepSketches"
    (workspace / "Unused.lean").write_text(
        "import FepSketches.Unknown\n", encoding="utf-8"
    )
    assert formalism_audit.validate_formalism_audit_receipt(audit_fixture, root) == ()

    (workspace / "gnn_document.lean").unlink()
    errors = formalism_audit.validate_formalism_audit_receipt(audit_fixture, root)
    assert "missing Lean projection for FepSketches.gnn_document" in errors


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


@pytest.mark.parametrize(
    ("owner", "old", "new"),
    [
        ("catalogue/bodies/core_free_energy.py", b"le_refl _", b"le_refl 0"),
        ("catalogue/registry.py", b"core-free-energy", b"past-free-energy"),
        ("formal/manifest.py", b"finite_probability", b"absent_probability"),
        ("verification/formalism_audit.py", b"--wfail", b"--quiet"),
    ],
)
def test_audit_rejects_python_owners_changed_after_import(
    catalogue_project: Path,
    audit_fixture: Path,
    monkeypatch: pytest.MonkeyPatch,
    owner: str,
    old: bytes,
    new: bytes,
) -> None:
    root = catalogue_project
    assert formalism_audit.validate_formalism_audit_receipt(audit_fixture, root) == ()
    path = root / "src/fep_formal" / owner
    before = path.stat()
    original = path.read_bytes()
    changed = original.replace(old, new, 1)
    assert changed != original and len(changed) == len(original)
    path.write_bytes(changed)
    os.utime(path, ns=(before.st_atime_ns, before.st_mtime_ns))

    # The unchanged shards still agree with the already imported registry.
    assert formalism_audit.fep_all_projection_drift(root) == ()
    monkeypatch.setattr(
        formalism_audit,
        "find_executable",
        lambda *_: pytest.fail("a mismatched owner must stop the audit before Lake"),
    )
    result = formalism_audit.run_formalism_audit(root)
    assert not result.complete and result.declarations_resolved == 0
    assert not result.axiom_output
    assert "disagree with imported runtime" in result.failure_reason
    assert owner in result.failure_reason

    # Rebind an otherwise valid receipt to the changed checkout. Its raw
    # digest now agrees, so the reader must check runtime parity itself.
    payload = json.loads(audit_fixture.read_bytes())
    assert result.source_sha256 != payload["source_sha256"]
    payload["source_sha256"] = result.source_sha256
    audit_fixture.write_text(json.dumps(payload), encoding="utf-8")
    assert formalism_audit.validate_formalism_audit_receipt(audit_fixture, root) == (
        result.failure_reason,
    )


@pytest.mark.parametrize("change", ["literal", "reassignment", "probe"])
def test_audit_rejects_timestamp_cached_owner_in_fresh_interpreter(
    change: str,
    catalogue_project: Path,
    audit_fixture: Path,
) -> None:
    """An import-time disk hash can agree even when Python loaded old code."""
    owner = (
        "verification/formalism_audit.py"
        if change == "probe"
        else "catalogue/bodies/core_free_energy.py"
    )
    path = catalogue_project / "src/fep_formal" / owner
    original = path.read_bytes()
    if change == "probe":
        stale = original.replace(b'"--wfail"', b'"--old"  ', 1)
        assert stale != original and len(stale) == len(original)
        path.write_bytes(stale)
    # Seed only the fixture's cache, including on runners with a cache prefix.
    with pytest.MonkeyPatch.context() as compiler:
        compiler.setattr(sys, "pycache_prefix", None)
        py_compile.compile(
            str(path),
            doraise=True,
            optimize=0,
            invalidation_mode=py_compile.PycInvalidationMode.TIMESTAMP,
        )
    before = path.stat()
    if change == "probe":
        changed = original
    elif change == "literal":
        changed = original.replace(b"le_refl _", b"le_refl 0", 1)
    else:
        changed = original.replace(b"from __future__ import annotations\n", b"", 1)
        changed += b'BODIES["fep-001"] = "invalid body"\n'
    assert changed != path.read_bytes() and len(changed) == len(original)
    path.write_bytes(changed)
    os.utime(path, ns=(before.st_atime_ns, before.st_mtime_ns))

    # Rebind the good receipt so digest mismatch cannot explain rejection.
    payload = json.loads(audit_fixture.read_bytes())
    digest = formalism_audit._source_digest(catalogue_project)
    assert payload["complete"]
    if change != "probe":
        assert payload["source_sha256"] != digest
    payload["source_sha256"] = digest
    audit_fixture.write_text(json.dumps(payload), encoding="utf-8")

    probe = """
import hashlib
import sys
from pathlib import Path
from unittest.mock import patch

root = Path.cwd()
sys.path.insert(0, str(root / "src"))
from fep_formal import _SOURCE_RUNTIME_SHA256
from fep_formal.catalogue.bodies import core_free_energy
from fep_formal.verification import formalism_audit as audit

assert "fep_formal.methods" not in sys.modules
owner, receipt, change = sys.argv[1:]
path = root / "src/fep_formal" / owner
source = path.read_bytes()
if change == "probe":
    assert Path(audit.__file__) == path
    assert "--old" in audit._LAKE_OPTIONS and b'"--wfail"' in source
else:
    assert Path(core_free_energy.__file__) == path
    assert "le_refl _" in core_free_energy.BODIES["fep-001"]
if change == "literal":
    assert b"le_refl _" not in source
    diagnostic = "duplicate or drifted body literal"
elif change == "reassignment":
    assert b'invalid body' in source
    diagnostic = "expected one literal BODIES mapping"
assert _SOURCE_RUNTIME_SHA256[owner] == hashlib.sha256(source).hexdigest()
assert audit.fep_all_projection_drift(root) == ()

reason = f"selected Python owners disagree with imported runtime: {owner}"
with patch.object(audit, "find_executable", side_effect=AssertionError("Lake lookup")):
    result = audit.run_formalism_audit(root)
assert not result.complete and result.declarations_resolved == 0
assert not result.axiom_output
assert result.failure_reason == reason, result.failure_reason
assert audit.validate_formalism_audit_receipt(Path(receipt), root) == (reason,)
if change == "probe":
    sys.exit(0)  # Methods do not depend on the native audit module.

from fep_formal.methods import PositioningError, build_mathematical_positioning

try:
    build_mathematical_positioning(root)
except PositioningError as error:
    assert str(error) == f"{owner}: {diagnostic}"
else:
    raise AssertionError("methods accepted cached bodies that disagree with source")
"""
    subprocess.run(
        [sys.executable, "-IB", "-c", probe, owner, str(audit_fixture), change],
        cwd=catalogue_project,
        check=True,
        timeout=90,
    )


def test_audit_rejects_v4_digest_from_before_import_builds(
    audit_fixture: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    payload = json.loads(audit_fixture.read_bytes())
    assert payload["schema_version"] == 4 and payload["complete"] is True
    new_owners = {
        "src/fep_formal/lean_source.py",
        "src/fep_formal/verification/formalism_audit.py",
        "src/fep_formal/formal/manifest.py",
    }
    with monkeypatch.context() as legacy:
        legacy.setattr(
            formalism_audit,
            "_DIGEST_PATHS",
            tuple(p for p in formalism_audit._DIGEST_PATHS if p not in new_owners),
        )
        payload["source_sha256"] = formalism_audit._source_digest(PROJECT_ROOT)
    audit_fixture.write_text(json.dumps(payload), encoding="utf-8")
    assert formalism_audit.validate_formalism_audit_receipt(
        audit_fixture, PROJECT_ROOT
    ) == ("receipt source_sha256 does not match canonical owners",)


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
