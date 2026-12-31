"""Bridge v0.7 verify-document: roster glob, orchestration, and well-formedness."""

from __future__ import annotations

import argparse
import hashlib
import importlib
import json
import shutil
import subprocess
import sys
from collections.abc import Iterator
from pathlib import Path
from types import ModuleType, SimpleNamespace

import pytest

from fep_formal._paths import resolve_environment
from fep_formal.bridge import cli, operations

REPO = Path(__file__).resolve().parents[1]
LEAN_READY = bool(shutil.which("lake")) and (REPO / "lean" / "lakefile.lean").is_file()


def _checkout_validator() -> ModuleType:
    # The private catalogue project collects all tests without release
    # tooling. Only a test that actually verifies a checkout needs it.
    from docs import release_check

    assert Path(release_check.__file__).resolve() == REPO / "docs" / "release_check.py"
    return release_check


def _select_gnn_checkout(project: Path, selected: str | None) -> Path:
    """An explicit trusted checkout must match both the Git pin and its owners."""
    if selected is None:
        for sibling in ("Generalized_Notation_Notation", "GeneralizedNotationNotation"):
            root = project.parent / sibling
            if root.is_dir():
                return root
        pytest.skip("No sibling GNN checkout")

    setting = "FEP_FORMAL_TEST_GNN_ROOT"
    root = Path(selected).expanduser().resolve()
    if not selected.strip() or not (root / ".git").exists():
        raise ValueError(f"{setting} must name a GNN Git checkout")
    pin = operations.read_object(project / operations.PIN)
    # Reuse the local release check. This protects against inherited Git
    # redirects, an unexpected work tree, and dirty or hidden index entries.
    release_check = _checkout_validator()
    try:
        actual = release_check._clean_head(root)
    except release_check._HostedEvidenceError as exc:
        raise ValueError(f"{setting}: {exc}") from exc
    if actual != pin["gnn"]["commit"]:
        raise ValueError(f"{setting} must select the pinned GNN commit")
    if errors := operations.check_sources(project, root, pin):
        raise ValueError(f"{setting} cannot verify the source pair: {errors[0]}")
    return root


@pytest.fixture(scope="module")
def gnn_checkout() -> Path:
    selected = resolve_environment("FEP_FORMAL_TEST_GNN_ROOT")
    # Explicit runs must reach the real verifier, including its toolchain
    # overrides. A missing compiler then fails the required receipt checks.
    if selected is None and not LEAN_READY:
        pytest.skip("Lean toolchain unavailable")
    return _select_gnn_checkout(REPO, selected)


def test_explicit_gnn_checkout_does_not_fall_back(tmp_path: Path) -> None:
    project = tmp_path / "fep_formal"
    legacy = tmp_path / "GeneralizedNotationNotation"
    legacy.mkdir()
    assert _select_gnn_checkout(project, None) == legacy
    peer = tmp_path / "Generalized_Notation_Notation"
    peer.mkdir()
    assert _select_gnn_checkout(project, None) == peer
    for value in ("", str(tmp_path / "missing"), str(tmp_path)):
        with pytest.raises(ValueError, match="FEP_FORMAL_TEST_GNN_ROOT"):
            _select_gnn_checkout(project, value)


def test_explicit_gnn_checkout_validates_the_reader_before_import(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, reader = tmp_path / "fep_formal", tmp_path / "reader"
    binding: dict = {"schema_version": 1}
    for role, root in (("fep_lean", project), ("gnn", reader)):
        owners = operations.owner_roster(root, role)
        for name in owners:
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"owner\n")
        binding[role] = {
            "commit": "0" * 40,
            "owners": operations.fingerprint(root, owners),
        }

    # The implementation is outside the six W2 owners. The checkout
    # check must still refuse local changes to the imported reader.
    extractor = reader / "src/gnn/extract/pomdp_extractor.py"
    extractor.parent.mkdir(parents=True)
    extractor.write_bytes(b"raise AssertionError('unexpected import')\n")
    git = _checkout_validator()._git
    git(reader, "init", "--template=", "--object-format=sha1", "-q")
    git(reader, "add", "--all")
    git(
        reader,
        "-c",
        "user.name=Fixture",
        "-c",
        "user.email=fixture@example.invalid",
        "-c",
        "commit.gpgsign=false",
        "-c",
        "core.hooksPath=.git/empty-hooks",
        "commit",
        "-qm",
        "Pin the reader fixture",
    )
    pin = project / operations.PIN
    pin.parent.mkdir(parents=True)
    pin.write_text(json.dumps(binding), encoding="utf-8")
    with pytest.raises(ValueError, match="pinned GNN commit"):
        _select_gnn_checkout(project, str(reader))

    binding["gnn"]["commit"] = git(reader, "rev-parse", "HEAD").decode().strip()
    pin.write_text(json.dumps(binding), encoding="utf-8")
    for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"):
        monkeypatch.setenv(key, str(tmp_path / "wrong"))
    assert _select_gnn_checkout(project, str(reader)) == reader
    owner = project / "pyproject.toml"
    owner.write_bytes(b"drift\n")
    with pytest.raises(ValueError, match="owner content changed"):
        _select_gnn_checkout(project, str(reader))
    owner.write_bytes(b"owner\n")
    extractor.write_bytes(b"changed implementation\n")
    with pytest.raises(ValueError, match="working tree is not clean"):
        _select_gnn_checkout(project, str(reader))
    git(
        reader, "update-index", "--assume-unchanged", str(extractor.relative_to(reader))
    )
    with pytest.raises(ValueError, match="hidden index flags"):
        _select_gnn_checkout(project, str(reader))


def test_owner_roster_gnn_glob() -> None:
    """The GNN roster is the declared contract, not a whole-tree owner glob."""
    roster = operations.owner_roster(REPO, "gnn")
    assert roster == sorted(
        {
            "pyproject.toml",
            "uv.lock",
            "src/gnn/main.py",
            operations.MIRROR,
            *operations.SYNTAX_FILES,
        }
    )


def test_roster_matches_renamed_tree() -> None:
    """GNN owns its implementation tree; src/gnn code is never a roster owner."""
    implementation = {"src/gnn/main.py", *operations.SYNTAX_FILES}
    for path in operations.owner_roster(REPO, "gnn"):
        if path.startswith("src/gnn/"):
            assert path in implementation, f"implementation path pinned: {path}"


@pytest.mark.serial_lean
@pytest.mark.parametrize(
    "document, family",
    [
        (
            Path("input/gnn_files/discrete/actinf_pomdp_agent.md"),
            "finite",
        ),
        (
            Path("input/gnn_files/continuous/continuous_navigation.md"),
            "continuous",
        ),
    ],
)
def test_verify_document_well_formed(
    tmp_path: Path, gnn_checkout: Path, document: Path, family: str
) -> None:
    receipt_path = tmp_path / "receipt.json"
    receipt = operations.verify_document(
        REPO,
        gnn_checkout,
        gnn_checkout / document,
        model=family,
        fail_on_warnings=True,
        receipt=receipt_path,
    )
    assert receipt["schema_version"] == 2
    assert receipt["status"] == "ok", receipt["warnings"]
    assert receipt["model_family"] == receipt["extracted_family"] == family
    assert (
        receipt["document"]
        == hashlib.sha256((gnn_checkout / document).read_bytes()).hexdigest()
    )
    assert json.loads(receipt_path.read_bytes()) == receipt


def test_verify_document_rejects_unknown_family(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="unknown model family"):
        operations.verify_document(
            REPO, tmp_path, tmp_path / "missing.md", model="quantum"
        )


# ---------------------------------------------------------------------------
# Synthetic GNN checkout: the real dependency is a full sibling GNN
# repository, which CI's python lane and fresh worktrees do not have. The
# minimal stdlib stand-in keeps the verify-document orchestration and the
# Lean-probe construction testable without that checkout.
# ---------------------------------------------------------------------------

_STUB_EXTRACTOR = r'''"""Minimal stdlib stand-in for gnn.extract.pomdp_extractor.

Fixture only: parses the fixture document dialect (GNNSection, ModelName,
ModelAnnotation, StateSpaceBlock, Connections) well enough to drive the
bridge's verify-document orchestration without a GNN sibling checkout.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional


@dataclass
class POMDPStateSpace:
    model_name: str = ""
    gnn_section: Optional[str] = None
    model_annotation: Optional[str] = None
    model_kind: str = "discrete"
    state_variables: Optional[list] = None
    observation_variables: Optional[list] = None
    action_variables: Optional[list] = None
    connections: Optional[list] = None
    ontology_mapping: Optional[dict] = None
    initial_parameterization: Optional[dict] = None


def _sections(text: str) -> dict[str, str]:
    out: dict[str, str] = {}
    current: str | None = None
    for line in text.splitlines():
        if line.startswith("## "):
            current = line[3:].strip()
            out[current] = ""
        elif current is not None:
            out[current] += line + "\n"
    return out


_VARIABLE_RE = re.compile(r"([A-Za-z_]\w*)\s*\[(\d+)\](?:\s+(\w+))?")
_CONNECTION_RE = re.compile(r"(\w+)\s*(->|-)\s*(\w+)")


def extract_pomdp_from_file(
    file_path: Any,
    strict_validation: bool = True,
    on_error: str = "lenient",
    insert_default_c: bool = True,
) -> Optional[POMDPStateSpace]:
    """Extract one document under the pinned render route's strict default."""
    text = Path(file_path).read_text(encoding="utf-8")
    parts = _sections(text)
    if "StateSpaceBlock" not in parts and "GNNSection" not in parts:
        return None
    section = parts.get("GNNSection", "").strip() or None
    variables: list[dict[str, Any]] = []
    for line in parts.get("StateSpaceBlock", "").splitlines():
        match = _VARIABLE_RE.match(line.strip())
        if match:
            variables.append(
                {
                    "name": match.group(1),
                    "dimensions": [int(match.group(2))],
                    "type": (match.group(3) or "float").lower(),
                }
            )
    connections = []
    for line in parts.get("Connections", "").splitlines():
        match = _CONNECTION_RE.match(line.strip())
        if match:
            connections.append((match.group(1), match.group(2), match.group(3)))
    return POMDPStateSpace(
        model_name=parts.get("ModelName", "").strip() or "",
        gnn_section=section,
        model_annotation=parts.get("ModelAnnotation", "").strip() or None,
        model_kind=(
            "continuous"
            if section and "continuous" in section.lower()
            else "discrete"
        ),
        state_variables=[v for v in variables if v["name"].startswith("s_")],
        observation_variables=[v for v in variables if v["name"].startswith("o_")],
        action_variables=[v for v in variables if v["name"].startswith("a_")],
        connections=connections or None,
    )
'''

_STUB_SCHEMA = r'''"""Minimal stdlib stand-in for gnn.schema (fixture only)."""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any, Optional


@dataclass
class GNNVariable:
    name: str
    dimensions: list[Any] = field(default_factory=list)
    type: str = "float"


@dataclass
class GNNParseError:
    code: str
    message: str
    line: Optional[int] = None


_VARIABLE_RE = re.compile(r"([A-Za-z_]\w*)\s*\[([^\]]+)\]")


def validate_required_sections(content: str):
    headers = {line.strip() for line in content.splitlines()}
    return [
        GNNParseError("GNN-E001", f"Missing required section: '## {section}'")
        for section in ("GNNSection", "GNNVersionAndFlags", "ModelName", "StateSpaceBlock", "Connections")
        if "## " + section not in headers
    ]


def parse_state_space(content: str, *, file_path: Optional[str] = None):
    """Parse the StateSpaceBlock section; returns (variables, errors)."""
    variables: list[GNNVariable] = []
    errors: list[GNNParseError] = []
    in_block = False
    for number, raw in enumerate(content.splitlines(), start=1):
        line = raw.strip()
        if line.startswith("## "):
            in_block = line[3:].strip() == "StateSpaceBlock"
            continue
        if not in_block or not line or line.startswith("#"):
            continue
        if "#" in line:
            line = line[: line.index("#")].strip()
        match = _VARIABLE_RE.match(line)
        if not match:
            errors.append(GNNParseError("GNN-E005", "Invalid declaration", number))
            continue
        dims = [
            int(part) if part.strip().isdigit() else part.strip()
            for part in match.group(2).split(",")
        ]
        variables.append(GNNVariable(name=match.group(1), dimensions=dims))
    return variables, errors
'''

_GNN_STUB_PACKAGE: dict[str, str] = {
    "src/gnn/__init__.py": "",
    "src/gnn/extract/__init__.py": "",
    "src/gnn/extract/pomdp_extractor.py": _STUB_EXTRACTOR,
    "src/gnn/schema/__init__.py": _STUB_SCHEMA,
}

FINITE_DOCUMENT = (
    "## GNNSection\n"
    "ActInfPOMDP\n"
    "## GNNVersionAndFlags\n"
    "GNN v1\n"
    "\n"
    "## ModelName\n"
    "Symmetric Bool POMDP\n"
    "\n"
    "## ModelAnnotation\n"
    "Active Inference\n"
    "\n"
    "## StateSpaceBlock\n"
    "s_f [1] State\n"
    "o_f [1] Observation\n"
    "a_f [1] Action\n"
    "\n"
    "## Connections\n"
    "s_f -> o_f\n"
    "a_f - s_f\n"
)
CONTINUOUS_DOCUMENT = FINITE_DOCUMENT.replace("ActInfPOMDP", "ActInfPOMDPContinuous")
NOT_POMDP_DOCUMENT = "## ModelName\nNot A Pomdp\n"


def _drop_gnn_modules() -> dict[str, ModuleType]:
    """Drop cached ``gnn*`` modules so the stand-in imports fresh."""
    saved = {
        name: module
        for name, module in sys.modules.items()
        if name == "gnn" or name.startswith("gnn.")
    }
    for name in saved:
        del sys.modules[name]
    return saved


@pytest.fixture
def gnn_stub(tmp_path: Path) -> Iterator[Path]:
    """A checkout whose ``src/gnn`` is a minimal stdlib stand-in.

    Mirrors the ``pair`` fixture philosophy (no installed sibling required)
    for the extraction seam that ``verify_document`` binds at runtime.
    Import caches are restored afterwards so sibling-backed tests keep
    working.
    """
    gnn_root = tmp_path / "gnn"
    for relative, content in _GNN_STUB_PACKAGE.items():
        path = gnn_root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    saved = _drop_gnn_modules()
    try:
        yield gnn_root
    finally:
        _drop_gnn_modules()
        sys.modules.update(saved)


def _write_document(root: Path, name: str, text: str) -> Path:
    path = root / name
    path.write_text(text, encoding="utf-8")
    return path


def test_verify_document_missing_document_fails_before_verification(
    tmp_path: Path, gnn_stub: Path
) -> None:
    receipt_path = tmp_path / "receipt.json"
    with pytest.raises(FileNotFoundError, match="document not found"):
        operations.verify_document(
            tmp_path, gnn_stub, tmp_path / "absent.md", receipt=receipt_path
        )
    assert not receipt_path.exists()


def test_verify_document_rejects_document_without_pomdp_payload(
    tmp_path: Path, gnn_stub: Path
) -> None:
    document = _write_document(tmp_path, "not_pomdp.md", NOT_POMDP_DOCUMENT)
    receipt_path = tmp_path / "receipt.json"
    with pytest.raises(ValueError, match="does not extract as a POMDP"):
        operations.verify_document(tmp_path, gnn_stub, document, receipt=receipt_path)
    assert not receipt_path.exists()


def test_verify_document_skips_without_lean_workspace(
    tmp_path: Path, gnn_stub: Path
) -> None:
    """No lean workspace under the checkout root: skip, recorded as warning."""
    document = _write_document(tmp_path, "finite.md", FINITE_DOCUMENT)
    receipt_path = tmp_path / "receipt.json"
    receipt = operations.verify_document(
        tmp_path, gnn_stub, document, receipt=receipt_path
    )
    assert receipt["schema_version"] == 2
    assert receipt["status"] == "skipped"
    assert receipt["model_family"] == "finite"
    assert receipt["extracted_family"] == "finite"
    assert receipt["document"] == hashlib.sha256(document.read_bytes()).hexdigest()
    assert receipt["toolchain"]["lean"]
    assert receipt["warnings"], "verifier skip must be recorded as a warning"
    assert all("family mismatch" not in warning for warning in receipt["warnings"])
    assert json.loads(receipt_path.read_text(encoding="utf-8"))["status"] == "skipped"


def test_verify_document_reports_family_mismatch_as_warning(
    tmp_path: Path, gnn_stub: Path
) -> None:
    document = _write_document(tmp_path, "continuous.md", CONTINUOUS_DOCUMENT)
    receipt = operations.verify_document(tmp_path, gnn_stub, document, model="finite")
    assert receipt["model_family"] == "finite"
    assert receipt["extracted_family"] == "continuous"
    assert receipt["status"] == "skipped"
    mismatches = [w for w in receipt["warnings"] if "family mismatch" in w]
    assert len(mismatches) == 1
    assert "requested finite" in mismatches[0]


def test_verify_document_matching_family_has_no_mismatch_warning(
    tmp_path: Path, gnn_stub: Path
) -> None:
    document = _write_document(tmp_path, "continuous.md", CONTINUOUS_DOCUMENT)
    receipt = operations.verify_document(
        tmp_path, gnn_stub, document, model="continuous"
    )
    assert receipt["extracted_family"] == "continuous"
    assert all("family mismatch" not in warning for warning in receipt["warnings"])


def test_verify_document_fail_on_warnings_fails_closed(
    tmp_path: Path, gnn_stub: Path
) -> None:
    document = _write_document(tmp_path, "continuous.md", CONTINUOUS_DOCUMENT)
    receipt = operations.verify_document(
        tmp_path, gnn_stub, document, model="finite", fail_on_warnings=True
    )
    assert receipt["status"] == "failed"
    assert any("family mismatch" in warning for warning in receipt["warnings"])


def _declared_space(**overrides: object) -> SimpleNamespace:
    fields: dict[str, object] = {
        "model_name": "Symmetric Bool POMDP",
        "gnn_section": "ActInf POMDP!",
        "model_annotation": "Active Inference",
        "state_variables": [{"name": "s_f", "dimensions": [1], "type": "float"}],
        "observation_variables": [{"name": "o_f", "dimensions": [2], "type": "int"}],
        "action_variables": [{"name": "a_f", "dimensions": ["N"], "type": "bool"}],
        "connections": [("s_f", "->", "o_f"), ("a_f", "-", "s_f")],
        "initial_parameterization": {"b": 1, "a": 2.5},
        "ontology_mapping": {"s_f": "state"},
    }
    fields.update(overrides)
    return SimpleNamespace(**fields)


def test_probe_sections_projects_the_frozen_inventory() -> None:
    sections = operations._probe_sections(_declared_space(), [])
    joined = "\n".join(sections)
    assert '.gnnSection "ActInfPOMDP"' in joined
    assert '.modelName "Symmetric Bool POMDP"' in joined
    assert '.modelAnnotation "Active Inference"' in joined
    assert ".gnnVersionAndFlags .v1 []" in joined
    assert '.footer "Verified by fep-formal bridge verify-document' in joined
    state_block = next(s for s in sections if s.startswith(".stateSpaceBlock"))
    assert '"s_f", [.lit 1], .floatT' in state_block
    assert '"o_f", [.lit 2], .intT' in state_block
    assert '"a_f", [.ref "N"], .boolT' in state_block
    connections = next(s for s in sections if s.startswith(".connections"))
    assert ".directed" in connections
    assert ".undirected" in connections
    assert 'src := "s_f"' in connections
    assert 'dst := "o_f"' in connections
    parameterization = next(
        s for s in sections if s.startswith(".initialParameterization")
    )
    assert parameterization.index('⟨"a"') < parameterization.index('⟨"b"')
    assert any(s.startswith(".actInfOntologyAnnotation") for s in sections)


def test_probe_sections_omits_optional_sections_without_content() -> None:
    space = _declared_space(
        model_annotation=None,
        ontology_mapping=None,
        initial_parameterization=None,
        connections=None,
        gnn_section=None,
    )
    sections = operations._probe_sections(space, [])
    joined = "\n".join(sections)
    assert '.gnnSection "SymmetricBoolPOMDP"' in joined
    assert not any(s.startswith(".modelAnnotation") for s in sections)
    assert not any(s.startswith(".actInfOntologyAnnotation") for s in sections)
    assert ".initialParameterization []" in joined
    assert ".connections []" in joined
    state_block = next(s for s in sections if s.startswith(".stateSpaceBlock"))
    assert '"s_f"' in state_block


@pytest.mark.parametrize(
    "overrides, expected",
    [
        ({"gnn_section": None}, '"SymmetricBoolPOMDP"'),
        ({"gnn_section": None, "model_name": ""}, '"GNNModel"'),
        ({"gnn_section": "ActInf POMDP!"}, '"ActInfPOMDP"'),
    ],
)
def test_probe_sections_identifier_fallback(
    overrides: dict[str, object], expected: str
) -> None:
    space = _declared_space(**overrides)
    assert f".gnnSection {expected}" in "\n".join(operations._probe_sections(space, []))


def test_probe_sections_prefers_declared_variables() -> None:
    declared = [{"name": "d_1", "dimensions": [3], "type": "int"}]
    sections = operations._probe_sections(_declared_space(), declared)
    state_block = next(s for s in sections if s.startswith(".stateSpaceBlock"))
    assert '"d_1", [.lit 3]' in state_block
    assert '"s_f"' not in state_block


def test_lean_escape_renders_lean_string_literals() -> None:
    assert operations._lean_escape('a"b\\c\nd\te\rf') == 'a\\"b\\\\c\\nd\\te\\rf'


@pytest.mark.parametrize(
    "value, expected",
    [(True, "True"), (False, "False"), (3, "3"), (0.5, "0.5")],
)
def test_lean_number_renders_bools_before_ints(value: object, expected: str) -> None:
    assert operations._lean_number(value) == expected


def test_lean_payload_renders_scalars_rows_and_maps() -> None:
    assert operations._lean_payload("p", 0.5) == "{0.5}"
    assert operations._lean_payload("p", (1, 2)) == "{(1, 2)}"
    assert operations._lean_payload("p", {"a": 1, "b": 2}) == "{a: 1, b: 2}"
    rows = operations._lean_payload("p", [(1, 2), (3, 4)])
    assert rows.startswith("{\n  ")
    assert rows.endswith("\n}")
    assert "(1, 2)" in rows and "(3, 4)" in rows


def test_probe_lean_code_is_a_compile_once_decide_probe() -> None:
    space = _declared_space()
    declared = [
        {"name": "s_f", "dimensions": [1], "type": "float"},
        {"name": "o_f", "dimensions": [2], "type": "int"},
        {"name": "a_f", "dimensions": ["N"], "type": "bool"},
    ]
    code = operations._probe_lean_code(space, declared)
    assert code.startswith("import FepSketches.gnn_document\n")
    assert "open FEP.GnnDocument\n" in code
    assert "def bridgeProbeDoc : GnnDocument where" in code
    assert "example : documentWellFormed bridgeProbeDoc = true := by decide" in code
    for section in operations._probe_sections(space, declared):
        assert section in code


def _cli_namespace(gnn_root: Path, *extra: str) -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    cli.add_arguments(parser)
    return parser.parse_args(["verify-document", "--gnn-root", str(gnn_root), *extra])


def test_cli_verify_document_requires_document(
    tmp_path: Path, gnn_stub: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    assert cli.run(tmp_path, _cli_namespace(gnn_stub)) == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["status"] == "error"
    assert "--document" in payload["failure_reason"]


def test_cli_verify_document_missing_file_errors_without_receipt(
    tmp_path: Path, gnn_stub: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    receipt_path = tmp_path / "receipt.json"
    document = tmp_path / "absent.md"
    assert (
        cli.run(
            tmp_path,
            _cli_namespace(
                gnn_stub, "--document", str(document), "--receipt", str(receipt_path)
            ),
        )
        == 1
    )
    assert json.loads(capsys.readouterr().out)["status"] == "error"
    assert not receipt_path.exists()


def test_cli_verify_document_skip_is_not_success(
    tmp_path: Path, gnn_stub: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """A skipped verification is fail-closed: exit 1, never exit 0."""
    document = _write_document(tmp_path, "finite.md", FINITE_DOCUMENT)
    receipt_path = tmp_path / "receipt.json"
    assert (
        cli.run(
            tmp_path,
            _cli_namespace(
                gnn_stub, "--document", str(document), "--receipt", str(receipt_path)
            ),
        )
        == 1
    )
    payload = json.loads(capsys.readouterr().out)
    assert set(payload) == {"status", "failure_reason", "details"}
    assert payload["status"] == "error"
    assert payload["details"]["result"]["status"] == "skipped"
    assert payload["details"]["result"]["receipt"]["status"] == "skipped"
    assert json.loads(receipt_path.read_text(encoding="utf-8"))["status"] == "skipped"


def test_cli_verify_document_fail_on_warnings_fails_closed(
    tmp_path: Path, gnn_stub: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    document = _write_document(tmp_path, "continuous.md", CONTINUOUS_DOCUMENT)
    assert (
        cli.run(
            tmp_path,
            _cli_namespace(
                gnn_stub,
                "--document",
                str(document),
                "--model",
                "finite",
                "--fail-on-warnings",
            ),
        )
        == 1
    )
    payload = json.loads(capsys.readouterr().out)
    assert set(payload) == {"status", "failure_reason", "details"}
    assert payload["status"] == "error"
    receipt = payload["details"]["result"]["receipt"]
    assert receipt["status"] == "failed"
    assert any("family mismatch" in warning for warning in receipt["warnings"])


@pytest.mark.serial_lean
@pytest.mark.parametrize("strict", [False, True], ids=["nonstrict", "strict"])
def test_verify_document_records_actual_compiler_warning(
    tmp_path: Path, gnn_stub: Path, monkeypatch: pytest.MonkeyPatch, strict: bool
) -> None:
    """Compile a deliberate warning; the real verifier must control the receipt."""
    from fep_formal.verification.lean_verifier import LeanVerifier, VerifyResult
    from tests._support.lake import lake_executable

    lake_executable(missing="raise", context="bridge compiler-warning acceptance")
    document = _write_document(tmp_path, "finite.md", FINITE_DOCUMENT)
    message = "bridge warning propagation acceptance control"
    original_probe = operations._probe_lean_code
    original_verify = LeanVerifier.verify_sketch
    observed: list[VerifyResult] = []

    def warning_probe(space, declared):
        source = "public meta import Lean.Elab.Command\n" + original_probe(
            space, declared
        )
        source += f'\nrun_cmd Lean.logWarning "{message}"\n'
        (tmp_path / "warning-probe.lean").write_text(source, encoding="utf-8")
        return source

    def record_real_compile(self, topic_id, lean_code):
        result = original_verify(self, topic_id, lean_code)
        observed.append(result)
        (tmp_path / "compiler-result.json").write_text(
            json.dumps(
                {
                    "result": result.as_dict(),
                    "stdout": result.stdout,
                    "stderr": result.stderr,
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )
        return result

    monkeypatch.setattr(operations, "_probe_lean_code", warning_probe)
    monkeypatch.setattr(LeanVerifier, "verify_sketch", record_real_compile)
    receipt_path = tmp_path / "receipt.json"
    receipt = operations.verify_document(
        REPO, gnn_stub, document, receipt=receipt_path, fail_on_warnings=strict
    )
    assert len(observed) == 1
    result = observed[0]
    assert not result.skip_reason, result.skip_reason
    assert result.compiles and not result.has_sorry, result.stdout
    assert not result.errors
    pin = (REPO / "lean/lean-toolchain").read_text().strip().split(":v", 1)[1]
    assert pin in result.lean_version
    assert any(message in warning for warning in result.warnings), result.stdout
    assert receipt["status"] == ("failed" if strict else "ok")
    assert receipt["warnings"] == result.warnings
    assert json.loads(receipt_path.read_text()) == receipt


def test_verify_document_refuses_second_source_in_one_host(
    tmp_path: Path, gnn_stub: Path
) -> None:
    document = _write_document(tmp_path, "finite.md", FINITE_DOCUMENT)
    receipt = tmp_path / "receipt.json"
    first = operations.verify_document(tmp_path, gnn_stub, document, receipt=receipt)
    assert first["status"] == "skipped"
    other = tmp_path / "gnn-other"
    shutil.copytree(gnn_stub, other, ignore=shutil.ignore_patterns("__pycache__"))
    before = (receipt.read_bytes(), receipt.stat().st_mtime_ns)
    previous_path = sys.path[:]
    with pytest.raises(ImportError, match="conflicting cached GNN"):
        operations.verify_document(tmp_path, other, document, receipt=receipt)
    assert (receipt.read_bytes(), receipt.stat().st_mtime_ns) == before
    assert sys.path == previous_path


@pytest.mark.parametrize(
    "preloaded", ["gnn", "gnn.extract.pomdp_extractor", "gnn.schema"]
)
def test_cli_refuses_unrelated_preloaded_gnn_without_evicting_it(
    tmp_path: Path,
    gnn_stub: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    preloaded: str,
) -> None:
    installed = tmp_path / "installed"
    shutil.copytree(gnn_stub, installed)
    monkeypatch.syspath_prepend(str(installed / "src"))
    foreign = importlib.import_module(preloaded)
    document = _write_document(tmp_path, "finite.md", FINITE_DOCUMENT)
    receipt = tmp_path / "receipt.json"
    receipt.write_bytes(b"previous receipt\n")
    before = (receipt.read_bytes(), receipt.stat().st_mtime_ns)
    assert (
        cli.run(
            tmp_path,
            _cli_namespace(
                gnn_stub, "--document", str(document), "--receipt", str(receipt)
            ),
        )
        == 1
    )
    payload = json.loads(capsys.readouterr().out)
    assert set(payload) == {"status", "failure_reason", "details"}
    assert payload["status"] == "error"
    assert "conflicting cached GNN" in payload["failure_reason"]
    assert sys.modules[preloaded] is foreign
    assert (receipt.read_bytes(), receipt.stat().st_mtime_ns) == before


@pytest.mark.parametrize(
    "missing", ["root", "extractor", "entrypoint", "schema", "dependency"]
)
def test_cli_selected_source_import_failure_is_structured_and_read_only(
    tmp_path: Path,
    gnn_stub: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    missing: str,
) -> None:
    installed = tmp_path / "installed"
    shutil.copytree(gnn_stub, installed)
    monkeypatch.syspath_prepend(str(installed / "src"))
    selected = gnn_stub
    extractor = gnn_stub / "src/gnn/extract/pomdp_extractor.py"
    if missing == "root":
        selected = tmp_path / "absent-selected-source"
    elif missing == "extractor":
        extractor.unlink()
    elif missing == "entrypoint":
        extractor.write_text("extract_pomdp_from_file = None\n")
    elif missing == "schema":
        (gnn_stub / "src/gnn/schema/__init__.py").unlink()
    else:
        extractor.write_text(
            extractor.read_text()
            + "\nimport gnn.group17_missing_extractor_dependency\n"
        )
    document = _write_document(tmp_path, "finite.md", FINITE_DOCUMENT)
    receipt = tmp_path / "receipt.json"
    receipt.write_bytes(b"retained receipt\n")
    protected = [document, receipt, *gnn_stub.rglob("*.py")]
    before = {path: (path.read_bytes(), path.stat().st_mtime_ns) for path in protected}
    previous_path = sys.path[:]
    assert (
        cli.run(
            tmp_path,
            _cli_namespace(
                selected, "--document", str(document), "--receipt", str(receipt)
            ),
        )
        == 1
    )
    payload = json.loads(capsys.readouterr().out)
    assert set(payload) == {"status", "failure_reason", "details"}
    assert payload["status"] == "error"
    if missing == "dependency":
        assert "group17_missing_extractor_dependency" in payload["failure_reason"]
    elif missing == "entrypoint":
        assert (
            payload["failure_reason"]
            == "selected GNN extractor has no extract_pomdp_from_file"
        )
    else:
        assert "selected GNN" in payload["failure_reason"]
    assert {
        path: (path.read_bytes(), path.stat().st_mtime_ns) for path in protected
    } == before
    assert sys.path == previous_path


def test_extractor_cannot_change_the_private_snapshot_and_publish_a_receipt(
    tmp_path: Path, gnn_stub: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    document = _write_document(tmp_path, "finite.md", FINITE_DOCUMENT)
    receipt = tmp_path / "receipt.json"
    receipt.write_bytes(b"earlier result\n")
    protected = (document, receipt)
    before = [(p.read_bytes(), p.stat().st_mtime_ns) for p in protected]
    extractor = gnn_stub / "src/gnn/extract/pomdp_extractor.py"
    with extractor.open("a") as stream:
        stream.write(
            "\n_original = extract_pomdp_from_file\n"
            "def extract_pomdp_from_file(file_path, *, strict_validation=False):\n"
            "    result = _original(file_path, strict_validation=strict_validation)\n"
            "    file_path.chmod(0o600)\n"
            "    file_path.write_bytes(b'changed after parsing')\n"
            "    return result\n"
        )

    assert (
        cli.run(
            tmp_path,
            _cli_namespace(
                gnn_stub, "--document", str(document), "--receipt", str(receipt)
            ),
        )
        == 1
    )
    payload = json.loads(capsys.readouterr().out)
    assert payload["status"] == "error"
    assert payload["failure_reason"] == "captured document changed during extraction"
    assert [(p.read_bytes(), p.stat().st_mtime_ns) for p in protected] == before


@pytest.mark.parametrize("restore_original", [False, True])
def test_document_mutation_during_extraction_preserves_prior_receipt(
    tmp_path: Path,
    gnn_stub: Path,
    capsys: pytest.CaptureFixture[str],
    restore_original: bool,
) -> None:
    document = _write_document(tmp_path, "finite.md", FINITE_DOCUMENT)
    original = document.read_bytes()
    extractor = gnn_stub / "src/gnn/extract/pomdp_extractor.py"
    mutation = (
        "\n_original_extract = extract_pomdp_from_file\n"
        "def extract_pomdp_from_file(file_path, *, strict_validation=False):\n"
        "    space = _original_extract(file_path, strict_validation=strict_validation)\n"
        f"    Path({str(document)!r}).write_text({CONTINUOUS_DOCUMENT!r})\n"
    )
    if restore_original:
        replacement = tmp_path / "restored-document.md"
        mutation += (
            f"    Path({str(replacement)!r}).write_bytes({original!r})\n"
            f"    Path({str(replacement)!r}).replace(Path({str(document)!r}))\n"
        )
    extractor.write_text(extractor.read_text() + mutation + "    return space\n")
    receipt = tmp_path / "receipt.json"
    receipt.write_bytes(b"previous receipt, not evidence for this attempt\n")
    before = (receipt.read_bytes(), receipt.stat().st_mtime_ns)
    assert (
        cli.run(
            tmp_path,
            _cli_namespace(
                gnn_stub, "--document", str(document), "--receipt", str(receipt)
            ),
        )
        == 1
    )
    payload = json.loads(capsys.readouterr().out)
    assert payload["status"] == "error"
    assert payload["failure_reason"] == "document changed during verification"
    assert (receipt.read_bytes(), receipt.stat().st_mtime_ns) == before
    expected = original if restore_original else CONTINUOUS_DOCUMENT.encode()
    assert document.read_bytes() == expected


@pytest.mark.parametrize(
    "input_kind",
    [
        "document",
        "pin",
        "fep-source",
        "lean-source",
        "gnn-extractor",
        "gnn-schema",
        "gnn-lazy-source",
    ],
)
@pytest.mark.parametrize("alias_kind", ["direct", "resolved", "hardlink", "symlink"])
def test_verify_document_rejects_input_aliases_without_publication(
    tmp_path: Path,
    gnn_stub: Path,
    capsys: pytest.CaptureFixture[str],
    input_kind: str,
    alias_kind: str,
) -> None:
    document = _write_document(tmp_path, "finite.md", FINITE_DOCUMENT)
    extractor = gnn_stub / "src/gnn/extract/pomdp_extractor.py"
    if input_kind == "document":
        protected = document
    elif input_kind == "pin":
        protected = tmp_path / operations.PIN
        protected.parent.mkdir(parents=True, exist_ok=True)
        protected.write_text("{}\n")
    elif input_kind == "fep-source":
        protected = tmp_path / "src/fep_formal/source.py"
        protected.parent.mkdir(parents=True)
        protected.write_text("VALUE = 1\n")
    elif input_kind == "lean-source":
        protected = tmp_path / "lean/FepSketches/gnn_document.lean"
        protected.parent.mkdir(parents=True)
        protected.write_text("-- retained Lean input\n")
    elif input_kind == "gnn-extractor":
        protected = extractor
    elif input_kind == "gnn-schema":
        protected = gnn_stub / "src/gnn/schema/__init__.py"
    else:
        protected = gnn_stub / "src/gnn/lazy_source.py"
        protected.write_text("VALUE = 1\n")
        extractor.write_text(
            extractor.read_text() + "\n_original_extract = extract_pomdp_from_file\n"
            "def extract_pomdp_from_file(file_path, *, strict_validation=False):\n"
            "    import gnn.lazy_source\n"
            "    return _original_extract(file_path, strict_validation=strict_validation)\n"
        )
    receipt = tmp_path / "receipt.json"
    if alias_kind == "direct":
        receipt = protected
    elif alias_kind == "resolved":
        alias = tmp_path / "alias-directory"
        alias.symlink_to(protected.parent, target_is_directory=True)
        receipt = alias / protected.name
    elif alias_kind == "hardlink":
        receipt.hardlink_to(protected)
    else:
        receipt.symlink_to(protected)
    inputs = [document, protected, receipt, *gnn_stub.rglob("*.py")]
    before = {path: (path.read_bytes(), path.stat().st_mtime_ns) for path in inputs}
    assert (
        cli.run(
            tmp_path,
            _cli_namespace(
                gnn_stub, "--document", str(document), "--receipt", str(receipt)
            ),
        )
        == 1
    )
    payload = json.loads(capsys.readouterr().out)
    assert payload["status"] == "error"
    assert any(word in payload["failure_reason"] for word in ("alias", "symlink"))
    assert {
        path: (path.read_bytes(), path.stat().st_mtime_ns) for path in inputs
    } == before


@pytest.mark.parametrize(
    "fault",
    [
        "nonmodule",
        "missing_cached_file",
        "schema_not_callable",
        "missing_sections_route",
        "external_schema",
    ],
)
def test_cli_refuses_invalid_selected_module_boundaries_without_publication(
    tmp_path: Path,
    gnn_stub: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    fault: str,
) -> None:
    schema = gnn_stub / "src/gnn/schema/__init__.py"
    if fault == "nonmodule":
        monkeypatch.setitem(sys.modules, "gnn", object())
        message = "conflicting cached GNN module"
    elif fault == "missing_cached_file":
        cached = ModuleType("gnn")
        cached.__file__ = str(gnn_stub / "src/gnn/missing.py")
        monkeypatch.setitem(sys.modules, "gnn", cached)
        message = "cached GNN source is unavailable"
    elif fault == "schema_not_callable":
        schema.write_text(schema.read_text() + "\nparse_state_space = None\n")
        message = "selected GNN schema has no parse_state_space"
    elif fault == "missing_sections_route":
        schema.write_text(schema.read_text() + "\nvalidate_required_sections = None\n")
        message = "selected GNN schema has no validate_required_sections"
    else:
        external = tmp_path / "external_schema.py"
        schema.rename(external)
        schema.symlink_to(external)
        message = "selected GNN module origin is outside its source"
    document = _write_document(tmp_path, "finite.md", FINITE_DOCUMENT)
    receipt = tmp_path / "receipt.json"
    receipt.write_bytes(b"previous receipt\n")
    before = receipt.read_bytes(), receipt.stat().st_mtime_ns
    previous_path = sys.path[:]
    assert (
        cli.run(
            tmp_path,
            _cli_namespace(
                gnn_stub, "--document", str(document), "--receipt", str(receipt)
            ),
        )
        == 1
    )
    payload = json.loads(capsys.readouterr().out)
    assert payload["status"] == "error"
    assert message in payload["failure_reason"]
    assert (receipt.read_bytes(), receipt.stat().st_mtime_ns) == before
    assert sys.path == previous_path
    if fault == "nonmodule":
        assert not isinstance(sys.modules["gnn"], ModuleType)
    elif fault == "missing_cached_file":
        assert sys.modules["gnn"] is cached


@pytest.mark.parametrize(
    ("content", "code"),
    [
        ("## GNNSection\n", "GNN-E001"),
        (FINITE_DOCUMENT.replace("## ModelName", "## Annotation"), "GNN-E001"),
        (
            FINITE_DOCUMENT.replace(
                "## StateSpaceBlock\n", "## StateSpaceBlock\ninvalid declaration\n"
            ),
            "GNN-E005",
        ),
    ],
)
def test_source_failures_precede_the_probe_and_preserve_prior_receipts(
    tmp_path: Path,
    gnn_stub: Path,
    capsys: pytest.CaptureFixture[str],
    content: str,
    code: str,
) -> None:
    document = _write_document(tmp_path, "controller.MD", content)
    receipt = tmp_path / "receipt.json"
    with pytest.raises(ValueError, match=code):
        operations.verify_document(tmp_path, gnn_stub, document, receipt=receipt)
    assert not receipt.exists()

    receipt.write_bytes(b"previous receipt\n")
    before = receipt.read_bytes(), receipt.stat().st_mtime_ns
    args = _cli_namespace(
        gnn_stub,
        "--document",
        str(document),
        "--receipt",
        str(receipt),
        "--fail-on-warnings",
    )
    assert cli.run(tmp_path, args) == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["status"] == "error"
    assert code in payload["failure_reason"]
    assert "receipt" not in payload["details"]
    assert (receipt.read_bytes(), receipt.stat().st_mtime_ns) == before


@pytest.mark.serial_lean
def test_paired_source_validation_retains_verified_evidence(
    tmp_path: Path, gnn_checkout: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Run the selected reader's CLI and bridge over identical malformed bytes."""
    original = (REPO / operations.DOCUMENTS["finite"]).read_text(encoding="utf-8")
    document = _write_document(tmp_path, "controller.md", original)
    receipt = tmp_path / "controller.json"
    good = operations.verify_document(
        REPO, gnn_checkout, document, receipt=receipt, fail_on_warnings=True
    )
    assert good["status"] == "ok"
    before = receipt.read_bytes(), receipt.stat().st_mtime_ns
    capsys.readouterr()
    for content, code in [
        ("## GNNSection\n", "GNN-E001"),
        (
            original.replace(
                "## StateSpaceBlock\n", "## StateSpaceBlock\ninvalid declaration\n"
            ),
            "GNN-E005",
        ),
        (
            original.replace(
                "## StateSpaceBlock\n", "## StateSpaceBlock\nA[2,2,type=float]\n"
            ),
            "GNN-E004",
        ),
    ]:
        document.write_text(content, encoding="utf-8")
        result = subprocess.run(
            [
                sys.executable,
                "-IB",
                "-c",
                "import sys; sys.path.insert(0, sys.argv.pop(1)); from gnn.cli import main; sys.exit(main())",
                str(gnn_checkout / "src"),
                "validate",
                "--strict",
                "--json",
                str(document),
            ],
            capture_output=True,
            text=True,
            check=False,
            timeout=60,
        )
        assert result.returncode == 1, result.stderr
        assert code in {e["code"] for e in json.loads(result.stdout)["data"]["errors"]}
        args = _cli_namespace(
            gnn_checkout,
            "--document",
            str(document),
            "--receipt",
            str(receipt),
            "--fail-on-warnings",
        )
        assert cli.run(REPO, args) == 1
        assert code in json.loads(capsys.readouterr().out)["failure_reason"]
        assert (receipt.read_bytes(), receipt.stat().st_mtime_ns) == before
