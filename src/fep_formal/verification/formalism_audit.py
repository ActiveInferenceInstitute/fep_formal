"""Native declaration-resolution and axiom audit for reviewed formalisms."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from dataclasses import asdict, dataclass, fields
from io import StringIO
from pathlib import Path

from fep_formal import _SOURCE_RUNTIME_SHA256
from fep_formal.catalogue.generation import (
    fep_all_projection_drift,
    fep_all_projection_path,
)
from fep_formal.catalogue.registry import (
    BODY_MODULE_MANIFEST,
    _body_literal_error,
    body_source_relative_paths,
)
from fep_formal.catalogue.relations import EdgeKind, load_formalism_graph
from fep_formal.catalogue.semantics import load_theorem_maturity
from fep_formal.formal import (
    formal_aggregate_drift,
    formal_module_imports,
    formal_projection_drift,
    formal_projection_pairs,
    formal_resource_relative_paths,
    formal_theorem_modules,
)
from fep_formal.lean_source import lean_import_modules
from fep_formal.verification._jsonutil import load_strict_json
from fep_formal.verification._subprocess import run_process_group
from fep_formal.verification._toolchain import (
    find_executable,
    lean_version_matches_pin,
    resolved_mathlib_revision,
    subprocess_env,
)
from fep_formal.verification.environment import _check_mathlib_built

_WARNING_RE = re.compile(r"^.*warning:.*$", re.MULTILINE)
_ERROR_RE = re.compile(r"^.*error:.*$", re.MULTILINE)
_AXIOM_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*$")
_DEPENDS_MARKER = "' depends on axioms: ["
_NO_AXIOMS_MARKER = "' does not depend on any axioms"
_AXIOM_POLICY_VERSION = 1
_ALLOWED_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
# The complete, indented v4 catalogue is about 1.5 MiB.
_AUDIT_MAX_BYTES = 16 * 1024 * 1024
# A trusted declaration normally has one line and at most three axioms.
_MAX_AXIOM_RECORD_CHARS = 8192
_MAX_AXIOM_ERRORS = 64
# Capture the executing module code, without retaining a live frame.
# A timestamp-valid .pyc can supply an old build recipe while every
# import-time source hash already describes the current checkout.
_AUDIT_CODE = sys._getframe().f_code
_LAKE_OPTIONS = ("--no-cache", "--wfail", "--no-ansi", "--quiet")
_DIGEST_PATHS = (
    "config/catalogue_metadata.yaml",
    "config/theorem_maturity.yaml",
    "config/formalism_novelty.yaml",
    "config/formalism_relations.yaml",
    "src/fep_formal/catalogue/registry.py",
    # Bind both the import roster and the build recipe. Earlier v4 receipts
    # could resolve declarations from stale objects via `lake env lean`.
    "src/fep_formal/formal/manifest.py",
    "src/fep_formal/lean_source.py",
    "src/fep_formal/verification/formalism_audit.py",
    *body_source_relative_paths(),
    *(entry.lean_projection_relative_path for entry in BODY_MODULE_MANIFEST),
    "lean/lean-toolchain",
    "lean/lakefile.lean",
    "lean/lake-manifest.json",
)


@dataclass(frozen=True)
class FormalismEvidenceRecord:
    """Declaration-level provenance and native axiom evidence."""

    declaration: str
    source_roles: tuple[str, ...]
    source_ids: tuple[str, ...]
    formal_module: str
    resolved: bool
    axioms: tuple[str, ...]
    uses_sorry_ax: bool


@dataclass(frozen=True)
class FormalismAuditResult:
    """Fail-closed outcome of one native declaration/axiom probe."""

    schema_version: int
    kind: str
    complete: bool
    declaration_count: int
    evidence_count: int
    declarations_resolved: int
    warnings: tuple[str, ...]
    sorry_ax_detected: bool
    source_sha256: str
    lean_toolchain: str
    lean_version: str
    mathlib_revision: str
    axiom_policy_version: int
    returncode: int
    failure_reason: str
    evidence_declarations: tuple[str, ...]
    axiom_output: tuple[str, ...]
    axiom_parse_errors: tuple[str, ...]
    declaration_evidence: tuple[FormalismEvidenceRecord, ...]

    def as_dict(self) -> dict[str, object]:
        """Return a deterministic JSON-compatible payload."""
        payload = asdict(self)
        payload["warnings"] = list(self.warnings)
        payload["evidence_declarations"] = list(self.evidence_declarations)
        payload["axiom_output"] = list(self.axiom_output)
        payload["axiom_parse_errors"] = list(self.axiom_parse_errors)
        payload["declaration_evidence"] = [
            {
                "declaration": record.declaration,
                "source_roles": list(record.source_roles),
                "source_ids": list(record.source_ids),
                "formal_module": record.formal_module,
                "resolved": record.resolved,
                "axioms": list(record.axioms),
                "uses_sorry_ax": record.uses_sorry_ax,
            }
            for record in self.declaration_evidence
        ]
        return payload


def _primary_declarations(project_root: Path) -> tuple[str, ...]:
    audit = load_theorem_maturity(
        Path(project_root) / "config" / "theorem_maturity.yaml"
    )
    declarations = []
    for row in audit.records:
        digits = row.id.removeprefix("fep-")
        declarations.append(f"fep_fep{digits}.FEP{digits}.{row.primary_theorem}")
    return tuple(declarations)


def _evidence_declarations(project_root: Path) -> tuple[str, ...]:
    graph = load_formalism_graph(
        Path(project_root) / "config" / "formalism_relations.yaml"
    )
    declarations = {
        declaration for node in graph.capabilities for declaration in node.evidence
    }
    declarations.update(
        edge.witness
        for edge in graph.edges
        if edge.kind.is_theorem_witnessed and edge.witness is not None
    )
    declarations.update(formal_theorem_modules(project_root))
    return tuple(sorted(declarations))


def _declaration_sources(
    project_root: Path,
) -> tuple[tuple[str, ...], dict[str, tuple[tuple[str, str], ...]]]:
    """Return declaration closure and its authored semantic source pairs."""
    root = Path(project_root)
    maturity = load_theorem_maturity(root / "config" / "theorem_maturity.yaml")
    graph = load_formalism_graph(root / "config" / "formalism_relations.yaml")
    sources: dict[str, set[tuple[str, str]]] = {}
    primary: list[str] = []
    for row in maturity.records:
        digits = row.id.removeprefix("fep-")
        declaration = f"fep_fep{digits}.FEP{digits}.{row.primary_theorem}"
        primary.append(declaration)
        sources.setdefault(declaration, set()).add(("topic_primary", row.id))
    for node in graph.capabilities:
        for declaration in node.evidence:
            sources.setdefault(declaration, set()).add(("capability_evidence", node.id))
    for edge in graph.edges:
        if edge.kind.is_theorem_witnessed and edge.witness is not None:
            sources.setdefault(edge.witness, set()).add(
                (
                    "formal_relation"
                    if edge.kind is EdgeKind.FORMAL
                    else "formal_pairing",
                    f"{edge.source}->{edge.target}",
                )
            )
    for declaration, module in formal_theorem_modules(root).items():
        sources.setdefault(declaration, set()).add(("formal_module", module))
    evidence = _evidence_declarations(root)
    declarations = tuple(dict.fromkeys((*primary, *evidence)))
    return declarations, {
        declaration: tuple(sorted(sources[declaration])) for declaration in declarations
    }


def _read_axiom_list(
    first: str, lines: Iterator[str], declaration: str
) -> tuple[str, ...]:
    """Join wrapped lists in one pass. Stop at the first invalid token."""
    pieces = [first]
    size = len(first)
    while "]" not in pieces[-1]:
        line = next(lines, None)
        if line is None:
            raise ValueError(f"unterminated axiom list for {declaration}")
        size += len(line)
        if size > _MAX_AXIOM_RECORD_CHARS:
            raise ValueError(f"oversized axiom list for {declaration}")
        pieces.append(line.strip())
    body, _, trailing = " ".join(pieces).partition("]")
    if trailing.strip():
        raise ValueError(f"trailing text in axiom evidence for {declaration}")
    axioms = tuple(item.strip() for item in body.split(","))
    for axiom in axioms:
        if not _AXIOM_NAME_RE.fullmatch(axiom):
            raise ValueError(f"malformed axiom name for {declaration}: {axiom}")
    if len(set(axioms)) != len(axioms):
        raise ValueError(f"duplicate axiom name for {declaration}")
    return axioms


def parse_axiom_output(
    output: str,
    *,
    expected: tuple[str, ...] | None = None,
) -> tuple[dict[str, tuple[str, ...]], tuple[str, ...]]:
    """Parse Lean ``#print axioms`` records, including wrapped lists and primes.

    An unknown, malformed or duplicate record always invalidates the probe.
    Bound diagnostics even when replaying an untrusted receipt.
    """
    parsed: dict[str, tuple[str, ...]] = {}
    errors: list[str] = []
    expected_set = set(expected) if expected is not None else None

    def reject(message: str) -> None:
        if len(errors) < _MAX_AXIOM_ERRORS:
            errors.append(message[:512])
        elif len(errors) == _MAX_AXIOM_ERRORS:
            errors.append("additional axiom errors omitted")

    lines = iter(StringIO(output, newline=None))
    for raw in lines:
        line = raw.strip()
        if not line.startswith("'"):
            continue
        if len(line) > _MAX_AXIOM_RECORD_CHARS:
            reject("oversized axiom evidence line")
            continue
        depends_at = line.rfind(_DEPENDS_MARKER)
        empty_at = line.rfind(_NO_AXIOMS_MARKER)
        if depends_at <= 0 and empty_at <= 0:
            if "axiom" in line or "depend" in line:
                reject(f"malformed axiom evidence line: {line}")
            continue
        declaration = line[1 : depends_at if depends_at > 0 else empty_at]
        if not declaration or declaration.strip() != declaration:
            reject(f"malformed declaration in axiom evidence: {declaration!r}")
        elif expected_set is not None and declaration not in expected_set:
            reject(f"unexpected axiom evidence for {declaration}")
        elif declaration in parsed:
            reject(f"duplicate axiom evidence for {declaration}")
        elif depends_at > 0:
            try:
                parsed[declaration] = _read_axiom_list(
                    line[depends_at + len(_DEPENDS_MARKER) :], lines, declaration
                )
            except ValueError as exc:
                reject(str(exc))
        elif line[empty_at + len(_NO_AXIOMS_MARKER) :].strip():
            reject(f"trailing text in axiom evidence for {declaration}")
        else:
            parsed[declaration] = ()

    if expected is not None:
        for declaration in expected:
            if declaration not in parsed:
                reject(f"missing axiom evidence for {declaration}")
    return parsed, tuple(dict.fromkeys(errors))


def _canonical_axiom_output(
    declarations: tuple[str, ...], axiom_map: dict[str, tuple[str, ...]]
) -> tuple[str, ...]:
    """Normalize Lean's sometimes hard-wrapped axiom messages for receipts."""
    lines = []
    for declaration in declarations:
        if declaration not in axiom_map:
            continue
        axioms = axiom_map[declaration]
        if axioms:
            lines.append(f"'{declaration}' depends on axioms: [{', '.join(axioms)}]")
        else:
            lines.append(f"'{declaration}' does not depend on any axioms")
    return tuple(lines)


def _declaration_module(declaration: str, formal_modules: dict[str, str]) -> str:
    """Resolve actual declaration ownership, not the compatibility import facade."""
    if declaration in formal_modules:
        return formal_modules[declaration]
    prefix = declaration.partition(".")[0]
    if prefix.startswith("fep_fep"):
        topic = "fep-" + prefix.removeprefix("fep_fep")
        for entry in BODY_MODULE_MANIFEST:
            if topic in entry.bodies:
                return (
                    entry.lean_projection_relative_path.removeprefix("lean/")
                    .removesuffix(".lean")
                    .replace("/", ".")
                )
    raise ValueError(
        f"native declaration has no manifested module owner: {declaration}"
    )


def _declaration_records(
    project_root: Path,
    *,
    probe_succeeded: bool,
    axiom_map: dict[str, tuple[str, ...]],
    sorry_ax_detected: bool,
) -> tuple[FormalismEvidenceRecord, ...]:
    declarations, sources = _declaration_sources(project_root)
    formal_modules = formal_theorem_modules(project_root)
    records = []
    for declaration in declarations:
        pairs = sources[declaration]
        axioms = axiom_map.get(declaration, ())
        uses_sorry = "sorryAx" in axioms or (
            sorry_ax_detected and declaration not in axiom_map
        )
        records.append(
            FormalismEvidenceRecord(
                declaration=declaration,
                source_roles=tuple(role for role, _ in pairs),
                source_ids=tuple(source_id for _, source_id in pairs),
                formal_module=_declaration_module(declaration, formal_modules),
                resolved=probe_succeeded and declaration in axiom_map,
                axioms=axioms,
                uses_sorry_ax=uses_sorry,
            )
        )
    return tuple(records)


def build_formalism_probe(
    project_root: Path,
) -> tuple[str, tuple[str, ...], tuple[str, ...]]:
    """Build Lean source resolving all primaries and printing evidence axioms."""
    primary = _primary_declarations(project_root)
    evidence = _evidence_declarations(project_root)
    declarations = tuple(dict.fromkeys((*primary, *evidence)))
    lines = [
        "module",
        *(f"import {module}" for module in formal_module_imports()),
        "",
    ]
    lines.extend(f"#check {declaration}" for declaration in declarations)
    lines.append("")
    lines.extend(f"#print axioms {declaration}" for declaration in declarations)
    return "\n".join(lines).rstrip() + "\n", primary, evidence


def _local_import_error(root: Path) -> str:
    """Require every FepSketches dependency to have an audited projection."""
    # The probe can import a facade alone. Check its leaves and the generated
    # catalog too, without admitting arbitrary files found in the workspace.
    paths = [target for _, target in formal_projection_pairs(root)]
    if BODY_MODULE_MANIFEST:
        paths.append(fep_all_projection_path(root))
        paths.extend(
            root / entry.lean_projection_relative_path for entry in BODY_MODULE_MANIFEST
        )
    modules = {
        ".".join(path.relative_to(root / "lean").with_suffix("").parts): path
        for path in paths
    }
    for target in formal_module_imports():
        if target not in modules:
            return f"probe imports unmanifested Lean module {target}"
    for owner, path in modules.items():
        if not path.is_file():
            return f"missing Lean projection for {owner}"
        try:
            targets = lean_import_modules(path.read_text(encoding="utf-8"), strict=True)
        except (OSError, ValueError) as exc:
            return f"cannot read Lean imports for {owner}: {exc}"
        for target in targets:
            if target.partition(".")[0] == "FepSketches" and target not in modules:
                return f"{owner} imports unmanifested Lean module {target}"
    return ""


def _matches_audit_code(source: bytes) -> bool:
    """Compare the loaded recipe with a fresh compilation. Execute neither."""
    try:
        fresh = compile(source, _AUDIT_CODE.co_filename, "exec", dont_inherit=True)
    except (SyntaxError, ValueError, RecursionError):
        return False
    return fresh == _AUDIT_CODE


def _source_binding(project_root: Path) -> tuple[str, str]:
    """Hash audit inputs and check the same Python bytes against the import snapshot.

    A cached registry can still agree with old Lean shards after a body edit.
    Compare only the audit's Python owners, by package-relative name so an
    installed wheel can check a matching checkout without importing from it.
    """
    root = Path(project_root)
    digest = hashlib.sha256()
    changed_owners: list[str] = []
    body_owners = {entry.source_relative_path: entry for entry in BODY_MODULE_MANIFEST}
    relative_paths = tuple(Path(relative) for relative in _DIGEST_PATHS) + tuple(
        formal_resource_relative_paths()
    )
    for relative in relative_paths:
        path = root / relative
        relative_text = relative.as_posix()
        data = path.read_bytes() if path.is_file() else None
        if relative.suffix == ".py":
            owner = relative_text.removeprefix("src/fep_formal/")
            expected = _SOURCE_RUNTIME_SHA256.get(owner)
            entry = body_owners.get(relative_text)
            if (
                data is None
                or hashlib.sha256(data).hexdigest() != expected
                or (entry is not None and _body_literal_error(data, entry.bodies))
                or (
                    owner == "verification/formalism_audit.py"
                    and not _matches_audit_code(data)
                )
            ):
                changed_owners.append(owner)
        digest.update(relative_text.encode("utf-8"))
        digest.update(b"\0")
        digest.update(data or b"")
        digest.update(b"\0")
    error = ""
    if changed_owners:
        names = ", ".join(changed_owners)
        error = f"selected Python owners disagree with imported runtime: {names}"
    return digest.hexdigest(), error


def _source_digest(project_root: Path) -> str:
    """Identify the selected bytes even when the runtime cannot audit them."""
    return _source_binding(project_root)[0]


def _toolchain(project_root: Path) -> str:
    path = Path(project_root) / "lean" / "lean-toolchain"
    return path.read_text(encoding="utf-8").strip() if path.is_file() else ""


def _mathlib_revision(project_root: Path) -> str:
    """Return the exact Mathlib Git revision resolved by Lake."""
    return resolved_mathlib_revision(Path(project_root) / "lean")


def _audit_env(lean_dir: Path) -> dict[str, str]:
    # Lake can fetch missing Git packages even when loading a workspace for
    # `env`. Disable Git transports as well as Lake's remote build caches.
    return {**subprocess_env(lean_dir), "GIT_ALLOW_PROTOCOL": ""}


def _probe_lean_version(
    lake: str,
    lean_dir: Path,
    *,
    timeout: int = 120,
) -> tuple[str, str]:
    """Record the compiler identity in the pinned Lake environment."""
    try:
        completed = run_process_group(
            [lake, *_LAKE_OPTIONS, "env", "lean", "--version"],
            cwd=lean_dir,
            env=_audit_env(lean_dir),
            timeout=timeout,
            check=False,
        )
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        return "", f"cannot identify resolved Lean compiler: {exc}"
    output = "\n".join((completed.stdout or "", completed.stderr or "")).strip()
    first_line = output.splitlines()[0] if output else ""
    if diagnostic := _ERROR_RE.search(output) or _WARNING_RE.search(output):
        return "", f"cannot identify resolved Lean compiler: {diagnostic[0][:1024]}"
    if completed.returncode != 0 or not first_line:
        return "", "resolved Lean compiler did not report a version"
    return first_line, ""


def _failed_result(
    project_root: Path,
    declarations: tuple[str, ...],
    evidence: tuple[str, ...],
    reason: str,
    *,
    lean_version: str = "",
) -> FormalismAuditResult:
    return FormalismAuditResult(
        schema_version=4,
        kind="formalism-declaration-audit",
        complete=False,
        declaration_count=len(declarations),
        evidence_count=len(evidence),
        declarations_resolved=0,
        warnings=(),
        sorry_ax_detected=False,
        source_sha256=_source_digest(project_root),
        lean_toolchain=_toolchain(project_root),
        lean_version=lean_version,
        mathlib_revision=_mathlib_revision(project_root),
        axiom_policy_version=_AXIOM_POLICY_VERSION,
        returncode=127,
        failure_reason=reason,
        evidence_declarations=evidence,
        axiom_output=(),
        axiom_parse_errors=(),
        declaration_evidence=_declaration_records(
            project_root,
            probe_succeeded=False,
            axiom_map={},
            sorry_ax_detected=False,
        ),
    )


def run_formalism_audit(
    project_root: Path, *, timeout: int = 300
) -> FormalismAuditResult:
    """Build imports and check declarations with a timeout per subprocess.

    The version query is capped at 120 seconds. The import build and probe
    share one Lake invocation with the full requested timeout.
    """
    root = Path(project_root)
    source_digest, owner_error = _source_binding(root)
    probe, primary, evidence = build_formalism_probe(root)
    declarations = tuple(dict.fromkeys((*primary, *evidence)))
    if owner_error:
        return _failed_result(root, declarations, evidence, owner_error)
    aggregate_drift = fep_all_projection_drift(root)
    if aggregate_drift:
        return _failed_result(
            root,
            declarations,
            evidence,
            "whole-catalog Lean projection is stale",
        )
    if formal_aggregate_drift(root):
        return _failed_result(
            root,
            declarations,
            evidence,
            "formal composition aggregate is stale",
        )
    if import_error := _local_import_error(root):
        return _failed_result(root, declarations, evidence, import_error)
    drift = formal_projection_drift(root)
    if drift:
        return _failed_result(
            root, declarations, evidence, "formal Lean workspace projection is stale"
        )
    lean_dir = (root / "lean").absolute()
    lake = find_executable("lake", lean_dir)
    if lake is None:
        return _failed_result(
            root, declarations, evidence, "pinned lake executable is unavailable"
        )
    mathlib_revision = _mathlib_revision(root)
    if not mathlib_revision:
        return _failed_result(
            root,
            declarations,
            evidence,
            "resolved Mathlib revision is unavailable from lake-manifest.json",
        )
    mathlib_ready, reason = _check_mathlib_built(root)
    if not mathlib_ready:
        return _failed_result(
            root,
            declarations,
            evidence,
            f"Mathlib prerequisite unavailable. Run fep-formal setup first. {reason}",
        )
    lean_version, version_error = _probe_lean_version(
        lake, lean_dir, timeout=min(timeout, 120)
    )
    if version_error:
        return _failed_result(
            root,
            declarations,
            evidence,
            version_error,
            lean_version=lean_version,
        )
    if not lean_version_matches_pin(lean_version, _toolchain(root)):
        return _failed_result(
            root,
            declarations,
            evidence,
            "resolved Lean compiler version does not match the pinned toolchain",
            lean_version=lean_version,
        )

    sketches = lean_dir / "FepSketches"
    try:
        sketches.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(
            prefix="formalism_audit_", dir=sketches
        ) as scratch:
            probe_path = Path(scratch) / "Probe.lean"
            probe_path.write_text(probe, encoding="utf-8")
            # Pinned Lake's `lean` builds the actual import closure before
            # spawning Lean with the resulting module setup. Lake hashes the
            # source text and import traces on each run. Never use `--old`,
            # which permits a timestamp-only fallback on a trace mismatch.
            completed = run_process_group(
                [lake, *_LAKE_OPTIONS, "lean", str(probe_path.relative_to(lean_dir))],
                cwd=lean_dir,
                # Keep Lake's temporary --setup file with our probe.
                env={**_audit_env(lean_dir), "TMPDIR": scratch},
                timeout=timeout,
                check=False,
            )
        output = "\n".join((completed.stdout or "", completed.stderr or ""))
        returncode = completed.returncode
        failure_reason = ""
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        output = ""
        returncode = 124 if isinstance(exc, subprocess.TimeoutExpired) else 126
        failure_reason = f"Lean import build or declaration probe failed: {exc}"

    warnings = tuple(_WARNING_RE.findall(output))
    error = _ERROR_RE.search(output)
    probe_succeeded = returncode == 0 and error is None
    if not probe_succeeded and not failure_reason:
        detail = error[0] if error else output.strip().partition("\n")[0]
        detail = detail[:1024] or f"exit status {returncode}"
        failure_reason = f"Lean import build or declaration probe failed: {detail}"
    sorry_ax = "sorryAx" in output
    # A failed build may never have started the probe. Its logs cannot supply
    # axiom evidence, even if they contain plausible #print output.
    axiom_map: dict[str, tuple[str, ...]] = {}
    axiom_parse_errors: tuple[str, ...] = ()
    if probe_succeeded:
        axiom_map, axiom_parse_errors = parse_axiom_output(
            output, expected=declarations
        )
    axiom_output = _canonical_axiom_output(declarations, axiom_map)
    unapproved_axioms = tuple(
        sorted(
            {
                axiom
                for axioms in axiom_map.values()
                for axiom in axioms
                if axiom not in _ALLOWED_AXIOMS
            }
        )
    )
    declaration_evidence = _declaration_records(
        root,
        probe_succeeded=probe_succeeded,
        axiom_map=axiom_map,
        sorry_ax_detected=sorry_ax,
    )
    declarations_resolved = sum(record.resolved for record in declaration_evidence)
    if not failure_reason and (
        _source_binding(root) != (source_digest, "")
        or fep_all_projection_drift(root)
        or formal_projection_drift(root)
        or tuple(row.declaration for row in declaration_evidence) != declarations
    ):
        failure_reason = "formalism sources or projections changed during the audit"
    if warnings and not failure_reason:
        failure_reason = "Lean declaration probe emitted warnings"
    if sorry_ax and not failure_reason:
        failure_reason = "Lean declaration evidence depends on sorryAx"
    if axiom_parse_errors and not failure_reason:
        failure_reason = "; ".join(axiom_parse_errors)
    if unapproved_axioms and not failure_reason:
        failure_reason = (
            "Lean declaration evidence uses unapproved axioms: "
            + ", ".join(unapproved_axioms)
        )
    if declarations_resolved != len(declarations) and not failure_reason:
        missing_count = len(declarations) - declarations_resolved
        failure_reason = (
            f"Lean axiom probe omitted evidence for {missing_count} declaration(s)"
        )
    return FormalismAuditResult(
        schema_version=4,
        kind="formalism-declaration-audit",
        complete=not failure_reason,
        declaration_count=len(declarations),
        evidence_count=len(evidence),
        declarations_resolved=declarations_resolved,
        warnings=warnings,
        sorry_ax_detected=sorry_ax,
        source_sha256=source_digest,
        lean_toolchain=_toolchain(root),
        lean_version=lean_version,
        mathlib_revision=mathlib_revision,
        axiom_policy_version=_AXIOM_POLICY_VERSION,
        returncode=returncode,
        failure_reason=failure_reason,
        evidence_declarations=evidence,
        axiom_output=axiom_output,
        axiom_parse_errors=axiom_parse_errors,
        declaration_evidence=declaration_evidence,
    )


def write_formalism_audit_receipt(path: Path, result: FormalismAuditResult) -> Path:
    """Atomically write the declaration-audit receipt."""
    destination = Path(path)
    destination.parent.mkdir(parents=True, exist_ok=True)
    fd, raw_path = tempfile.mkstemp(
        prefix=f".{destination.name}.", dir=destination.parent
    )
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            json.dump(result.as_dict(), handle, indent=2, sort_keys=True)
            handle.write("\n")
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(raw_path, destination)
    except Exception:
        Path(raw_path).unlink(missing_ok=True)
        raise
    return destination


def validate_formalism_audit_receipt(path: Path, project_root: Path) -> tuple[str, ...]:
    """Validate a stored audit receipt against live canonical owners."""
    _, errors = _validated_formalism_audit(path, project_root)
    return errors


@dataclass(frozen=True)
class _AuditSnapshot:
    """The bytes identified by the digest are exactly the ones validated."""

    sha256: str
    payload: dict[str, object]


def _validated_formalism_audit(
    path: Path, project_root: Path
) -> tuple[_AuditSnapshot | None, tuple[str, ...]]:
    """Read once so a consumer never reopens a receipt after validation."""
    path = Path(path)
    try:
        if path.is_symlink() or not path.is_file():
            raise ValueError("expected a regular file")
        with path.open("rb") as handle:
            raw = handle.read(_AUDIT_MAX_BYTES + 1)
        if len(raw) > _AUDIT_MAX_BYTES:
            raise ValueError("oversized formalism audit receipt")
        payload = load_strict_json(raw.decode("utf-8"))
    except (OSError, ValueError) as exc:
        return None, (f"cannot read formalism audit receipt: {exc}",)
    if not isinstance(payload, dict):
        return None, ("formalism audit receipt must be a JSON object",)
    errors = _audit_payload_errors(payload, Path(project_root))
    if errors:
        return None, errors
    return _AuditSnapshot(hashlib.sha256(raw).hexdigest(), payload), ()


def _audit_payload_errors(payload: dict[str, object], root: Path) -> tuple[str, ...]:
    """Bind the complete v4 receipt to current sources and the pinned tools."""

    try:
        aggregate_drift = fep_all_projection_drift(root)
        composition_aggregate_drift = formal_aggregate_drift(root)
        resource_drift = formal_projection_drift(root)
        import_error = _local_import_error(root)
        live_source_digest, owner_error = _source_binding(root)
        live_toolchain = _toolchain(root)
        live_mathlib_revision = _mathlib_revision(root)
        declarations, source_map = _declaration_sources(root)
        formal_modules = formal_theorem_modules(root)
        modules = {
            name: _declaration_module(name, formal_modules) for name in declarations
        }
        evidence = _evidence_declarations(root)
    except (OSError, TypeError, ValueError, UnicodeError) as exc:
        return (f"live formalism owners cannot be loaded: {exc}",)

    errors: list[str] = []
    if owner_error:
        errors.append(owner_error)
    if import_error:
        errors.append(import_error)
    if payload.keys() != {field.name for field in fields(FormalismAuditResult)}:
        errors.append("receipt fields do not match the formalism audit schema")
    for name in (
        "schema_version",
        "axiom_policy_version",
        "declaration_count",
        "evidence_count",
        "declarations_resolved",
    ):
        if type(payload.get(name)) is not int:
            errors.append(f"receipt {name} must be an integer")
    if aggregate_drift:
        errors.append("live whole-catalog Lean projection is stale")
    if composition_aggregate_drift:
        errors.append("live formal composition aggregate is stale")
    if resource_drift:
        errors.append("live formal Lean workspace projection is stale")
    if payload.get("schema_version") != 4:
        errors.append("receipt schema_version must be 4")
    if payload.get("kind") != "formalism-declaration-audit":
        errors.append("receipt kind is not formalism-declaration-audit")
    if payload.get("source_sha256") != live_source_digest:
        errors.append("receipt source_sha256 does not match canonical owners")
    if payload.get("lean_toolchain") != live_toolchain:
        errors.append("receipt lean_toolchain does not match the live pin")
    lean_version = payload.get("lean_version")
    if not isinstance(lean_version, str) or not lean_version_matches_pin(
        lean_version, live_toolchain
    ):
        errors.append("receipt lean_version does not match the live pin")
    if (
        not live_mathlib_revision
        or payload.get("mathlib_revision") != live_mathlib_revision
    ):
        errors.append("receipt mathlib_revision does not match lake-manifest.json")
    if payload.get("axiom_policy_version") != _AXIOM_POLICY_VERSION:
        errors.append("receipt axiom policy version is unsupported")

    if payload.get("declaration_count") != len(declarations):
        errors.append("receipt declaration_count does not match canonical closure")
    if payload.get("evidence_count") != len(evidence):
        errors.append("receipt evidence_count does not match canonical evidence")
    if payload.get("evidence_declarations") != list(evidence):
        errors.append("receipt evidence declarations do not match canonical evidence")
    if type(payload.get("returncode")) is not int or payload.get("returncode") != 0:
        errors.append("receipt returncode must be 0")
    if payload.get("warnings") != []:
        errors.append("receipt warnings must be empty")
    if payload.get("complete") is not True:
        errors.append("receipt is incomplete")
    if payload.get("failure_reason") != "":
        errors.append("receipt failure_reason must be empty")
    if payload.get("sorry_ax_detected") is not False:
        errors.append("receipt reports sorryAx")
    parsed_axioms = _check_axiom_evidence(payload, declarations, errors)
    _check_declaration_records(
        payload, declarations, source_map, modules, parsed_axioms, errors
    )
    return tuple(dict.fromkeys(errors))


def _check_declaration_records(
    payload: dict[str, object],
    declarations: tuple[str, ...],
    source_map: dict[str, tuple[tuple[str, str], ...]],
    modules: dict[str, str],
    parsed_axioms: dict[str, tuple[str, ...]],
    errors: list[str],
) -> None:
    """Check every role, owner, resolution flag and axiom in canonical order."""
    raw_records = payload.get("declaration_evidence")
    if not isinstance(raw_records, list):
        errors.append("receipt declaration_evidence must be a list")
        raw_records = []
    record_declarations = [
        record.get("declaration") if isinstance(record, dict) else None
        for record in raw_records
    ]
    if record_declarations != list(declarations):
        errors.append("receipt declaration evidence does not match canonical closure")

    resolved_count = 0
    uses_sorry_ax = False
    expected_fields = {field.name for field in fields(FormalismEvidenceRecord)}
    for record in raw_records:
        if not isinstance(record, dict):
            errors.append("receipt declaration evidence contains a non-object")
            continue
        if record.keys() != expected_fields:
            errors.append("receipt record fields do not match the evidence schema")
        declaration = record.get("declaration")
        if not isinstance(declaration, str) or declaration not in source_map:
            continue
        expected_pairs = source_map[declaration]
        if record.get("source_roles") != [role for role, _ in expected_pairs]:
            errors.append(f"receipt source roles drifted for {declaration}")
        if record.get("source_ids") != [source_id for _, source_id in expected_pairs]:
            errors.append(f"receipt source IDs drifted for {declaration}")
        if record.get("formal_module") != modules[declaration]:
            errors.append(f"receipt formal module drifted for {declaration}")
        if not isinstance(record.get("resolved"), bool):
            errors.append(f"receipt resolved flag is invalid for {declaration}")
        elif record["resolved"]:
            resolved_count += 1
        axioms = record.get("axioms")
        if not isinstance(axioms, list) or not all(
            isinstance(item, str) and item for item in axioms
        ):
            errors.append(f"receipt axioms are invalid for {declaration}")
        elif any(item not in _ALLOWED_AXIOMS for item in axioms):
            errors.append(f"receipt axioms violate policy for {declaration}")
        if declaration in parsed_axioms and axioms != list(parsed_axioms[declaration]):
            errors.append(f"receipt axiom evidence drifted for {declaration}")
        if not isinstance(record.get("uses_sorry_ax"), bool):
            errors.append(f"receipt sorryAx flag is invalid for {declaration}")
        elif record["uses_sorry_ax"]:
            uses_sorry_ax = True

    if payload.get("declarations_resolved") != resolved_count:
        errors.append("receipt declarations_resolved does not match resolved evidence")
    if payload.get("declarations_resolved") != len(declarations):
        errors.append("receipt declarations_resolved must equal declaration_count")
    if resolved_count != len(declarations):
        errors.append("receipt contains unresolved declaration evidence")
    if uses_sorry_ax:
        errors.append("receipt declaration evidence reports sorryAx")


def _check_axiom_evidence(
    payload: dict[str, object], declarations: tuple[str, ...], errors: list[str]
) -> dict[str, tuple[str, ...]]:
    """Reparse the compiler evidence before trusting any record's axiom list."""
    raw_axiom_output = payload.get("axiom_output")
    if not isinstance(raw_axiom_output, list) or not all(
        isinstance(line, str) for line in raw_axiom_output
    ):
        errors.append("receipt axiom_output must be a list of strings")
        raw_axiom_output = []
    if len(raw_axiom_output) != len(declarations):
        errors.append("receipt axiom output does not cover the declaration closure")
        return {}
    parsed_axioms, reparsed_errors = parse_axiom_output(
        "\n".join(raw_axiom_output),
        expected=declarations,
    )
    if payload.get("axiom_parse_errors") != []:
        errors.append("receipt axiom_parse_errors must be empty")
    if reparsed_errors:
        errors.append("receipt axiom output is ambiguous or malformed")
    if any(
        axiom not in _ALLOWED_AXIOMS
        for axioms in parsed_axioms.values()
        for axiom in axioms
    ):
        errors.append("receipt axiom output violates the trusted policy")
    if set(parsed_axioms) != set(declarations):
        errors.append("receipt axiom output does not cover the declaration closure")
    elif raw_axiom_output != list(_canonical_axiom_output(declarations, parsed_axioms)):
        errors.append("receipt axiom output is not in canonical form")
    return parsed_axioms
