"""Explicit bridge emission and read-only source/artifact verification."""

from __future__ import annotations

import importlib
import json
import os
import subprocess
import sys
import tempfile
from collections.abc import Iterable, Iterator
from contextlib import contextmanager
from importlib.machinery import PathFinder
from pathlib import Path
from threading import RLock
from types import ModuleType
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from fep_formal.methods import MathematicalPositioning

from fep_formal.bridge.certificates import (
    TOLERANCE,
    _semantic_json,
    audit_semantic_witness,
    compare,
    render_markdown,
)
from fep_formal.bridge.custody import (
    FRESH,
    binding_digest,
    contained_file,
    fingerprint,
    refresh_signature,
    valid_commit,
    validate_binding,
    write_json,
    write_text,
)
from fep_formal.output.fsutil import sha256_bytes

PIN = "specs/gnn-bridge-w2-source-custody/source-pin.json"
EMITTERS = {
    "finite": "specs/gnn-bridge-p1-finite-spike/projection.py",
    "continuous": "specs/gnn-bridge-p4b-continuous-emission/projection_continuous.py",
}
DOCUMENTS = {
    "finite": "specs/gnn-bridge-p1-finite-spike/gnn-input/FepLeanSymmetricBool.md",
    "continuous": "specs/gnn-bridge-p4b-continuous-emission/gnn-input/FepLeanContinuousOU.md",
}
CONTRACT = "docs/design/gnn-bridge/bridge-contract.md"
MIRROR = "docs/other/fep_lean/bridge-contract.md"
SYNTAX_PIN = "specs/gnn-bridge-w1-bridge-operations/syntax-pin.json"
SYNTAX_FILES = ("docs/gnn/gnn_syntax.md", "src/gnn/pipeline/step_registry.py")


def owner_roster(root: Path, repository: str) -> list[str]:
    """Discover relevant owners; validation also rejects additions/deletions."""
    patterns: tuple[str, ...]
    if repository == "fep_lean":
        fixed = [
            "pyproject.toml",
            "uv.lock",
            "compat/fep-lean/pyproject.toml",
            "src/fep_lean/py.typed",
            "lean/lean-toolchain",
            "lean/lakefile.lean",
            "lean/lake-manifest.json",
            CONTRACT,
            *EMITTERS.values(),
        ]
        patterns = (
            "src/fep_formal/**/*.py",
            "src/fep_formal/formal/**/*.lean",
            "src/fep_lean/**/*.py",
            "src/fep_lean/**/*.pyi",
        )
    elif repository == "gnn":
        # GNN owns its implementation tree. The bridge binds only the declared
        # notation contract below: the entry point, the syntax reference, the
        # step registry, the mirrored contract, and the dependency manifests.
        # Emitted-document freshness is verified at run time by ``emit --check``,
        # so pinning every ``src/gnn/**/*.py`` implementation file is unnecessary
        # and would let any GNN implementation change re-drift the pair.
        fixed = [
            "pyproject.toml",
            "uv.lock",
            "src/gnn/main.py",
            MIRROR,
            *SYNTAX_FILES,
        ]
        patterns = ()
    else:
        raise ValueError("unknown repository")
    return sorted(
        set(fixed)
        | {
            p.relative_to(root).as_posix()
            for pattern in patterns
            for p in root.glob(pattern)
        }
    )


def _checkout_git(root: Path, *args: str, timeout: int = 15) -> bytes:
    """Inspect the selected checkout independently of the caller's Git state."""
    env = {
        key: value
        for key, value in os.environ.items()
        if not key.upper().startswith("GIT_")
    }
    env["GIT_NO_LAZY_FETCH"] = "1"
    try:
        return subprocess.run(
            ["git", "--no-optional-locks", "--no-replace-objects", *args],
            cwd=root,
            env=env,
            check=True,
            capture_output=True,
            timeout=timeout,
        ).stdout
    except subprocess.SubprocessError as exc:
        raise ValueError(
            f"cannot inspect Git checkout at {root}: {args[0]} failed"
        ) from exc


def _head(root: Path) -> str:
    """Require the named worktree itself, including a linked worktree."""
    if (root / ".git").is_symlink():
        raise ValueError(f"refusing a symlinked Git directory at {root}")
    output = _checkout_git(
        root, "rev-parse", "--show-toplevel", "--verify", "HEAD^{commit}"
    )
    # Split from the right so whitespace and newlines in the path survive.
    top, _, revision = output.removesuffix(b"\n").rpartition(b"\n")
    if os.name == "nt":
        top = top.removesuffix(b"\r")
    if not top or not root.samefile(os.fsdecode(top)):
        raise ValueError(f"source root must be the Git checkout top level: {root}")
    if (root / ".git").is_file():
        # A copied linked checkout can still name the original HEAD and
        # index. Its administrative directory must point back to this root.
        admin = Path(
            os.fsdecode(
                _checkout_git(root, "rev-parse", "--absolute-git-dir").rstrip(b"\r\n")
            )
        )
        if (admin / "commondir").is_file():
            backlink = (admin / "gitdir").read_bytes().rstrip(b"\r\n")
            registered = admin / os.fsdecode(backlink)
            if registered.name != ".git" or not registered.parent.samefile(root):
                raise ValueError(f"linked Git worktree is registered elsewhere: {root}")
    head = revision.decode("ascii").strip()
    if not valid_commit(head):
        raise ValueError(f"invalid Git HEAD at {root}")
    return head


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def _reject_nonfinite_constant(token: str) -> float:
    raise ValueError(f"non-finite JSON constant: {token}")


def read_object(path: Path) -> dict[str, Any]:
    """Parse one custody JSON object; reject duplicate keys and NaN/Infinity.

    The custody PIN anchors the bridge, so last-key-wins silently accepting a
    duplicated ``owners``/``commit`` key is unacceptable: every sibling
    receipt engine already rejects both.
    """
    try:
        result = json.loads(
            path.read_text(encoding="utf-8"),
            object_pairs_hook=_reject_duplicate_keys,
            parse_constant=_reject_nonfinite_constant,
        )
    except (json.JSONDecodeError, RecursionError) as exc:
        raise ValueError(f"invalid JSON in {path.name}: {exc}") from exc
    if not isinstance(result, dict):
        raise TypeError(f"JSON root must be an object: {path.name}")
    return result


def pin_sources(root: Path, gnn: Path) -> dict[str, Any]:
    """Explicitly seal current owner bytes. Does not bless any existing receipt."""
    pin: dict[str, Any] = {"schema_version": 1}
    checkouts = (("fep_lean", root), ("gnn", gnn))
    for key, checkout in checkouts:
        pin[key] = {
            "commit": _head(checkout),
            "owners": fingerprint(checkout, owner_roster(checkout, key)),
        }
    if check_sources(root, gnn, pin) or any(
        _head(checkout) != pin[key]["commit"] for key, checkout in checkouts
    ):
        raise ValueError("source owners or revisions changed during pinning")
    write_json(root / PIN, pin)
    return pin


def _valid_pin_schema(pin: object) -> bool:
    if not isinstance(pin, dict):
        return False
    version = pin.get("schema_version")
    return type(version) is int and version == 1


def check_sources(root: Path, gnn: Path, pin: dict[str, Any]) -> list[str]:
    errors = []
    if not _valid_pin_schema(pin):
        errors.append("unsupported source pin schema")
    for key, checkout in (("fep_lean", root), ("gnn", gnn)):
        entry = pin.get(key)
        if (
            not isinstance(entry, dict)
            or not valid_commit(entry.get("commit"))
            or not isinstance(entry.get("owners"), dict)
        ):
            errors.append(f"malformed {key} source binding")
            continue
        errors.extend(
            f"{key}: {error}"
            for error in validate_binding(
                checkout, entry["owners"], owner_roster(checkout, key)
            )
        )
    return errors


def _emitter(root: Path, model: str, expected_digest: str) -> ModuleType:
    path = contained_file(root, EMITTERS[model])
    source = path.read_bytes()
    if sha256_bytes(source) != expected_digest:
        raise ValueError("emitter source changed after custody validation")
    # Execute exactly the verified source, never timestamp-valid cached bytecode.
    module = ModuleType(f"bridge_{model}_emitter")
    module.__file__ = str(path)
    exec(compile(source, str(path), "exec"), module.__dict__)  # noqa: S102 -- pinned local emitter source
    return module


def projected_document(root: Path, model: str, pin: dict[str, Any]) -> str:
    if model not in EMITTERS:
        raise ValueError("unknown bridge model")
    module = _emitter(root, model, pin["fep_lean"]["owners"][EMITTERS[model]])
    document = str(
        module.build_document(pin["fep_lean"]["commit"], pin["gnn"]["commit"])
    )
    return document + (
        f"source_owners_sha256: {binding_digest(pin['fep_lean']['owners'])}\n"
        f"pipeline_owners_sha256: {binding_digest(pin['gnn']['owners'])}\n"
    )


def emit(
    root: Path, gnn: Path, model: str, *, check: bool = False, refresh: bool = False
) -> bool:
    pin = read_object(root / PIN)
    errors = check_sources(root, gnn, pin)
    if errors:
        raise ValueError("source pin is stale: " + "; ".join(errors))
    document = projected_document(root, model, pin)
    path = root / DOCUMENTS[model]
    if check:
        return path.is_file() and path.read_text(encoding="utf-8") == document
    if refresh:
        refresh_signature(path, document)
    else:
        write_text(path, document)
    return True


def _contract_body(text: str) -> str:
    return "\n".join(
        line
        for line in text.splitlines()
        if not line.startswith(("| Canonical copy |", "| Mirror copy |"))
    )


def status(root: Path, gnn: Path) -> dict[str, Any]:
    """Inspect both models and all owners. Never invoke an emitting subprocess."""
    checks: dict[str, dict[str, Any]] = {}
    try:
        pin = read_object(root / PIN)
        errors = check_sources(root, gnn, pin)
        checks["source_binding"] = {"passed": not errors, "errors": errors}
        for model in DOCUMENTS:
            fresh = emit(root, gnn, model, check=True) if not errors else False
            checks[f"{model}_freshness"] = {
                "passed": fresh,
                "status": FRESH if fresh else "STALE",
            }
    except (ValueError, OSError, KeyError, TypeError) as exc:
        checks["source_binding"] = {"passed": False, "errors": [str(exc)]}
    try:
        syntax_pin = read_object(root / SYNTAX_PIN)
        actual = fingerprint(gnn, SYNTAX_FILES)
        checks["syntax_surface"] = {
            "passed": all(actual[name] == syntax_pin.get(name) for name in SYNTAX_FILES)
        }
        checks["contract_mirror"] = {
            "passed": _contract_body((root / CONTRACT).read_text())
            == _contract_body((gnn / MIRROR).read_text())
        }
        from fep_formal.formal.manifest import FORMAL_MODULES

        drift = [
            m.resource
            for m in FORMAL_MODULES
            if (root / "src/fep_formal/formal" / m.resource).read_bytes()
            != (root / "lean/FepSketches" / m.resource).read_bytes()
        ]
        checks["formal_projection"] = {"passed": not drift, "drift": drift}
    except (ValueError, OSError, KeyError, TypeError) as exc:
        checks["contracts"] = {"passed": False, "errors": [str(exc)]}
    passed = all(check["passed"] for check in checks.values())
    return {
        "schema_version": 1,
        "status": "ok" if passed else "error",
        "checks": checks,
        "evidence_plane": "bridge source and artifact custody",
        "native_claim_ready": False,
    }


def certificate_receipt(
    root: Path, gnn: Path, results: Path, *, tolerance: float = TOLERANCE
) -> dict[str, Any]:
    """Evaluate one explicit result artifact; records agreement, never a proof."""
    pin = read_object(root / PIN)
    errors = check_sources(root, gnn, pin)
    if errors:
        raise ValueError("stale source pin: " + "; ".join(errors))
    if not emit(root, gnn, "finite", check=True):
        raise ValueError("finite document is stale")
    relative = results.resolve().relative_to(root.resolve()).as_posix()
    artifacts = fingerprint(root, [relative, DOCUMENTS["finite"]])
    payload = read_object(results)
    certificates, observations, ok = compare(payload, tolerance)
    if fingerprint(root, artifacts) != artifacts or check_sources(root, gnn, pin):
        raise ValueError("sources or artifacts changed during comparison")
    return {
        "schema_version": 1,
        "source_pin": pin,
        "artifacts": artifacts,
        "results_path": relative,
        "tolerance": tolerance,
        "policy_match": tolerance == TOLERANCE,
        "all_certificates_pass": ok,
        "certificates": certificates,
        "observations": observations,
        "evidence_plane": "numerical comparison of an identified artifact",
        "native_claim_ready": False,
        "execution_source_verified": False,
    }


def validate_certificate(root: Path, gnn: Path, receipt: dict[str, Any]) -> list[str]:
    """Recompute the whole comparison and binding; never trust a passed flag."""
    try:
        pin = read_object(root / PIN)
        source_pin = receipt.get("source_pin")
        if not _valid_pin_schema(source_pin) or source_pin != pin:
            return ["certificate source pin mismatch"]
        results = root / receipt["results_path"]
        expected = certificate_receipt(
            root, gnn, results, tolerance=receipt["tolerance"]
        )
        if (
            expected != receipt
            or not expected["all_certificates_pass"]
            or not expected["policy_match"]
        ):
            return ["certificate content, numeric result, or tolerance policy mismatch"]
        return []
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return [str(exc)]


def _bridge_input_paths(root: Path, gnn: Path) -> tuple[Path, ...]:
    """Protect source owners and retained bridge inputs without changing a pin."""
    from fep_formal.formal.manifest import FORMAL_MODULES

    return (
        root / PIN,
        root / SYNTAX_PIN,
        *(root / name for name in DOCUMENTS.values()),
        *(root / name for name in owner_roster(root, "fep_lean")),
        *(root / "lean/FepSketches" / module.resource for module in FORMAL_MODULES),
        *(gnn / name for name in owner_roster(gnn, "gnn")),
    )


def _require_distinct_outputs(outputs: Iterable[Path], inputs: Iterable[Path]) -> None:
    """Reject path and inode aliases before publishing any output."""
    protected_paths: set[Path] = set()
    protected_inodes: set[tuple[int, int]] = set()
    for path in inputs:
        protected_paths.add(path.resolve())
        try:
            stat = path.stat()
        except FileNotFoundError:
            continue
        protected_inodes.add((stat.st_dev, stat.st_ino))
    output_paths: set[Path] = set()
    output_inodes: set[tuple[int, int]] = set()
    for path in outputs:
        if path.is_symlink():
            raise ValueError("refusing to overwrite a symlink")
        try:
            resolved = path.resolve()
        except (OSError, RuntimeError) as exc:
            raise ValueError(f"cannot resolve output path: {path}") from exc
        try:
            stat = path.stat()
        except FileNotFoundError:
            inode = None
        except OSError as exc:
            raise ValueError(f"cannot inspect output path: {path}") from exc
        else:
            inode = (stat.st_dev, stat.st_ino)
        if resolved in protected_paths or inode in protected_inodes:
            raise ValueError("output must not overwrite or alias an input")
        if resolved in output_paths or inode in output_inodes:
            raise ValueError("outputs must not alias one another")
        if inode is not None and not path.is_file():
            raise ValueError("output destination must be a regular file")
        output_paths.add(resolved)
        if inode is not None:
            output_inodes.add(inode)


def emit_certificate(
    path: Path, receipt: dict[str, Any], *, inputs: Iterable[Path]
) -> None:
    """Publish disjoint JSON/Markdown outputs, protecting all consumed inputs.

    Callers must supply the document/results, pin and source paths consumed
    when constructing the receipt, including explicitly selected source roots.
    This preflight preserves the existing per-file atomic publication boundary;
    it does not claim a filesystem transaction across the pair.
    """
    if path.suffix.casefold() == ".md":
        raise ValueError("JSON and Markdown outputs must not alias one another")
    markdown_path = path.with_suffix(".md")
    _require_distinct_outputs((path, markdown_path), inputs)
    markdown = render_markdown(
        receipt["certificates"],
        receipt["observations"],
        Path(receipt["results_path"]),
        receipt["all_certificates_pass"],
    )
    serialized = json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False) + "\n"
    write_text(path, serialized)
    write_text(markdown_path, markdown)


def semantic_witness_audit(root: Path, gnn: Path, results: Path) -> dict[str, Any]:
    """Bind an independent numerical replay to both live owner byte sets.

    Historical pins are inspected separately. A stale historical pair does not
    forbid an explicit diagnostic against new source bytes, and this operation
    never refreshes that pin or asserts current native/formal acceptance.
    """
    root, gnn, results = root.resolve(), gnn.resolve(), results.resolve()
    content = _semantic_receipt_bytes(results)
    witness = _semantic_json(content.decode("utf-8"))
    if not isinstance(witness, dict):
        raise TypeError("semantic audit input must be a JSON object")

    def live(checkout: Path, repository: str) -> dict[str, Any]:
        revision = _head(checkout)
        owners = fingerprint(checkout, owner_roster(checkout, repository))
        dirty = _checkout_git(
            checkout, "status", "--porcelain", "--untracked-files=normal", timeout=30
        )
        return {
            "revision": revision,
            "owners_sha256": binding_digest(owners),
            "dirty_paths": os.fsdecode(dirty).splitlines(),
        }

    before = {"fep": live(root, "fep_lean"), "gnn": live(gnn, "gnn")}
    audit = audit_semantic_witness(witness, root)
    pin_errors: list[str] = []
    try:
        pin_errors = check_sources(root, gnn, read_object(root / PIN))
    except (ValueError, TypeError, KeyError, OSError) as exc:
        pin_errors.append(str(exc))
    audit["pair_evidence"] = {
        "status": "unavailable" if pin_errors else "source_custody_current",
        "current_pair_synchronized": False,
        "native_claim_ready": False,
        "errors": pin_errors,
        "boundary": "Source custody and current native qualification are independent of this numerical audit.",
    }
    after = {"fep": live(root, "fep_lean"), "gnn": live(gnn, "gnn")}
    if before != after or content != _semantic_receipt_bytes(results):
        audit["status"] = "refused"
        audit["errors"].append(
            "live owners, revisions or result artifact changed during semantic audit"
        )
    audit["live_sources"] = before
    audit["input_artifact"] = {"path": str(results), "sha256": sha256_bytes(content)}
    return audit


def _semantic_receipt_bytes(path: Path) -> bytes:
    """Bound a new audit input before reading; recheck the same bound at bookend."""
    limit = 96 * 1024 * 1024
    with path.open("rb") as stream:
        if os.fstat(stream.fileno()).st_size > limit:
            raise ValueError("semantic audit receipt byte budget exceeded")
        content = stream.read(limit + 1)
    if len(content) > limit:
        raise ValueError("semantic audit receipt byte budget exceeded")
    return content


# ---------------------------------------------------------------------------
# Direction 2 S7 (contract v0.7): verify-document
# ---------------------------------------------------------------------------

_VERIFY_RECEIPT_SCHEMA = 2


def _lean_escape(text: str) -> str:
    """Escape ``text`` for a Lean string literal."""
    return (
        text.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )


def _lean_number(value: Any) -> str:
    """Format one numeric payload entry deterministically."""
    if isinstance(value, bool):
        return str(value)
    if isinstance(value, int):
        return str(value)
    return repr(float(value))


def _lean_payload(name: str, value: Any) -> str:
    """Render one parameterization entry as a verbatim brace payload."""

    def render(v: Any) -> str:
        if isinstance(v, dict):
            inner = ", ".join(f"{k}: {_lean_number(x)}" for k, x in v.items())
            return "{" + inner + "}"
        if isinstance(v, (list, tuple)):
            if v and isinstance(v[0], (list, tuple, dict)):
                return "{\n  " + ", ".join(render(row) for row in v) + "\n}"
            return "{" + "(" + ", ".join(_lean_number(x) for x in v) + ")" + "}"
        return "{" + _lean_number(v) + "}"

    return render(value)


_VALUE_TYPE_LEAN = {"float": ".floatT", "int": ".intT", "bool": ".boolT"}


def _probe_sections(space: Any, declared: list[dict[str, Any]]) -> list[str]:
    """Project one extracted POMDP state space onto ``GnnSection`` values.

    Mirrors the frozen 13-kind inventory in canonical rank order; optional
    sections are emitted only when the extracted payload carries content.
    """
    import re as _re

    def conn_edge(src: str, op: str, dst: str) -> str:
        kind = ".undirected" if op == "-" else ".directed"
        return (
            '{ src := "'
            + _lean_escape(src)
            + '", kind := '
            + kind
            + ', dst := "'
            + _lean_escape(dst)
            + '", label := none }'
        )

    def decl(var: Any) -> str:
        def attr(obj: Any, key: str, default: Any) -> Any:
            if isinstance(obj, dict):
                return obj.get(key, default)
            return getattr(obj, key, default)

        def dim(d: Any) -> str:
            text = str(d)
            if isinstance(d, int) or text.isdigit():
                return f".lit {int(d)}"
            return f'.ref "{_lean_escape(text)}"'

        dims = ", ".join(dim(d) for d in (attr(var, "dimensions", None) or [1]))
        value_type = _VALUE_TYPE_LEAN.get(
            str(attr(var, "type", attr(var, "data_type", "float"))), ".floatT"
        )
        return (
            '⟨"'
            + _lean_escape(str(attr(var, "name", "")))
            + '", ['
            + dims
            + "], "
            + value_type
            + ", none⟩"
        )

    sections: list[str] = []
    identifier = _re.sub(
        r"[^A-Za-z0-9_π']", "", space.gnn_section or space.model_name or "GNNModel"
    )
    sections.append(f'.gnnSection "{_lean_escape(identifier)}"')
    sections.append(".gnnVersionAndFlags .v1 []")
    sections.append(f'.modelName "{_lean_escape(space.model_name or identifier)}"')
    if space.model_annotation:
        sections.append(f'.modelAnnotation "{_lean_escape(space.model_annotation)}"')

    # Full StateSpaceBlock inventory: the POMDP extractor classifies only
    # state/observation/action variables, while well-formedness requires
    # every declared variable (incl. A-E matrices and F/G readouts).
    variables = declared or [
        *(space.state_variables or []),
        *(space.observation_variables or []),
        *(space.action_variables or []),
    ]
    decls = ", ".join(decl(v) for v in variables)
    sections.append(f".stateSpaceBlock [{decls}]")

    edges = ", ".join(conn_edge(s, op, d) for s, op, d in (space.connections or []))
    sections.append(f".connections [{edges}]")

    param_entries = ", ".join(
        '⟨"'
        + _lean_escape(str(var))
        + '", "'
        + _lean_escape(_lean_payload(var, payload))
        + '"⟩'
        for var, payload in sorted((space.initial_parameterization or {}).items())
    )
    sections.append(f".initialParameterization [{param_entries}]")

    bindings = ", ".join(
        '⟨"' + _lean_escape(str(var)) + '", "' + _lean_escape(str(term)) + '"⟩'
        for var, term in sorted((space.ontology_mapping or {}).items())
    )
    if bindings:
        sections.append(f".actInfOntologyAnnotation [{bindings}]")

    sections.append(
        '.footer "Verified by fep-formal bridge verify-document (contract v0.7)"'
    )
    return sections


def _probe_lean_code(space: Any, declared: list[dict[str, Any]]) -> str:
    """Build the compile-once probe that guards well-formedness."""
    sections = ",\n    ".join(_probe_sections(space, declared))
    return (
        "import FepSketches.gnn_document\n\n"
        "open FEP.GnnDocument\n\n"
        "-- bridge verify-document probe: constructed from the extracted\n"
        "-- typed payload of one emitted document (contract v0.7, S7).\n"
        "def bridgeProbeDoc : GnnDocument where\n"
        "  sections :=\n"
        "    [ " + sections + "\n"
        "    ]\n\n"
        "example : documentWellFormed bridgeProbeDoc = true := by decide\n"
    )


_GNN_IMPORT_LOCK = RLock()


def _loaded_gnn_sources(package: Path) -> tuple[Path, ...]:
    """Refuse cached GNN modules or search paths from another selected source."""
    sources: list[Path] = []
    for name, module in tuple(sys.modules.items()):
        if name != "gnn" and not name.startswith("gnn."):
            continue
        if not isinstance(module, ModuleType):
            raise ImportError(f"conflicting cached GNN module: {name}")  # noqa: TRY004 -- import custody conflict, not an argument type
        origin = getattr(module, "__file__", None)
        locations = list(getattr(module, "__path__", ()))
        if origin is not None:
            locations.append(origin)
            source = Path(origin).resolve()
            if not source.is_file():
                raise ImportError(f"cached GNN source is unavailable: {name}")
            sources.append(source)
        if not locations or any(
            not Path(location).resolve().is_relative_to(package)
            for location in locations
        ):
            raise ImportError(f"conflicting cached GNN module origin: {name}")
    return tuple(sources)


def _selected_gnn_sources(source: Path) -> tuple[Path, ...]:
    """Resolve required routes only inside the explicitly selected source tree."""
    package = source / "gnn"
    files: set[Path] = set()
    importlib.invalidate_caches()
    for route in ("gnn.extract.pomdp_extractor", "gnn.schema"):
        search = [str(source)]
        parts = route.split(".")
        for index in range(len(parts)):
            name = ".".join(parts[: index + 1])
            # Resolve one component without requiring its parent in sys.modules.
            spec = PathFinder.find_spec(parts[index], search)
            if spec is None:
                raise ImportError(f"selected GNN source is missing {name}")
            locations = list(spec.submodule_search_locations or ())
            if spec.origin is not None:
                locations.append(spec.origin)
                files.add(Path(spec.origin).resolve())
            if not locations or any(
                not Path(location).resolve().is_relative_to(package)
                for location in locations
            ):
                raise ImportError(
                    f"selected GNN module origin is outside its source: {name}"
                )
            search = list(spec.submodule_search_locations or ())
    return tuple(sorted(files))


@contextmanager
def _selected_gnn_extractors(
    gnn: Path,
) -> Iterator[tuple[ModuleType, ModuleType, tuple[Path, ...]]]:
    """Load selected routes or refuse a cache conflict; never evict host modules."""
    source = gnn.resolve() / "src"
    with _GNN_IMPORT_LOCK:
        _loaded_gnn_sources(source / "gnn")
        selected = _selected_gnn_sources(source)
        previous_path = sys.path[:]
        sys.path.insert(0, str(source))
        try:
            extractor = importlib.import_module("gnn.extract.pomdp_extractor")
            schema = importlib.import_module("gnn.schema")
            loaded = _loaded_gnn_sources(source / "gnn")
            if not callable(getattr(extractor, "extract_pomdp_from_file", None)):
                raise ImportError(  # noqa: TRY004 -- import custody conflict, not an argument type
                    "selected GNN extractor has no extract_pomdp_from_file"
                )
            if not callable(getattr(schema, "parse_state_space", None)):
                raise ImportError("selected GNN schema has no parse_state_space")  # noqa: TRY004 -- import custody conflict, not an argument type
            yield extractor, schema, (*selected, *loaded)
            _loaded_gnn_sources(source / "gnn")
        finally:
            sys.path[:] = previous_path


def _validate_markdown_source(
    schema: ModuleType, text: str, declaration_errors: list[Any]
) -> None:
    """Reject parse errors the canonical Lean projection could otherwise conceal."""
    validate = getattr(schema, "validate_required_sections", None)
    if not callable(validate):
        raise ImportError(  # noqa: TRY004 -- missing route in the selected checkout
            "selected GNN schema has no validate_required_sections"
        )
    errors = [*validate(text), *declaration_errors]
    if errors:
        details = []
        for error in errors:
            location = f" at line {error.line}" if error.line is not None else ""
            details.append(f"{error.code}{location}: {error.message}")
        raise ValueError("GNN source validation failed: " + " | ".join(details))


def _document_unchanged(path: Path, content: bytes, before: os.stat_result) -> None:
    after = path.stat()
    fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns")
    if (
        any(getattr(before, field) != getattr(after, field) for field in fields)
        or path.read_bytes() != content
    ):
        raise ValueError("document changed during verification")


def verify_document(
    root: Path,
    gnn: Path,
    document: Path,
    model: str = "finite",
    receipt: Path | None = None,
    fail_on_warnings: bool = False,
) -> dict[str, Any]:
    """Verify one emitted GNN document against the ``FEP.GnnDocument`` AST.

    Check Markdown section presence and state-space declarations on the
    captured source. The native probe decides ``documentWellFormed`` on the
    extracted projection. Model-specific conformance remains separate
    (Direction 2 S7, contract v0.7 §13).
    """
    from fep_formal.verification.lean_verifier import LeanVerifier

    warnings: list[str] = []
    if model not in EMITTERS:
        raise ValueError(f"unknown model family: {model}")
    document = document.resolve()
    if not document.is_file():
        raise FileNotFoundError(f"document not found: {document}")

    inputs = (*_bridge_input_paths(root, gnn), document)
    if receipt is not None:
        _require_distinct_outputs((receipt,), inputs)
    before = document.stat()
    content = document.read_bytes()
    _document_unchanged(document, content, before)
    document_sha = sha256_bytes(content)

    # Both parsers consume the same captured bytes. The path-only extractor
    # receives a private read-only snapshot, never a second live-source read.
    with _selected_gnn_extractors(gnn) as (extractor, schema, sources):
        inputs = (*inputs, *sources)
        if receipt is not None:
            _require_distinct_outputs((receipt,), inputs)
        with tempfile.TemporaryDirectory(prefix="fep-gnn-document-") as temporary:
            captured = Path(temporary) / document.name
            captured.write_bytes(content)
            captured.chmod(0o400)
            try:
                space = extractor.extract_pomdp_from_file(
                    captured, strict_validation=True
                )
                text = content.decode("utf-8")
                declared, declaration_errors = schema.parse_state_space(text)
                # Emitted Lean carriers do not have Markdown section headers.
                if space is not None and document.suffix.casefold() != ".lean":
                    _validate_markdown_source(schema, text, declaration_errors)
                if captured.read_bytes() != content:
                    raise ValueError("captured document changed during extraction")
            finally:
                captured.chmod(0o600)
        inputs = (*inputs, *_loaded_gnn_sources(gnn.resolve() / "src" / "gnn"))
    _document_unchanged(document, content, before)
    if receipt is not None:
        _require_distinct_outputs((receipt,), inputs)
    if space is None:
        raise ValueError(f"document does not extract as a POMDP: {document}")

    extracted_family = (
        "continuous"
        if getattr(space, "model_kind", "discrete") == "continuous"
        else "finite"
    )
    if extracted_family != model:
        warnings.append(
            f"model family mismatch: requested {model}, document extracts as {extracted_family}"
        )

    verifier = LeanVerifier(
        lean_dir=root.resolve() / "lean", project_root=root.resolve()
    )
    result = verifier.verify_sketch(
        "bridge-verify-document", _probe_lean_code(space, declared)
    )
    warnings.extend(result.warnings)
    if result.skip_reason:
        status = "skipped"
        warnings.append(result.skip_reason)
    elif result.compiles and not result.has_sorry:
        status = "ok"
    else:
        status = "failed"
    if fail_on_warnings and warnings:
        status = "failed"

    payload: dict[str, Any] = {
        "schema_version": _VERIFY_RECEIPT_SCHEMA,
        "document": document_sha,
        "model_family": model,
        "extracted_family": extracted_family,
        "toolchain": {"lean": result.lean_version},
        "status": status,
        "warnings": warnings,
    }
    _document_unchanged(document, content, before)
    if receipt is not None:
        _require_distinct_outputs((receipt,), inputs)
        write_json(receipt, payload)
    return payload


# The wheel can answer ontology queries offline. Seal the complete reviewed
# snapshot in a rostered owner, independent of the model execution pins.
_ONTOLOGY_SHA256 = "608896b50853ef7f024e187c6e7134c1ca4c35639bc10e31b7c39913b2639420"


def ontology_bindings(
    *,
    symbol: str | None = None,
    term_id: str | None = None,
    label: str | None = None,
    ontology_root: Path | None = None,
    gnn_root: Path | None = None,
    project_root: Path | None = None,
) -> dict[str, Any]:
    """Look up a reviewed Lean symbol, ontology ID or GNN label exactly.

    All selectors are case-sensitive. A declared but unresolved label is a
    valid lookup. Supplying a root requests a read-only owner-byte comparison,
    never imports sibling code and never changes the selected revisions.
    """
    from importlib.resources import files

    if sum(key is not None for key in (symbol, term_id, label)) > 1:
        raise ValueError("select only one of symbol, term_id and label")
    raw = files("fep_formal.data").joinpath("ontology-gnn.yaml").read_bytes()
    if sha256_bytes(raw) != _ONTOLOGY_SHA256:
        raise ValueError("packaged ontology bindings differ from the reviewed digest")
    data = json.loads(raw)
    compared = []
    if project_root is not None:
        owner = contained_file(project_root, "specs/ontology-gnn/bindings.yaml")
        if owner.read_bytes() != raw:
            raise ValueError("checkout and packaged ontology bindings differ")
        compared.append("bindings")
    for role, root in (("ontology", ontology_root), ("gnn", gnn_root)):
        if root is not None:
            owners = data["sources"][role]["sha256"]
            errors = validate_binding(root, owners, owners)
            if errors:
                raise ValueError(f"{role} vocabulary: " + ", ".join(errors))
            compared.append(role)

    rows = data["bindings"]
    vocabulary = data["vocabulary"]
    annotations = [
        {"model": name, "variable": var, "label": value}
        for name, variables in data["models"].items()
        for var, value in variables.items()
    ]
    labels = set(vocabulary) | {item["label"] for item in annotations}
    if label is not None:
        labels &= {label}
        rows = [row for row in rows if label in row["gnn_labels"]]
    if symbol is not None:
        rows = [row for row in rows if row["symbol"] == symbol]
        labels = {value for row in rows for value in row["gnn_labels"]}
    if term_id is not None:
        rows = [row for row in rows if row["term_id"] == term_id]
        labels = {
            key
            for key, item in vocabulary.items()
            if item["ontology_term_id"] == term_id
        }
    if not rows and not labels:
        raise ValueError("unknown ontology selector")
    return {
        "schema": data["schema"],
        "binding_sha256": _ONTOLOGY_SHA256,
        "sources": data["sources"],
        "gnn_ontology_commit": data["gnn_ontology_commit"],
        "compared_owners": compared,
        "bindings": rows,
        "annotations": [item for item in annotations if item["label"] in labels],
        "labels": {
            key: {"declared": key in vocabulary, **vocabulary.get(key, {})}
            for key in sorted(labels)
        },
        "scope": "Reviewed source correspondences only. No semantic equivalence or execution is certified.",
    }


def ontology_trace(
    model: MathematicalPositioning | None = None,
    *,
    symbol: str | None = None,
    term_id: str | None = None,
    label: str | None = None,
    project_root: Path | None = None,
    ontology_root: Path | None = None,
    gnn_root: Path | None = None,
) -> dict[str, Any]:
    """Join two independent reviews by stable ID and exact qualified name.

    A selected symbol returns its own edges. A term or label returns the
    complete term view. Reuse a positioning model for repeated queries.
    The two historical GNN copies and the ontology need not resolve the
    same labels. The ontology in the methods exchange must agree with
    the ontology in the reviewed crosswalk.
    """
    from fep_formal.methods import (
        build_mathematical_positioning,
        inspect_ontology,
        inspect_theorem,
    )

    if sum(k is not None for k in (symbol, term_id, label)) > 1:
        raise ValueError("select only one of symbol, term_id and label")
    if model is not None and project_root is not None:
        raise ValueError("select a positioning model or a project root")
    cross = ontology_bindings(
        project_root=project_root, ontology_root=ontology_root, gnn_root=gnn_root
    )
    if model is None:
        model = build_mathematical_positioning(project_root)
    methods = inspect_ontology(model)
    _check_trace_sources(cross, methods)
    methods_labels = methods["gnn_labels"]
    if label is not None:
        if label not in methods_labels and label not in cross["labels"]:
            raise ValueError("unknown ontology label")
        term_id = cross["labels"].get(label, {}).get("ontology_term_id")

    terms: dict[str, dict[str, Any]] = {}
    owners: dict[str, str] = {}

    # Keep both roles on a shared edge. A topic is never a witness.
    def include(key: str, name: str) -> bool:
        if label is not None and term_id is None:
            return False
        return (term_id is None or key == term_id) and (
            symbol is None or name == symbol
        )

    def vertex(key: str, title: str) -> dict[str, Any]:
        row = terms.setdefault(key, {"term": title, "methods": None, "crosswalk": []})
        if row["term"] != title:
            raise ValueError(f"conflicting term identity: {key}")
        return row

    pairs: set[tuple[str, str]] = set()
    for key, link in methods["links"].items():
        selected = [n for n in link["declarations"] if include(key, n)]
        if selected:
            vertex(key, link["label"])["methods"] = {**link, "declarations": selected}
            pairs.update((key, n) for n in selected)

    for row in cross["bindings"]:
        key, name = row["term_id"], row["symbol"]
        if include(key, name):
            vertex(key, row["term"])["crosswalk"].append(
                {k: row[k] for k in ("symbol", "scope", "relation")}
            )
            pairs.add((key, name))
            if owners.setdefault(name, row["module"]) != row["module"]:
                raise ValueError(f"conflicting Lean module for {name}")

    if not terms and label is None:
        raise ValueError("unknown ontology selector")
    declarations = {}
    for name in sorted({name for _, name in pairs}):
        item = inspect_theorem(model, name)
        module = _trace_module(item["source_owner"])
        if item["qualified_name"] != name or owners.get(name, module) != module:
            raise ValueError(f"declaration owner mismatch: {name}")
        declarations[name] = {
            "module": module,
            **{
                k: item[k]
                for k in (
                    "source_owner",
                    "source_line",
                    "line_coordinate_kind",
                    "namespace_variable_context",
                    "statement",
                    "statement_sha256",
                )
            },
        }

    vocabulary = {**{k: {"declared": False} for k in methods_labels}, **cross["labels"]}
    chosen = {
        k: v
        for k, v in vocabulary.items()
        if (
            k == label
            if label is not None
            else (symbol is None and term_id is None)
            or v.get("ontology_term_id") in terms
        )
    }
    return {
        "schema": "fep-formal/ontology-trace-union/v1",
        "sources": cross["sources"],
        "compared_owners": cross["compared_owners"],
        "binding_sha256": cross["binding_sha256"],
        "methods_sha256": methods["bindings_sha256"],
        "exchange_sha256": methods["exchange_sha256"],
        "gnn_ontology_commit": cross["gnn_ontology_commit"],
        "terms": dict(sorted(terms.items())),
        "declarations": declarations,
        "labels": dict(sorted(chosen.items())),
        "annotations": [
            item for item in cross["annotations"] if item["label"] in chosen
        ],
        "counts": {
            "terms": len(terms),
            "symbols": len(declarations),
            "pairs": len(pairs),
        },
        "scope": "Reviewed associations and source statements. No compilation, execution or semantic equivalence is inferred.",
    }


def _trace_module(owner: str) -> str:
    """Resolve the same canonical owners used by the formal planner."""
    if owner.startswith("src/fep_formal/formal/") and owner.endswith(".lean"):
        stem = owner.removeprefix("src/fep_formal/formal/").removesuffix(".lean")
        return "FepSketches." + stem.replace("/", ".")
    from fep_formal.catalogue.registry import BODY_MODULE_MANIFEST

    for entry in BODY_MODULE_MANIFEST:
        if entry.source_relative_path == owner:
            return (
                entry.lean_projection_relative_path.removeprefix("lean/")
                .removesuffix(".lean")
                .replace("/", ".")
            )
    raise ValueError(f"unrecognized formal source: {owner}")


def _check_trace_sources(cross: dict[str, Any], methods: dict[str, Any]) -> None:
    """Reject label reassignment even if counts and the set of terms agree."""
    sources = cross["sources"]
    hashes = sources["ontology"]["sha256"]
    if (
        hashes["ontology.source.json"] != methods["source_sha256"]
        or hashes["ontology.json"] != methods["export_sha256"]
        or sources["gnn"]["sha256"]["src/gnn/ontology/act_inf_ontology_terms.json"]
        != methods["gnn_vocabulary_sha256"]
    ):
        raise ValueError("incompatible ontology or GNN sources")
    targets = {
        k: v["ontology_term_id"] or "unresolved"
        for k, v in cross["labels"].items()
        if v["declared"]
    }
    if targets != {k: v for k, v in methods["gnn_labels"].items() if v != "absent"}:
        raise ValueError("ontology label assignment mismatch")
