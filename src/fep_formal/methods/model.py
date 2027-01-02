"""Portable canonical mathematical positioning model and source validation."""

from __future__ import annotations

import dataclasses
import hashlib
import json
import re
from bisect import bisect_left, bisect_right
from collections import Counter
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass
from datetime import date
from enum import Enum
from functools import cached_property, lru_cache
from importlib.resources import files
from pathlib import Path, PurePosixPath
from typing import Any, cast

import yaml

from fep_formal import _SOURCE_RUNTIME_SHA256, __version__
from fep_formal._paths import FepFormalError
from fep_formal.catalogue import registry as _registry
from fep_formal.catalogue.registry import (
    BODY_MODULE_MANIFEST,
    validate_body_family_ownership,
    validate_body_roster,
)
from fep_formal.catalogue.relations import (
    EdgeKind,
    FormalismGraph,
    load_formalism_graph,
)
from fep_formal.catalogue.schema import (
    CatalogueMetadataManifest,
    load_catalogue_metadata,
)
from fep_formal.catalogue.semantics import (
    TheoremMaturityAudit,
    load_theorem_maturity,
    render_proxy_statement,
)
from fep_formal.catalogue.topics import FEPTopicCatalogue
from fep_formal.formal.declarations import (
    all_formal_theorem_declarations,
    composed_theorem_sources,
    formal_theorem_modules,
)
from fep_formal.formal.manifest import FORMAL_MODULES, formal_resource_paths
from fep_formal.lean_source import (
    LEAN_THEOREM_RE,
    _theorem_header_in_mask,
    iter_lean_namespace_scopes,
    lean_code_without_comments,
    lean_declaration_conclusion,
    lean_syntax_mask,
)

from .probes import (
    BoundaryProbeError,
    _resolution_examples,
    classical_mds,
    evaluate_boundary_probes,
)

POLICY_FIELDS = {
    "family",
    "domains",
    "carriers",
    "scale",
    "topology",
    "embedding",
    "statistics",
    "limits",
}
SCOPE_FIELDS = {"resource", "domains", "carrier", "scope"}
RESOURCE_OWNERS = {
    "catalogue_metadata.yaml": "config/catalogue_metadata.yaml",
    "theorem_maturity.yaml": "config/theorem_maturity.yaml",
    "formalism_relations.yaml": "config/formalism_relations.yaml",
    "positioning.yaml": "specs/openai-math-methods/positioning.yaml",
    "ontology.yaml": "specs/ontology-bridge/links.yaml",
    "formal-exchange.json": "specs/ontology-bridge/fixtures/formal-exchange.json",
}
_VALIDATOR_OWNERS = (
    "__init__.py",
    "catalogue/registry.py",
    "catalogue/schema.py",
    "catalogue/semantics.py",
    "catalogue/relations.py",
    "catalogue/latex.py",
    "catalogue/topics.py",
    "formal/manifest.py",
    "formal/declarations.py",
    "lean_source.py",
    "verification/_jsonutil.py",
)
_METHODS_OWNERS = (
    "methods/__init__.py",
    "methods/model.py",
    "methods/probes.py",
    "methods/projection.py",
    "methods/visualization.py",
)
EVIDENCE_BOUNDARY = (
    "Offline canonical source analysis and authored mathematical context. "
    "Declaration resolution is source-text validation, never native compilation. "
    "No Hermes, OpenGauss, upstream execution, live service, H3/Q7 gate, or scientific promotion occurs. "
    "Family context, numerical probes and distances are non-proof information."
)


class PositioningError(ValueError, FepFormalError):
    """An input or projection failed the slice's bounded contract."""


ANALYSIS_BOUNDARY = (
    "Source-grounded semantic analysis: exact Lean source slices and lexical roles, "
    "joined to maintained review prose. This is neither a certified translation, "
    "Lean elaboration, a minimal kernel dependency graph, nor LLM execution. "
    "A proposition-looking binder is not classified as a proved hypothesis by this parser."
)
_IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
_COMMAND = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]\r\n]*\][ \t]*(?:\n[ \t]*)?)*"
    r"(?:(?:public|private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(namespace|section|end|variable|include|omit|theorem|lemma|def|abbrev|structure|instance|opaque|inductive|class|axiom|constant|example)\b"
)


def _binder_groups(text: str) -> list[dict[str, Any]]:
    """Preserve complete top-level binder groups; make only syntactic assertions."""
    names_source = lean_code_without_comments(text)
    code = lean_syntax_mask(text)
    result: list[dict[str, Any]] = []
    index = 0
    pairs = {")": "(", "}": "{", "]": "["}
    while index < len(code):
        if code[index].isspace():
            index += 1
            continue
        if code[index] not in "({[":
            raise PositioningError("unsupported non-group Lean theorem binder")
        start = index
        stack = [code[index]]
        index += 1
        binder_colon: int | None = None
        while index < len(code) and stack:
            char = code[index]
            if char in "({[":
                stack.append(char)
            elif char in ")}]":
                if stack.pop() != pairs[char]:
                    raise PositioningError("unbalanced Lean binder")
            elif char == ":" and len(stack) == 1 and binder_colon is None:
                binder_colon = index
            index += 1
        if stack:
            raise PositioningError("unclosed Lean binder")
        raw = text[start:index]
        names = (
            re.findall(r"«[^»]*»|[^\s]+", names_source[start + 1 : binder_colon])
            if binder_colon is not None
            else []
        )
        result.append(
            {
                "source": raw,
                "visibility": {"(": "explicit", "{": "implicit", "[": "instance"}[
                    code[start]
                ],
                "names": names,
                "type_source": text[binder_colon + 1 : index - 1].strip()
                if binder_colon is not None
                else text[start + 1 : index - 1].strip(),
                "role": "instance_requirement"
                if code[start] == "["
                else "typed_binder",
                "hypothesis_status": "source syntax; proposition elaboration not performed",
            }
        )
    return result


_IMPORT_LINE = re.compile(
    r"(?m)^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+([^\n]+)"
)
_SCOPE_LINE = re.compile(r"(?m)^[ \t]*(include|omit)[ \t]+[^\n]+")


def _variable_groups(tail: str) -> str:
    """Keep complete binder groups, including comments inside those groups."""
    depth = last_end = 0
    for position, char in enumerate(lean_code_without_comments(tail)):
        if char in "({[":
            depth += 1
        elif char in ")}]":
            depth -= 1
            if depth == 0:
                last_end = position + 1
        elif depth == 0 and not char.isspace():
            break
    return tail[:last_end]


class _SourceCursor:
    """Walk lexical commands once in declaration order, without retaining prior files."""

    def __init__(self, source: str, code: str) -> None:
        self.source = source
        self.code = code
        self.commands = list(_COMMAND.finditer(code))
        self.starts = [match.start() for match in self.commands]
        self.index = 0
        self.scopes: list[tuple[str | None, list[str]]] = [(None, [])]
        self.line = 1
        self.position = 0
        self.imports = list(_IMPORT_LINE.finditer(code))
        self.directives = list(_SCOPE_LINE.finditer(code))

    def _close(self, name: str) -> None:
        for i in range(len(self.scopes) - 1, 0, -1):
            opened = self.scopes[i][0]
            if not name or (opened and (opened == name or opened.endswith("." + name))):
                del self.scopes[i:]
                return

    def advance(self, before: int) -> list[str]:
        self.line += self.source.count("\n", self.position, before)
        self.position = before
        while self.index < len(self.commands):
            match = self.commands[self.index]
            if match.end() > before:
                break
            self.index += 1
            kind = match.group(1)
            if kind == "variable":
                end = (
                    self.starts[self.index] if self.index < len(self.starts) else before
                )
                groups = _variable_groups(
                    self.source[match.end() : min(end, before)].strip()
                )
                if groups:
                    self.scopes[-1][1].append(groups)
            elif kind in {"namespace", "section", "end"}:
                end = self.code.find("\n", match.end())
                name = self.code[match.end() : end if end >= 0 else None].strip()
                if kind == "end":
                    self._close(name)
                else:
                    self.scopes.append((name or None, []))
        return [item for _name, variables in self.scopes for item in variables]

    def proof_end(self, start: int, indent: int) -> int:
        for i in range(bisect_right(self.starts, start), len(self.commands)):
            command = self.commands[i][0]
            if len(command) - len(command.lstrip()) <= indent:
                return self.starts[i]
        return len(self.source)

    def context(self) -> dict[str, Any]:
        """Snapshot only the prefix rows required in this declaration's output."""
        return {
            "import_context": [
                m.group(1)
                for m in self.imports[
                    : bisect_right(self.imports, self.position, key=lambda m: m.end())
                ]
            ],
            "preceding_scope_directives": [
                {
                    "directive": m.group(1),
                    "source": self.source[m.start() : m.end()].strip(),
                    "interpretation": "Preceding source directive; active scopes and elaborated binder inclusion are not inferred.",
                }
                for m in self.directives[
                    : bisect_right(
                        self.directives, self.position, key=lambda m: m.end()
                    )
                ]
            ],
        }


def _theorem_sources(
    source: str, source_owner: str, prefix: str = "", *, shared_context: bool = False
) -> dict[str, dict[str, Any]]:
    """Extract exact statements with namespace context from reviewed Lean resources."""
    code = lean_code_without_comments(source)
    offset = 0
    namespaces: dict[int, tuple[str, ...]] = {}
    for line, scope, _opened in iter_lean_namespace_scopes(source):
        namespaces[offset] = scope
        offset += len(line) + 1
    matches = list(LEAN_THEOREM_RE.finditer(code))
    if not matches:
        return {}
    cursor = _SourceCursor(source, code)
    try:
        mask = lean_syntax_mask(code)
    except ValueError as error:
        raise PositioningError(str(error)) from error
    result: dict[str, dict[str, Any]] = {}
    for match in matches:
        name_start = match.start(1)
        line_start = code.rfind("\n", 0, name_start) + 1
        namespace = ".".join(namespaces.get(line_start, ()))
        qualified = ".".join(
            part for part in (prefix, namespace, match.group(1)) if part
        )
        if qualified in result:
            raise PositioningError(f"ambiguous Lean theorem source: {qualified}")
        try:
            colon, proof_start = _theorem_header_in_mask(mask, match.end())
        except ValueError as error:
            raise PositioningError(str(error)) from error
        keyword = re.search(
            r"\b(?:theorem|lemma)\s*$", code[match.start() : name_start]
        )
        if keyword is None:
            raise PositioningError("Lean theorem declaration keyword is unresolved")
        declaration_start = match.start() + keyword.start()
        indentation = code[line_start:name_start]
        end = cursor.proof_end(
            proof_start, len(indentation) - len(indentation.lstrip())
        )
        variables = cursor.advance(declaration_start)
        statement = source[declaration_start:proof_start].strip()
        result[qualified] = {
            "qualified_name": qualified,
            "source_owner": source_owner,
            "source_line": cursor.line,
            "line_coordinate_kind": "canonical_topic_body_literal"
            if source_owner.endswith(".py")
            else "formal_resource_file",
            "statement": statement,
            "statement_sha256": hashlib.sha256(statement.encode()).hexdigest(),
            "namespace": ".".join(part for part in (prefix, namespace) if part),
            "namespace_variable_context": variables,
            "context_binders": [
                group for text in variables for group in _binder_groups(text)
            ],
            "binders": _binder_groups(source[match.end() : colon].strip()),
            "conclusion": source[colon + 1 : proof_start].strip(),
            "proof_source": source[
                proof_start
                + (2 if code[proof_start : proof_start + 2] == ":=" else 0) : end
            ].strip(),
            **(
                cursor.context()
                if shared_context
                else {"source_context": source[:declaration_start]}
            ),
            "analysis_boundary": ANALYSIS_BOUNDARY,
        }
    return result


def _theorem_analysis_index(paths: Mapping[str, Path]) -> dict[str, dict[str, Any]]:
    formal_sources = tuple(
        (key, path.read_text(encoding="utf-8"))
        for key, path in paths.items()
        if key.startswith("formal/")
    )
    return cast(
        dict[str, dict[str, Any]],
        json.loads(
            _cached_theorem_analysis(tuple(_registry.BODIES.items()), formal_sources)
        ),
    )


@lru_cache(maxsize=2)
def _cached_theorem_analysis(
    topic_sources: tuple[tuple[str, str], ...],
    formal_sources: tuple[tuple[str, str], ...],
) -> str:
    """Cache immutable source-content analysis, never a mutable source/path assertion."""
    index: dict[str, dict[str, Any]] = {}
    for topic_id, body in topic_sources:
        owner = next(
            entry.source_relative_path
            for entry in BODY_MODULE_MANIFEST
            if topic_id in entry.bodies
        )
        rows = _theorem_sources(
            body, owner, "fep_fep" + topic_id.removeprefix("fep-"), shared_context=True
        )
        if index.keys() & rows.keys():
            raise PositioningError("ambiguous canonical theorem identity")
        index.update(rows)
    for key, source in formal_sources:
        rows = _theorem_sources(source, "src/fep_formal/" + key, shared_context=True)
        if index.keys() & rows.keys():
            raise PositioningError("ambiguous formal theorem identity")
        index.update(rows)
    short_names: dict[str, list[str]] = {}
    for name in index:
        short_names.setdefault(name.rsplit(".", 1)[-1], []).append(name)
    for name, record in index.items():
        dependencies = []
        for role, text in (
            ("statement_reference", record["statement"]),
            ("proof_reference", record.pop("proof_source")),
        ):
            tokens = sorted(set(_IDENTIFIER.findall(lean_code_without_comments(text))))
            for token in tokens:
                resolved = (
                    token if token in index else record["namespace"] + "." + token
                )
                if resolved in index and resolved != name:
                    dependencies.append(
                        {
                            "identifier": token,
                            "qualified_name": resolved,
                            "role": role,
                            "resolution": "exact or same-namespace source identifier",
                        }
                    )
                elif token in short_names and token != name.rsplit(".", 1)[-1]:
                    dependencies.append(
                        {
                            "identifier": token,
                            "role": role,
                            "resolution": "unresolved lexical scope",
                            "candidates": sorted(short_names[token]),
                        }
                    )
        record["declaration_mentions"] = dependencies
        record["dependency_boundary"] = (
            "Lexical declaration mentions and import context, not elaborated or minimal proof dependencies. Unresolved names remain unresolved."
        )
    return json.dumps(dict(sorted(index.items())), ensure_ascii=False, sort_keys=True)


class StrictLoader(yaml.SafeLoader):
    """Reject duplicate YAML keys instead of silently overwriting them."""


def _mapping(loader: StrictLoader, node: yaml.MappingNode) -> dict[Any, Any]:
    result: dict[Any, Any] = {}
    for key_node, value_node in node.value:
        key = loader.construct_object(key_node, deep=True)
        if not isinstance(key, str):
            raise PositioningError("YAML mappings require text keys")
        if key in result:
            raise PositioningError(f"duplicate YAML key: {key!r}")
        result[key] = loader.construct_object(value_node, deep=True)
    return result


def load_yaml(path: Path) -> dict[str, Any]:
    """Read a mapping while preserving its semantic values and rejecting key loss."""
    try:
        result = yaml.load(path.read_text(encoding="utf-8"), Loader=StrictLoader)
    except yaml.YAMLError as exc:
        raise PositioningError(f"{path.name}: invalid YAML") from exc
    if not isinstance(result, dict):
        raise PositioningError(f"{path.name}: expected a YAML mapping")
    return result


def _unique_texts(value: Any, owner: str) -> list[str]:
    if not isinstance(value, list) or not value:
        raise PositioningError(f"{owner}: expected a nonempty list")
    if not all(isinstance(item, str) and item.strip() for item in value):
        raise PositioningError(f"{owner}: expected nonempty text items")
    if len(value) != len(set(value)):
        raise PositioningError(f"{owner}: duplicate item")
    return value


def _text_fields(row: Mapping[str, Any], fields: Sequence[str], owner: str) -> None:
    if any(
        not isinstance(row.get(field), str) or not row[field].strip()
        for field in fields
    ):
        raise PositioningError(f"{owner}: expected nonempty text fields")


def _validate_cross_corpus(table: Any, policy: Mapping[str, Any]) -> None:
    """Validate a closed positive-assignment vocabulary and exact pinned passports."""
    fields = {
        "schema_version",
        "coordinates",
        "fep_family_features",
        "upstream_pin",
        "upstream_results",
    }
    if (
        not isinstance(table, dict)
        or set(table) != fields
        or type(table["schema_version"]) is not int
        or table["schema_version"] != 1
    ):
        raise PositioningError("cross_corpus: invalid schema or fields")
    coordinates = table["coordinates"]
    if not isinstance(coordinates, list) or not coordinates:
        raise PositioningError("cross_corpus: nonempty coordinates required")
    ids = []
    for row in coordinates:
        if not isinstance(row, dict) or set(row) != {"id", "axis_kind", "definition"}:
            raise PositioningError("cross_corpus coordinate: invalid fields")
        _text_fields(row, ("id", "axis_kind", "definition"), "cross_corpus coordinate")
        if row["axis_kind"] not in {
            "domain",
            "carrier",
            "hypothesis",
        } or not re.fullmatch(row["axis_kind"] + r":[a-z0-9-]+", row["id"]):
            raise PositioningError("cross_corpus coordinate: invalid identity or kind")
        ids.append(row["id"])
    if len(ids) != len(set(ids)):
        raise PositioningError("cross_corpus: duplicate coordinate")
    if {row["id"] for row in coordinates if row["axis_kind"] == "domain"} != {
        "domain:" + name for name in policy["domains"]
    }:
        raise PositioningError(
            "cross_corpus: domain vocabulary disagrees with family context"
        )
    families = table["fep_family_features"]
    if not isinstance(families, list):
        raise PositioningError("cross_corpus: family feature rows required")
    names = []
    by_family = {row["family"]: row for row in policy["families"]}
    for row in families:
        if not isinstance(row, dict) or set(row) != {
            "family",
            "features",
            "scope",
            "rationale",
        }:
            raise PositioningError("cross_corpus family: invalid fields")
        _text_fields(row, ("family", "scope", "rationale"), "cross_corpus family")
        names.append(row["family"])
        features = _unique_texts(row["features"], "cross_corpus family features")
        if set(features) - set(ids) or row["family"] not in by_family:
            raise PositioningError("cross_corpus: unknown family or feature")
        if {feature for feature in features if feature.startswith("domain:")} != {
            "domain:" + name for name in by_family[row["family"]]["domains"]
        }:
            raise PositioningError("cross_corpus: family domain incidence drift")
    if len(names) != len(set(names)) or set(names) != set(by_family):
        raise PositioningError(
            "cross_corpus: duplicate or incomplete family feature roster"
        )
    pin = table["upstream_pin"]
    if not isinstance(pin, dict) or set(pin) != {
        "repository_url",
        "commit",
        "license",
        "review_status",
    }:
        raise PositioningError("cross_corpus: invalid upstream pin")
    _text_fields(pin, tuple(pin), "cross_corpus pin")
    if (
        pin["repository_url"] != "https://github.com/openai/math"
        or not re.fullmatch(r"[0-9a-f]{40}", pin["commit"])
        or pin["license"] != "Apache-2.0"
    ):
        raise PositioningError(
            "cross_corpus: unsupported repository, commit, or license"
        )
    results = table["upstream_results"]
    if not isinstance(results, list) or not results:
        raise PositioningError("cross_corpus: nonempty upstream result rows required")
    names = []
    expected = {
        "id",
        "title",
        "source_url",
        "source_path",
        "source_sha256",
        "status",
        "statement",
        "carriers",
        "hypotheses",
        "features",
        "scope",
        "rationale",
    }
    for row in results:
        if not isinstance(row, dict) or set(row) != expected:
            raise PositioningError("cross_corpus upstream result: invalid fields")
        _text_fields(
            row,
            tuple(expected - {"carriers", "hypotheses", "features"}),
            "cross_corpus upstream result",
        )
        names.append(row["id"])
        if not re.fullmatch(r"[a-z][a-z0-9-]*", row["id"]) or not re.fullmatch(
            r"[0-9a-f]{64}", row["source_sha256"]
        ):
            raise PositioningError(
                "cross_corpus upstream result: invalid identity or source hash"
            )
        path = PurePosixPath(row["source_path"])
        if (
            path.is_absolute()
            or "\\" in row["source_path"]
            or re.match(r"^[A-Za-z]:", row["source_path"])
            or ".." in path.parts
            or str(path) != row["source_path"]
            or row["source_url"]
            != pin["repository_url"]
            + "/blob/"
            + pin["commit"]
            + "/"
            + row["source_path"]
        ):
            raise PositioningError(
                "cross_corpus upstream result: source URL/path does not bind the configured pin"
            )
        if row["status"] not in {
            "reviewed_source_statement_uncompiled",
            "reviewed_source_statement_compiled_upstream_only",
        }:
            raise PositioningError(
                "cross_corpus upstream result: unreviewed evidence status"
            )
        for field in ("carriers", "hypotheses", "features"):
            _unique_texts(row[field], "cross_corpus upstream " + field)
        if set(row["features"]) - set(ids):
            raise PositioningError("cross_corpus: unknown upstream feature")
    if len(names) != len(set(names)):
        raise PositioningError("cross_corpus: duplicate upstream result")


def _cross_corpus_model(
    policy: Mapping[str, Any], source_hashes: Mapping[str, str]
) -> dict[str, Any] | None:
    if "cross_corpus" not in policy:
        return None
    table = policy["cross_corpus"]
    _validate_cross_corpus(table, policy)
    coordinates = table["coordinates"]
    ids = [row["id"] for row in coordinates]
    positions = {row["family"]: row for row in policy["families"]}
    rows = [
        {
            **row,
            "id": "fep-family:" + row["family"],
            "title": row["family"],
            "kind": "fep_family_context",
            "carriers": positions[row["family"]]["carriers"],
            "evidence_status": "authored_family_union_not_per_topic_proof",
        }
        for row in table["fep_family_features"]
    ] + [
        {**row, "kind": "upstream_result", "evidence_status": row["status"]}
        for row in table["upstream_results"]
    ]
    vectors = [[int(feature in row["features"]) for feature in ids] for row in rows]
    return {
        "schema_version": 1,
        "assignment_boundary": "Positive authored feature assignments. Absence means not assigned, not logical negation. FEP rows are family unions; upstream rows are individually named result units. Hypothesis axes include stated premises and regimes, not a common proposition.",
        "upstream_pin": table["upstream_pin"],
        "input_sha256": {"positioning.yaml": source_hashes["inputs/positioning.yaml"]},
        "coordinates": coordinates,
        "rows": rows,
        "row_order": [row["id"] for row in rows],
        "vectors": vectors,
        "coordinate_weight": "Each authored coordinate has unit weight. Domain/carrier/premise groups with more coordinates contribute more potential mismatches; no hidden group normalization.",
        "projection": classical_mds(vectors),
        "relation_boundary": "Feature proximity creates no relation edge, equivalence witness, imported theorem, native evidence, or scientific promotion.",
    }


def validate_policy(
    policy: Mapping[str, Any], families: Sequence[str], resources: set[str]
) -> None:
    """Require explicit, complete family coordinates with a closed domain vocabulary."""
    if set(policy) - {
        "schema_version",
        "domains",
        "families",
        "continuous_scope",
        "cross_corpus",
    } or not {"schema_version", "domains", "families", "continuous_scope"} <= set(
        policy
    ):
        raise PositioningError("policy: unknown or missing field")
    if type(policy["schema_version"]) is not int or policy["schema_version"] != 1:
        raise PositioningError("policy: schema_version must be 1")
    domains = policy["domains"]
    if not isinstance(domains, dict) or not domains:
        raise PositioningError("policy: domains must be a nonempty mapping")
    if not all(
        isinstance(key, str)
        and key.strip()
        and isinstance(value, str)
        and value.strip()
        for key, value in domains.items()
    ):
        raise PositioningError("policy: domains need names and definitions")
    rows = policy["families"]
    if not isinstance(rows, list):
        raise PositioningError("policy: families must be a list")
    names = []
    for row in rows:
        if not isinstance(row, dict) or set(row) != POLICY_FIELDS:
            raise PositioningError("family classification: unknown or missing field")
        name = row["family"]
        if not isinstance(name, str):
            raise PositioningError("family classification: family must be text")
        names.append(name)
        for key in ("domains", "carriers", "scale"):
            _unique_texts(row[key], f"{name}.{key}")
        unknown = set(row["domains"]) - set(domains)
        if unknown:
            raise PositioningError(f"{name}: unknown domain {sorted(unknown)}")
        for key in ("topology", "embedding", "statistics", "limits"):
            if not isinstance(row[key], str) or not row[key].strip():
                raise PositioningError(f"{name}: missing {key} analysis")
    if len(names) != len(set(names)):
        raise PositioningError("policy: duplicate family")
    if set(names) != set(families):
        raise PositioningError(
            f"policy family mismatch: missing={sorted(set(families) - set(names))}; "
            f"unknown={sorted(set(names) - set(families))}"
        )
    scopes = policy["continuous_scope"]
    if not isinstance(scopes, list):
        raise PositioningError("policy: continuous_scope must be a list")
    scope_resources = []
    for row in scopes:
        if not isinstance(row, dict) or set(row) != SCOPE_FIELDS:
            raise PositioningError("continuous scope: unknown or missing field")
        for key in ("resource", "carrier", "scope"):
            if not isinstance(row[key], str) or not row[key].strip():
                raise PositioningError(f"continuous scope: {key} must be text")
        scope_resources.append(row["resource"])
        if row["resource"] not in resources:
            raise PositioningError(
                f"unmanifested continuous resource: {row['resource']}"
            )
        _unique_texts(row["domains"], row["resource"])
        if set(row["domains"]) - set(domains):
            raise PositioningError(f"{row['resource']}: unknown domain")
    if len(scope_resources) != len(set(scope_resources)):
        raise PositioningError("continuous scope: duplicate resource")
    if "cross_corpus" in policy:
        _validate_cross_corpus(policy["cross_corpus"], policy)


def qualify_theorem(topic_id: str, name: str) -> str:
    """Preserve existing qualified references, otherwise use aggregate topic scope."""
    digits = topic_id.removeprefix("fep-")
    return name if "." in name else f"fep_fep{digits}.FEP{digits}.{name}"


def validate_references(
    reviews: Sequence[Mapping[str, Any]],
    relations: Mapping[str, Any],
    known: set[str] | frozenset[str],
) -> None:
    """Reject dangling semantic, relation-witness, and capability theorem references."""
    required = set()
    for review in reviews:
        for name in (
            review["primary_theorem"],
            *review["supporting_theorems"],
            *review["boundary_theorems"],
        ):
            required.add(qualify_theorem(review["id"], name))
    for node in relations["capabilities"]:
        required.update(node.get("evidence", []))
    for edge in relations["edges"]:
        if edge["kind"] in {"formal", "formal_pairing"}:
            if not edge.get("witness"):
                raise PositioningError("theorem-backed edge missing witness")
            required.add(edge["witness"])
    missing = required - known
    if missing:
        raise PositioningError(
            f"dangling theorem references: {', '.join(sorted(missing))}"
        )


def feature_embedding(
    families: Sequence[Mapping[str, Any]], domains: Sequence[str]
) -> dict[str, Any]:
    """Return an explicit binary incidence representation, independent of Lean edges."""
    return {
        "coordinates": list(domains),
        "row_order": [row["family"] for row in families],
        "representation": "binary authored family-domain incidence",
        "distance": "1 - Jaccard similarity; every domain has equal weight",
        "interpretation": (
            "Candidates for reading and comparison only. Family unions may hide "
            "topic differences. This is not a learned text embedding, theorem "
            "implication, geometric isometry, or proof graph."
        ),
        "vectors": {
            row["family"]: [int(domain in row["domains"]) for domain in domains]
            for row in families
        },
    }


def neighbors(
    embedding: Mapping[str, Any], family: str, limit: int = 3
) -> list[dict[str, Any]]:
    """Rank incidence candidates; retain exact intersection and union cardinalities."""
    return _rank_neighbors(_domain_masks(embedding), family, limit)


def _domain_masks(embedding: Mapping[str, Any]) -> dict[str, int]:
    """Pack incidence rows once, preserving their common domain coordinates."""
    return {
        family: sum(1 << i for i, value in enumerate(row) if value)
        for family, row in embedding["vectors"].items()
    }


def _rank_neighbors(
    masks: Mapping[str, int], family: str, limit: int = 3
) -> list[dict[str, Any]]:
    if family not in masks or limit < 1:
        raise PositioningError(
            "neighbor request needs a known family and positive limit"
        )
    origin = masks[family]
    results: list[dict[str, Any]] = []
    for target, candidate in masks.items():
        if target == family:
            continue
        shared = (origin & candidate).bit_count()
        union = (origin | candidate).bit_count()
        results.append(
            {
                "family": target,
                "shared_domains": shared,
                "union_domains": union,
                "jaccard": shared / union,
            }
        )
    return sorted(results, key=lambda row: (-row["jaccard"], row["family"]))[:limit]


StrictLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, _mapping)


class SourceOrigin(str, Enum):  # noqa: UP042 - Preserve the public Enum string representation.
    """Which actual owner bytes were read for this analysis."""

    INSTALLED_PACKAGE = "installed_package"
    CHECKOUT = "checkout"


@dataclass(frozen=True)
class MathematicalPositioning:
    """Immutable analysis with validated typed contracts and detached JSON views."""

    origin: SourceOrigin
    metadata: CatalogueMetadataManifest
    theorem_maturity: TheoremMaturityAudit
    graph: FormalismGraph
    _json: str
    # Keep the reviewed subset of spellings separate from the expanded search
    # index. Export must use these bytes even if the checkout has since moved.
    _ontology_policy: bytes = dataclasses.field(default=b"", repr=False)
    _formal_exchange: bytes = dataclasses.field(default=b"", repr=False)

    def as_dict(self) -> dict[str, Any]:
        """Return a fresh mutable view; changes cannot alter the retained model."""
        result: dict[str, Any] = json.loads(self._json)
        return result

    @cached_property
    def _query_rows(self) -> tuple[tuple[str, str, bytes], ...]:
        """Index this validated snapshot once, without retaining mutable rows.

        Reading one topic can follow several statements. Repeatedly decoding
        the whole catalogue for each lookup was especially costly for this
        operation. The index is private, immutable and local to this model.
        Its construction never consults a path or a different model.
        """
        data = self.as_dict()
        rows: list[tuple[str, str, bytes]] = []

        def add(kind: str, key: str, value: dict[str, Any]) -> None:
            encoded = json.dumps(
                value, ensure_ascii=False, allow_nan=False, separators=(",", ":")
            ).encode("utf-8")
            rows.append((kind, key, encoded))

        by_family: dict[str, list[str]] = {}
        for topic in data["topics"]:
            add("topic", topic["id"], topic)
            by_family.setdefault(topic["family"], []).append(topic["id"])
        for row in data["family_positions"]:
            name = row["family"]
            add("family", name, {**row, "topic_ids": by_family.get(name, [])})
        for name, declaration in data["theorem_analysis"]["declarations"].items():
            add("fully qualified theorem", name, declaration)
        for kind, key, payload in _ontology_query_rows(data["ontology"]):
            add(kind, key, payload)
        add("domains", "", _domain_masks(data["feature_embedding"]))
        add("coordinates", "", {"value": data["cross_corpus_embedding"]})
        return tuple(sorted(rows))

    def _read_row(self, kind: str, key: str) -> dict[str, Any]:
        """Decode just the requested row. Each caller receives its own copy."""
        rows = self._query_rows
        if isinstance(key, str):
            i = bisect_left(rows, (kind, key, b""))
            if i < len(rows) and rows[i][:2] == (kind, key):
                result: dict[str, Any] = json.loads(rows[i][2])
                return result
        raise PositioningError(f"unknown {kind}: {key}")


def _input_paths(project_root: Path | None) -> dict[str, Path]:
    if project_root is None:
        package_data = Path(str(files("fep_formal.data")))
        return {name: package_data / name for name in RESOURCE_OWNERS}
    return {name: Path(project_root) / owner for name, owner in RESOURCE_OWNERS.items()}


def package_resource_drift(project_root: Path) -> tuple[Path, ...]:
    """Read-only byte parity between every canonical owner and its generated copy."""
    root = Path(project_root)
    return tuple(
        root / "src/fep_formal/data" / name
        for name, owner in RESOURCE_OWNERS.items()
        if not (root / "src/fep_formal/data" / name).is_file()
        or (root / "src/fep_formal/data" / name).read_bytes()
        != (root / owner).read_bytes()
    )


def _source_paths(
    project_root: Path | None, inputs: Mapping[str, Path]
) -> dict[str, Path]:
    base = (
        Path(project_root) / "src/fep_formal"
        if project_root is not None
        else Path(str(files("fep_formal")))
    )
    paths = {"inputs/" + name: path for name, path in inputs.items()}
    if project_root is None:
        # Installed mode additionally validates this generated public catalog.
        # Source mode reads the canonical owners instead of consuming its copy.
        paths["data/topics.yaml"] = base / "data/topics.yaml"
    paths.update(
        {
            entry.source_relative_path.removeprefix("src/fep_formal/"): base
            / entry.source_relative_path.removeprefix("src/fep_formal/")
            for entry in BODY_MODULE_MANIFEST
        }
    )
    paths.update(
        {
            "formal/" + module.resource: path
            for module, path in zip(
                FORMAL_MODULES,
                formal_resource_paths(project_root=project_root),
                strict=True,
            )
        }
    )
    paths.update({name: base / name for name in (*_VALIDATOR_OWNERS, *_METHODS_OWNERS)})
    return dict(sorted(paths.items()))


def __getattr__(name: str) -> object:
    """Expose ``BODIES`` lazily so importing this module skips registry build."""
    if name == "BODIES":
        return _registry.BODIES
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def _hashes(paths: Mapping[str, Path]) -> dict[str, str]:
    return {
        name: hashlib.sha256(path.read_bytes()).hexdigest()
        for name, path in paths.items()
    }


_RUNTIME_OWNER_HASHES = {
    name: _SOURCE_RUNTIME_SHA256[name]
    for name in (
        *_VALIDATOR_OWNERS,
        *_METHODS_OWNERS,
        *(
            entry.source_relative_path.removeprefix("src/fep_formal/")
            for entry in BODY_MODULE_MANIFEST
        ),
    )
}


def _validate_runtime_owners(source_hashes: Mapping[str, str]) -> None:
    """Refuse to describe foreign or changed Python using already imported code.

    The root package snapshots owner bytes before any subpackage imports.
    Selected owners are only read, never imported or executed. Exact parity
    prevents cached validators or manifests being labeled with different owner
    bytes. This is bounded model consistency, not continuous custody, a native
    receipt, or execution attestation.
    """
    differences = [
        name
        for name, digest in _RUNTIME_OWNER_HASHES.items()
        if source_hashes.get(name) != digest
    ]
    if differences:
        raise PositioningError(
            "selected Python owners disagree with imported runtime: "
            + ", ".join(differences)
        )


def _validate_body_literals(paths: Mapping[str, Path]) -> None:
    for entry in BODY_MODULE_MANIFEST:
        key = entry.source_relative_path.removeprefix("src/fep_formal/")
        error = _registry._body_literal_error(paths[key].read_bytes(), entry.bodies)
        if error:
            raise PositioningError(f"{key}: {error}")


def _validate_graph_contracts(graph: FormalismGraph, project_root: Path | None) -> None:
    declarations = all_formal_theorem_declarations(project_root)
    required = {ref for node in graph.capabilities for ref in node.evidence}
    required.update(edge.witness for edge in graph.edges if edge.witness is not None)
    if required - declarations:
        raise PositioningError("unresolved capability or edge-witness theorem")
    sources = composed_theorem_sources(project_root)
    for edge in graph.edges:
        if not edge.kind.is_theorem_witnessed:
            continue
        raw = sources.get(edge.witness or "")
        if raw is None:
            raise PositioningError(
                "edge witness must resolve in a manifested composition"
            )
        code = lean_code_without_comments(raw)
        if not all(
            f"fep_fep{topic.removeprefix('fep-')}." in code
            for topic in (edge.source, edge.target)
        ):
            raise PositioningError("theorem-witnessed edge lacks endpoint references")
        if (
            edge.kind is EdgeKind.FORMAL_PAIRING
            and "∧" not in lean_declaration_conclusion(raw)
        ):
            raise PositioningError("formal_pairing must expose a conjunction")


def _validate_packaged_catalogue(
    metadata: CatalogueMetadataManifest, audit: TheoremMaturityAudit
) -> None:
    catalogue = FEPTopicCatalogue.default()
    if catalogue.roster != metadata.roster or catalogue.families != metadata.families:
        raise PositioningError(
            "packaged metadata differs from packaged topic projection"
        )
    for topic, meta, review in zip(
        catalogue.topics, metadata.records, audit.records, strict=True
    ):
        expected = {
            "id": meta.id,
            "title": meta.title,
            "area": meta.area,
            "family": meta.family,
            "mathlib_modules": meta.mathlib_modules,
            "mathlib_status": meta.mathlib_status,
            "primary_theorem": review.primary_theorem,
            "supporting_theorems": review.supporting_theorems,
            "boundary_theorems": review.boundary_theorems,
            "semantic_disposition": review.disposition.value,
            "nl": render_proxy_statement(review),
            "assumption_review": review.assumption_review,
            "non_vacuity": review.non_vacuity,
            "acceptance_probe": review.acceptance_probe,
        }
        if any(getattr(topic, key) != value for key, value in expected.items()):
            raise PositioningError(
                f"{topic.id}: methods resources drift from packaged catalog"
            )


def build_mathematical_positioning(
    project_root: Path | None = None,
) -> MathematicalPositioning:
    """Validate actual installed resources or an explicitly selected canonical checkout."""
    inputs = _input_paths(project_root)
    paths = _source_paths(project_root, inputs)
    before = _hashes(paths)
    _validate_runtime_owners(before)
    raw = {
        name: load_yaml(path) for name, path in inputs.items() if name.endswith(".yaml")
    }
    _validate_body_literals(paths)
    metadata = load_catalogue_metadata(inputs["catalogue_metadata.yaml"])
    validate_body_roster(_registry.BODIES, metadata.topic_ids)
    validate_body_family_ownership({row.id: row.family for row in metadata.records})
    audit = load_theorem_maturity(
        inputs["theorem_maturity.yaml"],
        bodies=_registry.BODIES,
        roster_ids=metadata.topic_ids,
    )
    graph = load_formalism_graph(
        inputs["formalism_relations.yaml"], roster_ids=metadata.topic_ids
    )
    policy = raw["positioning.yaml"]
    validate_policy(
        policy, metadata.families, {module.resource for module in FORMAL_MODULES}
    )
    _validate_graph_contracts(graph, project_root)
    validate_references(
        raw["theorem_maturity.yaml"]["topics"],
        raw["formalism_relations.yaml"],
        all_formal_theorem_declarations(project_root),
    )
    if project_root is None:
        _validate_packaged_catalogue(metadata, audit)
    gap_ids = {
        row.id
        for row in audit.records
        if row.disposition.value in {"scope_gap", "assumption_gap"}
    }
    blocked = {edge.source for edge in graph.edges if edge.kind is EdgeKind.BLOCKED_BY}
    formalized = {
        row.id for row in audit.records if row.disposition.value == "formalized"
    }
    if gap_ids - blocked or formalized & blocked:
        raise PositioningError("semantic gap and blocked_by graph disagree")
    reviews = {row["id"]: row for row in raw["theorem_maturity.yaml"]["topics"]}
    contexts = {row["family"]: row for row in policy["families"]}
    theorem_analysis = _theorem_analysis_index(paths)
    exchange = inputs["formal-exchange.json"].read_bytes()
    if hashlib.sha256(exchange).hexdigest() != before["inputs/formal-exchange.json"]:
        raise PositioningError("source changed during methods analysis")
    ontology = _ontology_index(
        raw["ontology.yaml"],
        set(metadata.topic_ids),
        theorem_analysis,
        exchange,
    )
    if set(theorem_analysis) != all_formal_theorem_declarations(project_root):
        raise PositioningError(
            "theorem-analysis declaration roster disagrees with canonical resolution"
        )
    ownership = {
        topic_id: entry.source_relative_path
        for entry in BODY_MODULE_MANIFEST
        for topic_id in entry.bodies
    }
    topics = []
    for row in raw["catalogue_metadata.yaml"]["topics"]:
        topic_id, review = row["id"], reviews[row["id"]]
        digits = topic_id.removeprefix("fep-")
        topics.append(
            {
                **row,
                "semantic_review": review,
                "canonical_namespace": f"FEP{digits}",
                "aggregate_namespace": f"fep_fep{digits}.FEP{digits}",
                "primary_theorem_qualified": qualify_theorem(
                    topic_id, review["primary_theorem"]
                ),
                "reviewed_theorems_qualified": {
                    key: [qualify_theorem(topic_id, name) for name in review[key]]
                    for key in ("supporting_theorems", "boundary_theorems")
                },
                "mathematical_context": {
                    "classification_scope": "inherited_family_context",
                    "domains": contexts[row["family"]]["domains"],
                    "interpretation": "Editorial family union; exact topic claims remain in the semantic contract.",
                },
                "body_source": ownership[topic_id],
                "canonical_body_sha256": hashlib.sha256(
                    _registry.BODIES[topic_id].encode()
                ).hexdigest(),
                "body_theorem_count": len(
                    LEAN_THEOREM_RE.findall(
                        lean_code_without_comments(_registry.BODIES[topic_id])
                    )
                ),
            }
        )
    theorem_counts = Counter(formal_theorem_modules(project_root).values())
    inventory = [
        {
            "resource": module.resource,
            "lean_module": module.lean_module,
            "role": module.role.value,
            "declaration_namespace": module.declaration_namespace,
            "theorem_count": theorem_counts[module.lean_module],
        }
        for module in FORMAL_MODULES
    ]
    embedding = feature_embedding(policy["families"], list(policy["domains"]))
    masks = _domain_masks(embedding)
    cross_corpus = _cross_corpus_model(policy, before)
    origin = (
        SourceOrigin.CHECKOUT
        if project_root is not None
        else SourceOrigin.INSTALLED_PACKAGE
    )
    if before != _hashes(paths):
        raise PositioningError("source changed during methods analysis")
    document = {
        "schema_version": 1,
        "package_version": __version__,
        "source_origin": origin.value,
        "evidence_boundary": EVIDENCE_BOUNDARY,
        "counts": {
            "topics": len(topics),
            "families": len(policy["families"]),
            "domains": len(policy["domains"]),
            "authored_edges": len(graph.edges),
            "capabilities": len(graph.capabilities),
            "formal_modules": len(inventory),
            "relation_kinds": dict(
                sorted(Counter(edge.kind.value for edge in graph.edges).items())
            ),
            "semantic_dispositions": audit.disposition_counts,
        },
        "source_sha256": before,
        "domains": policy["domains"],
        "family_positions": policy["families"],
        "continuous_scope": policy["continuous_scope"],
        "formal_inventory": inventory,
        "semantic_policy": {
            key: value
            for key, value in raw["theorem_maturity.yaml"].items()
            if key != "topics"
        },
        "topics": topics,
        "theorem_analysis": {
            "analysis_boundary": ANALYSIS_BOUNDARY,
            "declarations": theorem_analysis,
            "reviewed_topic_count": len(topics),
        },
        "authored_relations": raw["formalism_relations.yaml"],
        "ontology": ontology,
        "feature_embedding": embedding,
        "cross_corpus_embedding": cross_corpus,
        "retrieval_candidates": {
            row["family"]: _rank_neighbors(masks, row["family"])
            for row in policy["families"]
        },
        "numerical_probes": evaluate_boundary_probes(),
    }
    return MathematicalPositioning(
        origin,
        metadata,
        audit,
        graph,
        json.dumps(document, ensure_ascii=False, sort_keys=True, allow_nan=False),
        _ontology_policy=json.dumps(
            raw["ontology.yaml"], sort_keys=True, allow_nan=False
        ).encode(),
        _formal_exchange=exchange,
    )


_ONTOLOGY_OWNERS = (
    ".github/gnn-pin.json",
    "GNN/act_inf_ontology_terms.json",
    "GNN/declared-labels.json",
    "ontology.json",
    "ontology.source.json",
    "ontology.toml",
    "releases.json",
    "schemas/gnn-terms-v1.json",
    "scripts/formal_exchange.py",
    "scripts/free_energy_example.py",
    "scripts/functional_projection.py",
    "scripts/ontology.py",
    "scripts/validate_gnn_conformance.py",
)


def _exchange_labels(
    gnn: Mapping[str, Any], policy: Mapping[str, Any]
) -> dict[str, str]:
    """Resolve every recorded spelling. Check the additional explicit absences."""
    if (
        set(gnn) != {"revision", "vocabulary_sha256", "declared"}
        or gnn["revision"] != policy["gnn_revision"]
        or not isinstance(gnn["vocabulary_sha256"], str)
        or not re.fullmatch(r"[a-f0-9]{64}", gnn["vocabulary_sha256"])
        or not isinstance(gnn["declared"], dict)
    ):
        raise PositioningError("invalid ontology GNN provenance")
    labels: dict[str, str] = {}
    for label, term_id in gnn["declared"].items():
        if not re.fullmatch(r"[A-Z][A-Za-z0-9]+", label) or (
            term_id is not None
            and (
                not isinstance(term_id, str)
                or not re.fullmatch(r"term-[a-z0-9]+(?:-[a-z0-9]+)*", term_id)
            )
        ):
            raise PositioningError(f"malformed GNN declaration: {label}")
        labels[label] = "unresolved" if term_id is None else term_id
    for label, expected in policy["gnn_labels"].items():
        if labels.get(label, "absent") != expected:
            raise PositioningError(f"GNN binding drift: {label}")
    if (
        len(labels) != 64
        or sum(value != "unresolved" for value in labels.values()) != 17
    ):
        raise PositioningError("unexpected GNN declaration counts")
    # Only a reviewed absence can be queried as such. Unknown input may be a typo.
    labels.update(policy["gnn_labels"])
    return dict(sorted(labels.items()))


def _ontology_exchange(policy: Mapping[str, Any], raw: bytes) -> dict[str, Any]:
    """Read the pinned selection, retain blanks and check all finite examples."""
    from fep_formal.verification._jsonutil import load_strict_json

    if (
        len(raw) > 256 * 1024
        or hashlib.sha256(raw).hexdigest() != policy["exchange_sha256"]
    ):
        raise PositioningError("unreviewed ontology exchange bytes")
    try:
        exchange = load_strict_json(raw.decode("utf-8"))
        terms = exchange["terms"]
        owners = exchange["owners_sha256"]
        gnn = exchange["gnn"]
        if (
            set(exchange)
            != {
                "schema",
                "release",
                "owners_sha256",
                "gnn",
                "terms",
                "convention",
                "examples",
            }
            or exchange["schema"] != "active-inference-ontology/formal-exchange/v1"
            or not isinstance(exchange["release"], dict)
            or set(exchange["release"]) != {"version", "date", "label"}
            or not all(
                isinstance(x, str) and x.strip() for x in exchange["release"].values()
            )
            or date.fromisoformat(exchange["release"]["date"]).isoformat()
            != exchange["release"]["date"]
            or not isinstance(owners, dict)
            or owners.keys() != set(_ONTOLOGY_OWNERS)
            or not all(
                isinstance(v, str) and re.fullmatch(r"[a-f0-9]{64}", v)
                for v in owners.values()
            )
            or exchange["release"]["version"] != policy["release"]
            or owners["ontology.source.json"] != policy["source_sha256"]
            or owners["ontology.json"] != policy["export_sha256"]
            or not isinstance(gnn, dict)
            or not isinstance(terms, dict)
            or terms.keys() != policy["links"].keys()
        ):
            raise PositioningError("ontology exchange provenance or selection changed")
        for key, record in terms.items():
            definitions = record["definitions"]
            aliases = record["aliases"]
            if (
                set(record) != {"status", "term", "definitions", "aliases"}
                or record["status"] != "published"
                or record["term"] != policy["links"][key]["label"]
                or not isinstance(definitions, dict)
                or set(definitions) != {"primary", "secondary"}
                or any(
                    x is not None and not isinstance(x, str)
                    for x in definitions.values()
                )
                or not isinstance(aliases, list)
                or not all(isinstance(x, str) and x.strip() for x in aliases)
                or len(set(aliases)) != len(aliases)
            ):
                raise PositioningError(f"published term drift: {key}")
        labels = _exchange_labels(gnn, policy)
        experiments = _resolution_examples(exchange["convention"], exchange["examples"])
    except PositioningError:
        raise
    except BoundaryProbeError as error:
        raise PositioningError(f"invalid ontology experiment: {error}") from error
    except (TypeError, ValueError, KeyError, ArithmeticError) as error:
        raise PositioningError("malformed ontology exchange") from error
    return {
        "vocabulary": terms,
        "gnn_labels": labels,
        "gnn_vocabulary_sha256": gnn["vocabulary_sha256"],
        "gnn_declared_count": len(gnn["declared"]),
        "experiments": experiments,
    }


def _ontology_index(
    policy: dict[str, Any],
    topics: set[str],
    declarations: dict[str, dict[str, Any]],
    exchange: bytes,
) -> dict[str, Any]:
    """Bind curated term links to exact sources without adding graph edges."""
    required = {
        "schema",
        "repository",
        "release",
        "exchange_sha256",
        "source_sha256",
        "export_sha256",
        "gnn_revision",
        "bindings_sha256",
        "links",
        "gnn_labels",
    }
    if (
        set(policy) != required
        or policy["schema"] != "fep-formal/ontology-links/v1"
        or policy["repository"] != "ActiveInferenceInstitute/Active_Inference_Ontology"
        or policy["release"] != "v5"
    ):
        raise PositioningError("invalid ontology link contract")
    for field in ("exchange_sha256", "source_sha256", "export_sha256", "gnn_revision"):
        value = policy[field]
        width = 40 if field == "gnn_revision" else 64
        if (
            not isinstance(value, str)
            or len(value) != width
            or not re.fullmatch(r"[0-9a-f]+", value)
        ):
            raise PositioningError(f"invalid ontology identity: {field}")
    links = policy["links"]
    if not isinstance(links, dict) or not links:
        raise PositioningError("empty ontology link selection")
    bound: dict[str, Any] = {}
    for term_id, row in links.items():
        if (
            not isinstance(term_id, str)
            or not re.fullmatch(r"term-[a-z0-9]+(?:-[a-z0-9]+)*", term_id)
            or not isinstance(row, dict)
            or set(row) != {"label", "role", "scope", "topics", "declarations"}
            or row["role"]
            not in ("component", "convention", "boundary", "specialization")
            or not all(
                isinstance(row[k], str) and row[k].strip() for k in ("label", "scope")
            )
        ):
            raise PositioningError(f"invalid ontology link: {term_id}")
        if set(_unique_texts(row["topics"], term_id)) - topics:
            raise PositioningError(f"unknown ontology topic for {term_id}")
        for name in _unique_texts(row["declarations"], term_id):
            if name not in declarations:
                raise PositioningError(
                    f"unknown ontology declaration for {term_id}: {name}"
                )
            source = declarations[name]
            bound[name] = [
                source["source_owner"],
                source["statement"],
                source["namespace_variable_context"],
            ]
    labels = policy["gnn_labels"]
    if not isinstance(labels, dict) or not labels:
        raise PositioningError("empty ontology GNN label selection")
    for label, target in labels.items():
        if (
            not isinstance(label, str)
            or not re.fullmatch("[A-Z][A-Za-z0-9]+", label)
            or not isinstance(target, str)
            or (target not in ("absent", "unresolved") and target not in links)
        ):
            raise PositioningError(f"invalid ontology GNN resolution for {label}")
    # The declaration union stays unchanged if two terms exchange witnesses.
    # Authenticate assignments, scopes and lexical provenance as well.
    reviewed = {k: v for k, v in policy.items() if k != "bindings_sha256"}
    binding = json.dumps(
        {"policy": reviewed, "declarations": bound},
        sort_keys=True,
        separators=(",", ":"),
    ).encode()
    if hashlib.sha256(binding).hexdigest() != policy["bindings_sha256"]:
        raise PositioningError("ontology assignment, statement or source owner changed")
    return {
        **policy,
        **_ontology_exchange(policy, exchange),
        "attribution": (
            "Active Inference Institute, Active Inference Ontology v5, ontology.json "
            "(https://doi.org/10.5281/zenodo.7972289). Selected definitions and aliases "
            "reproduced under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/). "
            "FEP_Formal supplies the interpretations and mathematical links."
        ),
        "scope": (
            "Curated finite interpretations of selected published IDs. Topics are reading "
            "context. A link implies neither equivalence nor a new scientific dependency."
        ),
        "declaration_count": len(bound),
    }


def _ontology_query_rows(
    index: dict[str, Any],
) -> Iterator[tuple[str, str, dict[str, Any]]]:
    """Keep one term payload per ID, with ordered reverse lists for exact selectors."""
    yield "ontology", "", index
    yield (
        "ontology metadata",
        "",
        {
            key: value
            for key, value in index.items()
            if key not in {"experiments", "links", "vocabulary", "gnn_labels"}
        },
    )
    selectors: dict[str, list[str]] = {}
    labels: dict[str, dict[str, str]] = {}
    for label, target in index["gnn_labels"].items():
        labels.setdefault(target, {})[label] = target
    for term, link in index["links"].items():
        yield "ontology term", term, {"link": link, "term": index["vocabulary"][term]}
        for key in (term, *link["topics"], *link["declarations"]):
            selectors.setdefault(key, []).append(term)
    # Label spelling takes precedence even if the target has no curated links.
    for key, terms in selectors.items():
        if key not in index["gnn_labels"]:
            yield (
                "ontology selector",
                key,
                {
                    "terms": terms,
                    "gnn_match": None,
                    "gnn_labels": dict(
                        sorted(
                            (k, v)
                            for term in terms
                            for k, v in labels.get(term, {}).items()
                        )
                    ),
                },
            )
    for label, target in index["gnn_labels"].items():
        terms = selectors.get(target, [])
        unresolved = target in ("absent", "unresolved")
        yield (
            "ontology selector",
            label,
            {
                "terms": terms,
                "gnn_match": {
                    "label": label,
                    "status": target
                    if unresolved
                    else "linked"
                    if terms
                    else "outside-selection",
                    "term_id": None if unresolved else target,
                },
                "gnn_labels": {label: target},
            },
        )

    experiments = index["experiments"]
    choice = experiments["joint_policy"]
    for name, calculation in experiments["cases"].items():
        yield (
            "ontology example",
            name,
            {
                "example": name,
                "exchange_sha256": index["exchange_sha256"],
                "release": index["release"],
                "attribution": index["attribution"],
                "scope": experiments["scope"],
                "convention": experiments["convention"],
                "calculation": calculation,
                "joint_policy": choice
                if name in (choice["trial"], choice["alternative"])
                else None,
            },
        )


def inspect_ontology(
    model: MathematicalPositioning,
    selector: str | None = None,
    *,
    example: str | None = None,
) -> dict[str, Any]:
    """Select a term link by identity or retrieve a checked experiment by name."""
    if example is not None:
        if selector is not None:
            raise PositioningError("choose an ontology selector or an example")
        return model._read_row("ontology example", example)
    if selector is None:
        return model._read_row("ontology", "")
    selection = model._read_row("ontology selector", selector)
    rows = {key: model._read_row("ontology term", key) for key in selection["terms"]}
    return {
        **model._read_row("ontology metadata", ""),
        "selector": selector,
        "gnn_match": selection["gnn_match"],
        "vocabulary": {k: row["term"] for k, row in rows.items()},
        "declaration_count": len(
            {name for row in rows.values() for name in row["link"]["declarations"]}
        ),
        "links": {k: row["link"] for k, row in rows.items()},
        "gnn_labels": selection["gnn_labels"],
    }


def inspect_topic(model: MathematicalPositioning, topic_id: str) -> dict[str, Any]:
    """Read one exact contract; reject unknown identities."""
    return model._read_row("topic", topic_id)


def inspect_theorem(
    model: MathematicalPositioning, qualified_name: str
) -> dict[str, Any]:
    """Read one unambiguous exact source declaration; never guess short-name scope."""
    return model._read_row("fully qualified theorem", qualified_name)


def analyze_topic(model: MathematicalPositioning, topic_id: str) -> dict[str, Any]:
    """Join exact source syntax and maintained prose without promoting either."""
    topic = inspect_topic(model, topic_id)
    review = topic["semantic_review"]
    return {
        "topic_id": topic_id,
        "analysis_boundary": ANALYSIS_BOUNDARY,
        "primary": inspect_theorem(model, topic["primary_theorem_qualified"]),
        "supporting": [
            inspect_theorem(model, name)
            for name in topic["reviewed_theorems_qualified"]["supporting_theorems"]
        ],
        "boundary": [
            inspect_theorem(model, name)
            for name in topic["reviewed_theorems_qualified"]["boundary_theorems"]
        ],
        "maintained_semantic_analysis": {
            "source_owner": "config/theorem_maturity.yaml",
            "disposition": review["disposition"],
            "invariant": review["invariant"],
            "assumption_review": review["assumption_review"],
            "non_vacuity": review["non_vacuity"],
            "acceptance_probe": review["acceptance_probe"],
            "rendered_prose": f"{review['invariant']} Assumption scope: {review['assumption_review']} Semantic disposition: `{review['disposition']}`.",
            "interpretation": "Maintained source-grounded prose; no certified natural-language equivalence or new scientific review is inferred.",
        },
    }


def cross_corpus_embedding(model: MathematicalPositioning) -> dict[str, Any]:
    """Read the common authored mathematical coordinates and their diagnostic MDS."""
    result = model._read_row("coordinates", "")["value"]
    if result is None:
        raise PositioningError("cross-corpus coordinate table is not configured")
    return cast(dict[str, Any], result)


def inspect_family(model: MathematicalPositioning, family: str) -> dict[str, Any]:
    """Read authored family context together with its exact topic IDs."""
    return model._read_row("family", family)


def positioning_neighbors(
    model: MathematicalPositioning, family: str, limit: int = 3
) -> list[dict[str, Any]]:
    """Read feature-space comparison candidates, independent of authored edges."""
    return _rank_neighbors(model._read_row("domains", ""), family, limit)


def _installed_query_binding() -> tuple[str, tuple[tuple[str, str, int], ...]]:
    """Bind consumed installed owners to the wheel's standard RECORD metadata.

    This is integrity relative to trusted installed distribution metadata, not
    authentication against replacement of the entire package and its RECORD.
    """
    import base64
    import csv
    import io
    from importlib.metadata import PackageNotFoundError, distribution

    package = Path(str(files("fep_formal")))
    try:
        canonical_package = package.resolve()
        installed = distribution("fep_formal")
        record_text = installed.read_text("RECORD")
        if not record_text:
            raise PositioningError(
                "installed query requires a wheel with RECORD metadata"
            )
        if (
            Path(str(installed.locate_file("fep_formal"))).resolve()
            != canonical_package
        ):
            raise PositioningError(
                "installed distribution does not own this imported package"
            )
        records: dict[str, tuple[str, str]] = {}
        for row in csv.reader(io.StringIO(record_text), strict=True):
            if len(row) != 3 or not row[0] or row[0] in records:
                raise PositioningError(
                    "installed RECORD has malformed or duplicate members"
                )
            records[row[0]] = (row[1], row[2])
        sources = _source_paths(None, _input_paths(None))
        sources.update(
            ("package-python/" + path.relative_to(package).as_posix(), path)
            for path in package.rglob("*.py")
        )
        bound: dict[str, tuple[str, int]] = {}
        for path in sources.values():
            try:
                relative = path.relative_to(package).as_posix()
            except ValueError:
                # Resource discovery can resolve a directory alias while the
                # import loader retains it. Preserve logical member names when
                # available; only rebase physically resolved paths otherwise.
                try:
                    relative = path.relative_to(canonical_package).as_posix()
                except ValueError as exc:
                    raise PositioningError(
                        "installed query member is outside the imported package"
                    ) from exc
            member = "fep_formal/" + relative
            if Path(str(installed.locate_file(member))).resolve() != path.resolve():
                raise PositioningError(
                    f"installed query member has a foreign location: {relative}"
                )
            data = path.read_bytes()
            digest = hashlib.sha256(data).digest()
            encoded = base64.urlsafe_b64encode(digest).rstrip(b"=").decode("ascii")
            if records.get(member) != ("sha256=" + encoded, str(len(data))):
                raise PositioningError(
                    f"installed query member disagrees with wheel RECORD: {relative}"
                )
            bound[member] = (digest.hex(), len(data))
    except (OSError, UnicodeError, csv.Error, PackageNotFoundError) as exc:
        raise PositioningError(
            f"installed query cannot validate wheel metadata: {exc}"
        ) from exc
    return (
        hashlib.sha256(record_text.encode()).hexdigest(),
        tuple((name, digest, size) for name, (digest, size) in sorted(bound.items())),
    )


def load_packaged_formalism_query() -> MathematicalPositioning:
    """Return the existing immutable query model from verified installed owners.

    Canonical joins and schema remain owned by build_mathematical_positioning.
    The standard wheel RECORD supplies the additional installed integrity gate;
    no parallel mathematical registry, bundled proof receipt, or child process
    is introduced. Editable/unverifiable distributions fail closed. Use the
    existing explicit checkout builder for authoring inspection instead.
    """
    before = _installed_query_binding()
    model = build_mathematical_positioning()
    if _installed_query_binding() != before:
        raise PositioningError(
            "installed query source or distribution metadata changed"
        )
    return model
