"""Bind GNN model annotations to reviewed ontology terms and FEP declarations.

Run ``python3 -m specs.ontology-bridge.annotations DOCUMENT TRACE_DIR
--expect-sha256 TRACE_SHA256 [--gnn-root GNN_ROOT]``.

The document is parsed only through its canonical ``ActInfOntologyAnnotation``
Markdown section (whitespace variation in that heading is accepted, matching
GNN's section matcher). Each ``variable=Label`` pair is resolved against the
reviewed exchange and trace without executing GNN or FEP code. Linked labels
list their exact FEP_Formal declarations and statement hashes.

With ``--gnn-root``, the optional report also verifies a GNN checkout's pinned
ontology bridge copy and records any label-resolution drift between that pin
and the reviewed exchange. No command writes files or runs Lean.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import stat
from collections import Counter
from pathlib import Path
from typing import Any

from . import read_trace

SCHEMA = "fep-formal/gnn-annotation-evidence/v1"
DOCUMENT_LIMIT = 4 * 1024 * 1024
BRIDGE_LIMIT = 1024 * 1024
REQUIRED_PIN_KEYS = (
    "repository",
    "commit",
    "release",
    "path",
    "schema",
    "sha256",
    "sourceSha256",
    "exportSha256",
)


def _regular_bytes(path: Path, limit: int, name: str) -> bytes:
    path = Path(path)
    source = path.lstat()
    if not stat.S_ISREG(source.st_mode):
        raise ValueError(f"{name} must be a regular file")
    flags = (
        os.O_RDONLY
        | getattr(os, "O_BINARY", 0)
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_NONBLOCK", 0)
    )
    with os.fdopen(os.open(path, flags), "rb") as stream:
        if not os.path.samestat(source, os.fstat(stream.fileno())):
            raise ValueError(f"{name} changed during open")
        raw = stream.read(limit + 1)
    if len(raw) > limit:
        raise ValueError(f"{name} exceeds {limit} bytes")
    return raw


def _annotations(text: str) -> list[tuple[str, str]]:
    """Parse one canonical annotation section, failing closed on malformed lines."""
    lines = text.splitlines()
    starts = [
        index
        for index, line in enumerate(lines)
        if re.match(r"^##\s+", line)
        and re.sub(r"\s+", "", line[2:].strip()) == "ActInfOntologyAnnotation"
    ]
    if len(starts) != 1:
        raise ValueError("expected exactly one ActInfOntologyAnnotation section")
    rows: list[tuple[str, str]] = []
    seen: set[str] = set()
    for line in lines[starts[0] + 1 :]:
        if re.match(r"^##\s+", line):
            break
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        body = line.split("#", 1)[0].strip()
        if not body:
            continue
        if "=" not in body:
            raise ValueError("malformed ontology annotation line")
        variable, label = (part.strip() for part in body.split("=", 1))
        if (
            not variable
            or not label
            or any(character.isspace() for character in label)
            or "=" in label
        ):
            raise ValueError("invalid ontology annotation line")
        if variable == "π" or variable.lower() == "pi":
            variable = "π"
        if variable in seen:
            raise ValueError(f"duplicate ontology annotation variable: {variable}")
        seen.add(variable)
        rows.append((variable, label))
    if not rows:
        raise ValueError("empty ActInfOntologyAnnotation section")
    return rows


def _resolution(
    labels: dict[str, str], links: dict[str, Any], label: str
) -> tuple[str, str | None]:
    if label not in labels:
        return "not-declared", None
    target = labels[label]
    if target in ("unresolved", "absent"):
        return target, None
    return ("linked" if target in links else "outside-selection"), target


def _declaration_rows(trace: dict[str, Any], term_id: str) -> list[dict[str, Any]]:
    rows = []
    for name in trace["policy"]["links"][term_id]["declarations"]:
        row = trace["declarations"][name]
        owner = row["source_owner"]
        rows.append(
            {
                "name": name,
                "source_owner": owner,
                "source_line": row["source_line"],
                "owner_sha256": trace["owners_sha256"][owner],
                "statement_sha256": row["statement_sha256"],
            }
        )
    return rows


def _gnn_pin_report(
    root: Path,
    exchange: dict[str, Any],
    annotations: list[dict[str, Any]],
) -> dict[str, Any]:
    base = root / "src" / "gnn" / "ontology"
    bridge_path = base / "active_inference_ontology_terms.json"
    pin_path = base / "ontology-pin.json"
    bridge_raw = _regular_bytes(bridge_path, BRIDGE_LIMIT, bridge_path.name)
    pin_raw = _regular_bytes(pin_path, BRIDGE_LIMIT, pin_path.name)
    bridge = read_trace._decode_json(bridge_raw)
    pin = read_trace._decode_json(pin_raw)
    if not isinstance(bridge, dict) or not isinstance(pin, dict):
        raise TypeError("GNN ontology bridge and pin must be JSON objects")
    declared = bridge.get("declared")
    if not isinstance(declared, dict):
        raise TypeError("GNN ontology bridge has no declared label table")
    errors: list[str] = []
    for key in REQUIRED_PIN_KEYS:
        if not isinstance(pin.get(key), str) or not pin[key].strip():
            errors.append(f"pin is missing {key}")
    raw_sha = hashlib.sha256(bridge_raw).hexdigest()
    if pin.get("sha256") != raw_sha:
        errors.append("pinned bridge copy SHA-256 differs from the pin")
    if (
        pin.get("repository") != "ActiveInferenceInstitute/Active_Inference_Ontology"
        or pin.get("path") != "GNN/act_inf_ontology_terms.json"
        or pin.get("release") != "v5"
    ):
        errors.append("pin identity does not name the reviewed ontology bridge")
    if (
        bridge.get("schema") != pin.get("schema")
        or bridge.get("schema") != "active-inference-ontology/gnn-terms/v1"
    ):
        errors.append("bridge schema disagrees with the pin")
    source = bridge.get("source") if isinstance(bridge.get("source"), dict) else {}
    export = bridge.get("export") if isinstance(bridge.get("export"), dict) else {}
    if source.get("sha256") != pin.get("sourceSha256"):
        errors.append("bridge source digest disagrees with the pin")
    if export.get("sha256") != pin.get("exportSha256"):
        errors.append("bridge export digest disagrees with the pin")
    counts = bridge.get("counts") if isinstance(bridge.get("counts"), dict) else {}
    resolved = sum(
        isinstance(entry, dict) and entry.get("status") == "resolved"
        for entry in declared.values()
    )
    expected_counts = {
        "declaredLabels": len(declared),
        "resolvedDeclaredLabels": resolved,
        "unresolvedDeclaredLabels": len(declared) - resolved,
        "terms": len(bridge.get("terms"))
        if isinstance(bridge.get("terms"), dict)
        else 0,
    }
    if any(counts.get(key) != value for key, value in expected_counts.items()):
        errors.append("bridge counts disagree with its declared and term tables")
    owners = exchange["owners_sha256"]
    consistency = []
    summary: Counter[str] = Counter()
    for row in annotations:
        label = row["label"]
        entry = declared.get(label)
        if entry is None:
            gnn_status, gnn_term = "not-declared", None
        elif not isinstance(entry, dict) or entry.get("status") not in (
            "resolved",
            "unresolved",
        ):
            raise ValueError(f"malformed GNN ontology declaration for {label}")
        else:
            gnn_status = entry["status"]
            gnn_term = entry.get("id") if gnn_status == "resolved" else None
            if gnn_status == "resolved" and not isinstance(gnn_term, str):
                raise ValueError(f"resolved GNN label has no term id: {label}")
        current_term = row["term_id"]
        if row["status"] in ("linked", "outside-selection"):
            if gnn_status == "resolved" and gnn_term == current_term:
                comparison = "agree"
            elif gnn_status == "resolved":
                comparison = "conflict"
            elif entry is None:
                comparison = "missing-from-gnn"
            else:
                comparison = "stale-unresolved"
        elif gnn_status == "not-declared":
            comparison = "agree" if row["status"] == "not-declared" else "conflict"
        elif gnn_status == "unresolved":
            comparison = (
                "agree" if row["status"] in ("unresolved", "absent") else "conflict"
            )
        else:
            comparison = "conflict"
        summary[comparison] += 1
        consistency.append(
            {
                "variable": row["variable"],
                "label": label,
                "reviewed_status": row["status"],
                "reviewed_term_id": current_term,
                "gnn_status": gnn_status,
                "gnn_term_id": gnn_term,
                "comparison": comparison,
            }
        )
    return {
        "commit": pin.get("commit"),
        "release": pin.get("release"),
        "bridge_sha256": raw_sha,
        "pin_sha256": hashlib.sha256(pin_raw).hexdigest(),
        "source_sha256": source.get("sha256"),
        "export_sha256": export.get("sha256"),
        "source_matches_reviewed_exchange": source.get("sha256")
        == owners.get("ontology.source.json"),
        "export_matches_reviewed_exchange": export.get("sha256")
        == owners.get("ontology.json"),
        "pinned_declared_labels": len(declared),
        "pinned_resolved_labels": resolved,
        "verified": not errors,
        "errors": errors,
        "annotation_consistency": consistency,
        "consistency_counts": dict(sorted(summary.items())),
    }


def annotation_evidence(
    document: Path,
    trace_dir: Path,
    *,
    expect_sha256: str,
    gnn_root: Path | None = None,
) -> dict[str, Any]:
    """Return a checked evidence record for one GNN document's annotations."""
    trace_path = Path(trace_dir) / "ontology-trace.json"
    trace = read_trace._read(trace_path, expect_sha256)
    policy = read_trace._header(trace)
    exchange = read_trace._read(
        Path(trace_dir) / "formal-exchange.json", policy["exchange_sha256"]
    )
    labels = read_trace._exchange(policy, exchange)
    read_trace._bindings(trace, policy)
    read_trace._examples(trace, exchange)
    document = Path(document)
    raw = _regular_bytes(document, DOCUMENT_LIMIT, document.name)
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as error:
        raise ValueError("document is not strict UTF-8") from error
    parsed = _annotations(text)
    links = policy["links"]
    annotations: list[dict[str, Any]] = []
    status_counts: Counter[str] = Counter()
    linked_declarations: set[str] = set()
    for variable, label in parsed:
        status, term_id = _resolution(labels, links, label)
        status_counts[status] += 1
        row: dict[str, Any] = {
            "variable": variable,
            "label": label,
            "status": status,
            "term_id": term_id,
            "selected": status == "linked",
            "role": None,
            "scope": None,
            "topics": [],
            "declarations": [],
        }
        if status == "linked" and term_id is not None:
            link = links[term_id]
            row.update(
                role=link["role"],
                scope=link["scope"],
                topics=link["topics"],
                declarations=_declaration_rows(trace, term_id),
            )
            linked_declarations.update(link["declarations"])
        annotations.append(row)
    report: dict[str, Any] = {
        "schema": SCHEMA,
        "document": {
            "name": document.name,
            "size": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
        },
        "trace_sha256": expect_sha256,
        "exchange_sha256": policy["exchange_sha256"],
        "bindings_sha256": policy["bindings_sha256"],
        "release": policy["release"],
        "gnn_revision": policy["gnn_revision"],
        "counts": {
            "annotations": len(annotations),
            "linked": status_counts["linked"],
            "outside-selection": status_counts["outside-selection"],
            "unresolved": status_counts["unresolved"],
            "absent": status_counts["absent"],
            "not-declared": status_counts["not-declared"],
            "distinct_declarations": len(linked_declarations),
        },
        "annotations": annotations,
    }
    if gnn_root is not None:
        report["gnn_pin"] = _gnn_pin_report(Path(gnn_root), exchange, annotations)
    return report


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(
        description="Bind a GNN document's ontology annotations to reviewed FEP evidence.",
        allow_abbrev=False,
    )
    parser.add_argument("document", type=Path)
    parser.add_argument("trace_dir", type=Path)
    parser.add_argument("--expect-sha256", required=True)
    parser.add_argument("--gnn-root", type=Path)
    args = parser.parse_args(argv)
    try:
        report = annotation_evidence(
            args.document,
            args.trace_dir,
            expect_sha256=args.expect_sha256,
            gnn_root=args.gnn_root,
        )
    except (KeyError, OSError, TypeError, ValueError, RecursionError) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
