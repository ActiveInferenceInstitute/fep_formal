"""Replay a reviewed finite exchange and trace exact ontology IDs to Lean names."""

import argparse
import json
from collections import defaultdict
from pathlib import Path
from typing import Any

from check import EXPORT, GNN_COPY, GNN_PIN, LABELS, ROOT, check, execution_pin, require
from finite_scores import verify_example

from fep_formal.bridge import ontology_bindings
from fep_formal.bridge.custody import contained_file, validate_binding
from fep_formal.bridge.operations import check_sources
from fep_formal.output.fsutil import sha256_bytes
from fep_formal.verification.formalism_audit import validate_formalism_audit_receipt

FIXTURE = "specs/ontology-bridge/fixtures/formal-exchange.json"
EXCHANGE_SHA256 = "c52a00cc8ba10dbd8dbea9323e3c5b987c2af88a9f1583485f8c7535470e42ad"
AIO_HEAD = "aaaa4fa0384241a26573dc1e75f829ba84244884"
GNN_HEAD = "92f9ce9159c9702a7d7019c8a560ac70a32dbad3"
GNN_PIN_SHA256 = "44fe1db75850b821a63c1e6e76189410f994f4b0b1e651dc3d2118f1af62db06"
Object = dict[str, Any]


def sources(
    data: Object,
    cross: Object,
    aio: Path | None,
    gnn: Path | None,
    execution: Path | None,
) -> Object:
    """Keep the two reviewed GNN baselines separate from later adoption."""
    require((aio is None) == (gnn is None), "supply both roots or neither")
    owners = data["owners_sha256"]
    previous = cross["sources"]
    for path, digest in previous["ontology"]["sha256"].items():
        require(owners[path] == digest, f"ontology review changed: {path}")
    gnn_owners = {
        GNN_PIN: GNN_PIN_SHA256,
        GNN_COPY: owners[EXPORT],
        LABELS: data["gnn"]["vocabulary_sha256"],
    }
    require(
        previous["gnn"]["sha256"][LABELS] == gnn_owners[LABELS],
        "declared GNN vocabulary changed",
    )
    # A matching comparison tree alone cannot establish the execution reader.
    pair = execution_pin()
    if execution is not None:
        errors = check_sources(ROOT, execution, pair)
        errors.extend(validate_binding(execution, gnn_owners, gnn_owners))
        require(not errors, f"execution reader: {', '.join(errors)}")
    if aio is not None and gnn is not None:
        for role, root, hashes in (("ontology", aio, owners), ("gnn", gnn, gnn_owners)):
            errors = validate_binding(root, hashes, hashes)
            require(not errors, f"{role}: {', '.join(errors)}")
        pin = json.loads(contained_file(gnn, GNN_PIN).read_bytes())
        require(
            pin["commit"] == previous["ontology"]["commit"]
            and pin["sha256"] == owners[EXPORT]
            and pin["copy"] == GNN_COPY
            and pin["path"] == EXPORT,
            "GNN pin does not identify the reviewed ontology export",
        )
    return {
        "exchange_sha256": EXCHANGE_SHA256,
        "binding_sha256": cross["binding_sha256"],
        "exchange_revision": AIO_HEAD,
        "gnn_comparison_revision": GNN_HEAD,
        "gnn_comparison_ontology": previous["ontology"]["commit"],
        "gnn_crosswalk_revision": previous["gnn"]["commit"],
        "gnn_crosswalk_w2_revision": previous["gnn_w2"]["commit"],
        "gnn_execution_revision": pair["gnn"]["commit"],
        "execution_gnn_owners_checked": (
            0 if execution is None else len(pair["gnn"]["owners"]) + len(gnn_owners)
        ),
        "external_owners_checked": 0 if aio is None else len(owners) + len(gnn_owners),
    }


def adoption(data: Object, cross: Object) -> Object:
    labels = {k: v for k, v in cross["labels"].items() if v["declared"]}
    newer = data["gnn"]["declared"]
    require(
        newer == {k: v["ontology_term_id"] for k, v in labels.items()},
        "exchange vocabulary differs from the reviewed ontology",
    )
    changes = {}
    for label, term in newer.items():
        old = labels[label]["gnn_term_id"]
        if term != old:
            changes[label] = {
                "reviewed_gnn": old,
                "comparison_gnn": term,
                "variables": [r for r in cross["annotations"] if r["label"] == label],
            }
    return {
        "declared": len(labels),
        "reviewed_resolved": sum(v["gnn_term_id"] is not None for v in labels.values()),
        "comparison_resolved": sum(t is not None for t in newer.values()),
        "changes": changes,
    }


def trace(data: Object, cross: Object, audit: Path | None) -> Object:
    by_id: dict[str, list[Object]] = defaultdict(list)
    checked = {}
    if audit is not None:
        raw = audit.read_bytes()
        errors = validate_formalism_audit_receipt(audit, ROOT)
        require(not errors, "invalid formalism audit: " + ", ".join(errors))
        require(raw == audit.read_bytes(), "formalism audit changed during replay")
        checked = {
            item["declaration"]: item
            for item in json.loads(raw)["declaration_evidence"]
        }
    symbols = set()
    for row in cross["bindings"]:
        key = row["term_id"]
        if key not in data["terms"]:
            continue
        term = data["terms"][key]
        require(
            term["status"] == "published" and term["term"] == row["term"],
            f"term identity changed: {key}",
        )
        symbol = row["symbol"]
        symbols.add(symbol)
        link = {k: row[k] for k in ("module", "symbol", "relation", "scope")}
        if audit is not None:
            evidence = checked.get(symbol)
            require(
                evidence is not None
                and evidence["formal_module"] == row["module"]
                and evidence["resolved"]
                and not evidence["uses_sorry_ax"],
                f"missing or inconsistent declaration evidence: {symbol}",
            )
            link["axioms"] = checked[symbol]["axioms"]
        by_id[key].append(link)
    return {
        "terms": len(data["terms"]),
        "mapped": len(by_id),
        "unmapped": sorted(data["terms"].keys() - by_id.keys()),
        "symbols": len(symbols),
        "relationships": sum(map(len, by_id.values())),
        "audit_sha256": None if audit is None else sha256_bytes(raw),
        "bindings": dict(sorted(by_id.items())),
    }


def replay(
    *,
    ontology_root: Path | None = None,
    gnn_root: Path | None = None,
    execution_root: Path | None = None,
    formalism_audit: Path | None = None,
    example: str | None = None,
    term_id: str | None = None,
) -> Object:
    # Check the reviewed bytes before interpreting numbers or paths in the exchange.
    raw = contained_file(ROOT, FIXTURE).read_bytes()
    require(sha256_bytes(raw) == EXCHANGE_SHA256, "unreviewed exchange bytes")
    data = json.loads(raw)
    require(
        data["schema"] == "active-inference-ontology/formal-exchange/v1",
        "unexpected schema",
    )
    require(example is None or example in data["examples"], "unknown exchange example")
    require(term_id is None or term_id in data["terms"], "unknown exchange term")
    check({})
    cross = ontology_bindings(project_root=ROOT)
    provenance = sources(data, cross, ontology_root, gnn_root, execution_root)
    vocabulary = adoption(data, cross)
    terms = trace(data, cross, formalism_audit)
    results = {name: verify_example(value) for name, value in data["examples"].items()}
    links = terms.pop("bindings")
    report = {
        "schema": "fep-formal/ontology-exchange-review/v1",
        "sources": provenance,
        "vocabulary": vocabulary,
        "term_coverage": terms,
        "examples": list(results),
        "certificates": sum(entry["certificates"] for entry in results.values()),
        "scope": "Exact finite arithmetic and reviewed correspondences. A supplied audit checks named Lean declarations. No proof of the producer or renderer is implied.",
    }
    if example is not None:
        report["example"] = {
            "name": example,
            **data["examples"][example],
            **results[example],
        }
    if term_id is not None:
        report["term"] = {
            "id": term_id,
            "name": data["terms"][term_id]["term"],
            "bindings": links.get(term_id, []),
        }
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ontology-root", type=Path)
    parser.add_argument("--gnn-root", type=Path)
    parser.add_argument("--execution-root", type=Path)
    parser.add_argument("--formalism-audit", type=Path)
    parser.add_argument("--example")
    parser.add_argument("--term-id")
    try:
        result = replay(**vars(parser.parse_args()))
    except (
        ValueError,
        OSError,
        KeyError,
        TypeError,
        ArithmeticError,
        AttributeError,
    ) as exc:
        parser.error(str(exc))
    print(json.dumps(result, allow_nan=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
