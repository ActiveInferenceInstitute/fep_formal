"""Independently replay the ontology's exact examples. No sibling imports."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

from fep_formal.bridge.custody import contained_file, validate_binding
from fep_formal.methods import build_mathematical_positioning
from fep_formal.methods.model import _ONTOLOGY_OWNERS as OWNERS
from fep_formal.methods.probes import _RESOLUTION_CASES as CASES
from fep_formal.methods.probes import _exact_keys as _keys
from fep_formal.methods.probes import _exact_require as require
from fep_formal.verification._jsonutil import load_strict_json
from fep_formal.verification.formalism_audit import _validated_formalism_audit

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = "specs/ontology-bridge/fixtures/formal-exchange.json"


def _read_live(root, expected):
    """Check a fixed roster of files as data. Never import a sibling checkout."""
    for name in OWNERS:
        path = contained_file(root, name)
        require(path.stat().st_size <= 8 * 1024 * 1024, f"oversized owner: {name}")
    errors = validate_binding(root, expected, OWNERS)
    require(not errors, ", ".join(errors))

    def read(name):
        raw = contained_file(root, name).read_bytes()
        require(
            hashlib.sha256(raw).hexdigest() == expected[name],
            f"changed while reading: {name}",
        )
        return load_strict_json(raw)

    return {
        key: read(key)
        for key in (
            "ontology.source.json",
            "ontology.json",
            "releases.json",
            ".github/gnn-pin.json",
            "GNN/declared-labels.json",
            "GNN/act_inf_ontology_terms.json",
        )
    }


def _check_live(root, exchange):
    """Reconstruct the v2 term join and the pinned GNN label rule from source."""
    expected = exchange["owners_sha256"]
    live = _read_live(root, expected)
    source, export = live["ontology.source.json"], live["ontology.json"]
    require(
        source["schema"] == "active-inference-ontology/source/v2"
        and export["schema"] == "active-inference-ontology/export/v2"
        and export["schemaVersion"] == "2.0",
        "unexpected ontology schema",
    )
    require(source["terms"] == export["terms"], "source/export term disagreement")
    require(
        source["release"] == export["release"] == exchange["release"], "release drift"
    )
    require(
        export["source"]
        == {
            "path": "ontology.source.json",
            "schema": source["schema"],
            "sha256": expected["ontology.source.json"],
        },
        "export source mismatch",
    )
    manifest = live["releases.json"]
    require(
        manifest["currentRelease"] == exchange["release"]["version"],
        "release manifest mismatch",
    )
    current = [r for r in manifest["releases"] if r["status"] == "current"]
    require(
        len(current) == 1 and current[0]["version"] == manifest["currentRelease"],
        "ambiguous current release",
    )
    for name in ("ontology.source.json", "ontology.json"):
        digests = [a["sha256"] for a in current[0]["artifacts"] if a["path"] == name]
        require(digests == [expected[name]], f"manifest drift: {name}")
    terms = {row["id"]: row for row in export["terms"]}
    require(
        len(terms) == len(export["terms"]) == export["counts"]["terms"],
        "duplicate term ID",
    )
    for key, row in exchange["terms"].items():
        actual = {
            k: terms[key][k] for k in ("status", "term", "definitions", "aliases")
        }
        require(row == actual, f"definition drift: {key}")
    gnn = exchange["gnn"]
    pin = live[".github/gnn-pin.json"]
    declared = live["GNN/declared-labels.json"]
    vocabulary = declared["source"]
    require(
        pin["schema"] == "gnn-importer-pin/v1"
        and pin["repository"]
        == "ActiveInferenceInstitute/Generalized_Notation_Notation"
        and isinstance(pin["tag"], str)
        and pin["tag"].strip()
        and vocabulary["path"] == "src/gnn/ontology/act_inf_ontology_terms.json",
        "GNN pin or vocabulary path",
    )
    require(
        pin["revision"] == vocabulary["commit"] == gnn["revision"], "GNN revision drift"
    )
    require(
        pin["repository"] == vocabulary["repository"]
        and pin["tag"] == vocabulary["release"],
        "GNN origin drift",
    )
    require(vocabulary["sha256"] == gnn["vocabulary_sha256"], "GNN vocabulary drift")

    def normalize(text):
        return re.sub("[^a-z0-9]", "", text.casefold())

    candidates = {}
    for key, row in terms.items():
        for spelling in (row["term"], *row["aliases"]):
            candidates.setdefault(normalize(spelling), []).append(key)
    resolved = {}
    for declaration in declared["labels"]:
        label = declaration["label"]
        require(label not in resolved, "duplicate GNN declaration")
        hits = candidates.get(normalize(label), [])
        resolved[label] = hits[0] if len(hits) == 1 else None
    bridge = live["GNN/act_inf_ontology_terms.json"]
    require(
        bridge["source"] == export["source"]
        and bridge["release"] == source["release"]
        and bridge["export"]
        == {
            "path": "ontology.json",
            "schema": export["schema"],
            "schemaVersion": export["schemaVersion"],
            "sha256": expected["ontology.json"],
        },
        "GNN export provenance",
    )
    records = {
        name: {
            "status": "resolved" if term else "unresolved",
            "id": term,
            "match": "normalized-label" if term else None,
            "ontologyTerm": terms[term]["term"] if term else None,
        }
        for name, term in resolved.items()
    }
    require(
        gnn["declared"] == resolved and bridge["declared"] == records,
        "GNN lexical drift",
    )
    count = sum(value is not None for value in resolved.values())
    require(
        bridge["counts"]
        == {
            "terms": len(terms),
            "declaredLabels": len(resolved),
            "resolvedDeclaredLabels": count,
            "unresolvedDeclaredLabels": len(resolved) - count,
        },
        "GNN count drift",
    )
    errors = validate_binding(root, expected, OWNERS)
    require(not errors, ", ".join(errors))
    return {
        "owners": len(expected),
        "terms": len(terms),
        "gnn_labels": len(resolved),
        "resolved": count,
    }


def reviewed_exchange(root=ROOT):
    """Read the exact producer artifact after checking its locally curated links."""
    path = contained_file(root, FIXTURE)
    require(path.stat().st_size <= 256 * 1024, "oversized exchange")
    raw = path.read_bytes()
    index = build_mathematical_positioning(root).as_dict()["ontology"]
    require(
        hashlib.sha256(raw).hexdigest() == index["exchange_sha256"],
        "unreviewed exchange bytes",
    )
    exchange = load_strict_json(raw)
    _keys(exchange["examples"], CASES, "examples")
    return raw, index, exchange


def _linked_evidence(index, snapshot):
    """Use the term assignment, never a topic ID or a lexical match, to join evidence."""
    terms = {
        key: {field: row[field] for field in ("role", "scope", "declarations")}
        for key, row in index["links"].items()
    }
    names = {name for row in terms.values() for name in row["declarations"]}
    require(len(names) == index["declaration_count"], "link count mismatch")
    data = snapshot.payload
    records = {
        row["declaration"]: row
        for row in data["declaration_evidence"]
        if row["declaration"] in names
    }
    require(
        names == records.keys(),
        f"declarations missing from formalism audit: {sorted(names - records.keys())}",
    )
    return {
        "receipt_sha256": snapshot.sha256,
        "bindings_sha256": index["bindings_sha256"],
        "source_sha256": data["source_sha256"],
        "lean_toolchain": data["lean_toolchain"],
        "lean_version": data["lean_version"],
        "mathlib_revision": data["mathlib_revision"],
        "axiom_policy_version": data["axiom_policy_version"],
        "declarations_resolved": data["declarations_resolved"],
        "terms": terms,
        "declarations": records,
    }


def audit(root=ROOT, ontology_root=None, *, formalism_audit=None):
    raw, index, exchange = reviewed_exchange(root)
    experiments = index["experiments"]
    results = {}
    for name, case in experiments["cases"].items():
        source = exchange["examples"][name]
        require(
            {key: case[key] for key in source} == source,
            f"packaged experiment mismatch: {name}",
        )
        results[name] = {
            "coarse_minus_fine": case["costs"]["coarse_minus_fine"],
            "information_gain": case["posterior_gain"]["mean_kl"],
        }
    live = _check_live(ontology_root, exchange) if ontology_root is not None else None
    evidence = {}
    if formalism_audit is not None:
        snapshot, errors = _validated_formalism_audit(formalism_audit, root)
        require(snapshot is not None, "; ".join(errors[:5]))
        evidence["formalism_audit"] = _linked_evidence(index, snapshot)
    require(
        contained_file(root, FIXTURE).read_bytes() == raw,
        "exchange changed while reading",
    )
    return {
        "schema": "fep-formal/ontology-replay/v1",
        "status": "ok",
        "exchange_sha256": index["exchange_sha256"],
        "release": index["release"],
        "gnn_revision": index["gnn_revision"],
        "terms": len(index["links"]),
        "declarations": index["declaration_count"],
        **evidence,
        "live_check": live,
        "examples": results,
        "verified_products": experiments["verified_products"],
        "joint_policy": experiments["joint_policy"],
        "optimum_improvement": {"ratio": "9/8", "denominator": 1},
        "scope": (
            "Exact finite calculations and validation of supplied declaration evidence. "
            "No new Lean run, semantic equivalence or execution provenance."
            if evidence
            else "Exact finite calculations and source checks only. No native build, semantic equivalence or execution provenance."
        ),
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--ontology-root",
        type=Path,
        help="also check a local ontology checkout as data",
    )
    parser.add_argument(
        "--formalism-audit",
        type=Path,
        help="validate a local declaration audit and join every linked theorem to its axiom evidence",
    )
    args = parser.parse_args(argv)
    try:
        print(
            json.dumps(
                audit(
                    ontology_root=args.ontology_root,
                    formalism_audit=args.formalism_audit,
                ),
                indent=2,
                sort_keys=True,
            )
        )
    except (ValueError, OSError, KeyError, TypeError, ArithmeticError) as exc:
        print(json.dumps({"status": "error", "message": str(exc)}), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
