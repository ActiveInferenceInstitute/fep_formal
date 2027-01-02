"""Independently replay the ontology's exact examples. No sibling imports."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

from fep_formal.bridge.custody import binding_digest, contained_file
from fep_formal.bridge.operations import PIN, check_sources, owner_roster
from fep_formal.catalogue.generation import (
    fep_all_projection_drift,
    fep_all_projection_path,
)
from fep_formal.formal import formal_projection_pairs, formal_resource_manifest_drift
from fep_formal.methods import build_mathematical_positioning
from fep_formal.methods.model import _ONTOLOGY_OWNERS as OWNERS
from fep_formal.methods.model import _input_paths, _source_paths
from fep_formal.methods.probes import _RESOLUTION_CASES as CASES
from fep_formal.methods.probes import _exact_keys as _keys
from fep_formal.methods.probes import _exact_require as require
from fep_formal.verification._jsonutil import load_strict_json
from fep_formal.verification.formalism_audit import (
    _source_digest,
    _validated_formalism_audit,
)

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = "specs/ontology-bridge/fixtures/formal-exchange.json"


# These two GNN revisions have identical bytes for the six W2 owners and
# the three ontology files below. Review all nine before adding a revision.
_READER_REVISIONS = (
    "16188499178b1c6249eb16315900a8961108b850",
    "48914bc491a04dc345b9767a2fa93999a85e2614",
)
_READER_OWNERS_SHA256 = (
    "e22020cb94cc29b5bc96802ef14ee66abcd9318f76006ddde1f88163a83444f8"
)
_READER_PIN = "src/gnn/ontology/ontology-pin.json"
_READER_PIN_SHA256 = "9d2cae67664fb30a96f3ac7b36dd9ebb6be6ec6aab924fdeebc6ea25cc916cc9"
# This reader already bundles the exact exchange projection. Keep its two
# independent digests paired with its revision, separate from the older copies.
_CURRENT_READER_REVISION = "b7b963ea1b88d511f61fd7134e4ff38803668a2a"
_CURRENT_READER_OWNERS_SHA256 = (
    "a8c42279c460c3a34d2e7399a483ecb888ecf6663e050c46d8239a9bd45d6e12"
)
_CURRENT_READER_PIN_SHA256 = (
    "44fe1db75850b821a63c1e6e76189410f994f4b0b1e651dc3d2118f1af62db06"
)
_BUNDLED = "src/gnn/ontology/active_inference_ontology_terms.json"
_VOCABULARY = "src/gnn/ontology/act_inf_ontology_terms.json"
_BRIDGE = "GNN/act_inf_ontology_terms.json"
_MAX_OWNER = 8 * 1024 * 1024


class _Bindings:
    """Keep the identities each validator accepted until the last join.

    For P distinct paths containing B bytes the final streaming pass takes
    O(B + P) time and O(P) saved digests. Reads are sequential. Edits after
    a path's final read or changes undone between observations can go unseen.
    """

    def __init__(self):
        self.owners = {}
        self.rosters = {}

    def bind(self, root, expected):
        for name, digest in expected.items():
            require(
                self.owners.setdefault((root, name), digest) == digest,
                f"conflicting owner identities: {name}",
            )

    def bind_projections(self, root):
        # The native digest includes the family shards. Its remaining Lean
        # projections are byte copies of the validated methods sources, plus
        # one generated import aggregate checked as text by the producer.
        expected = {
            target.relative_to(root).as_posix(): self.owners[
                root, source.relative_to(root).as_posix()
            ]
            for source, target in formal_projection_pairs(root)
        }
        aggregate = fep_all_projection_path(root).relative_to(root).as_posix()
        expected[aggregate] = hashlib.sha256(
            _bounded_bytes(root, aggregate)
        ).hexdigest()
        self.bind(root, expected)

    def check(self):
        for (root, party), names in self.rosters.items():
            require(
                set(owner_roster(root, party)) == names,
                f"{party} owner roster changed during replay",
            )
        for (root, name), digest in self.owners.items():
            with contained_file(root, name).open("rb") as stream:
                actual = hashlib.file_digest(stream, "sha256").hexdigest()
            require(actual == digest, f"owner changed during replay: {name}")


def _bounded_bytes(root, name, limit=_MAX_OWNER):
    with contained_file(root, name).open("rb") as stream:
        raw = stream.read(limit + 1)
    require(len(raw) <= limit, f"oversized owner: {name}")
    return raw


def _read_owner(root, name, digest):
    raw = _bounded_bytes(root, name)
    require(hashlib.sha256(raw).hexdigest() == digest, f"changed owner: {name}")
    return raw


def _read_json_owner(root, name, digest):
    """Parse exactly the bounded bytes whose digest we checked."""
    data = load_strict_json(_read_owner(root, name, digest))
    require(isinstance(data, dict), f"expected JSON object: {name}")
    return data


# Only these label aliases distinguish the two canonical source documents.
_ALIASES = {
    "LikelihoodMatrix": ("term-likelihood", "Likelihood Matrix"),
    "PriorOverHiddenStates": ("term-prior", "Prior over Hidden States"),
}


def _check_alias_history(live, pin):
    """Recover both historical SHA-256 values without fetching or writing a file."""

    def canonical_digest(document):
        text = json.dumps(document, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
        return hashlib.sha256(text.encode("utf-8")).hexdigest()

    source = live["ontology.source.json"]
    export = live["ontology.json"]
    pending = dict(_ALIASES.values())
    rows = []
    for term in source["terms"]:
        alias = pending.pop(term["id"], None)
        if alias is not None:
            aliases = term["aliases"].copy()
            require(aliases.count(alias) == 1, f"missing or repeated alias: {alias}")
            aliases.remove(alias)
            term = {**term, "aliases": aliases}
        rows.append(term)
    require(not pending, "missing terms for reviewed aliases")
    source_digest = canonical_digest({**source, "terms": rows})
    require(
        source_digest == pin["sourceSha256"],
        "bundled source differs beyond the reviewed aliases",
    )
    export_digest = canonical_digest(
        {
            **export,
            "terms": rows,
            "source": {**export["source"], "sha256": source_digest},
        }
    )
    require(
        export_digest == pin["exportSha256"],
        "bundled export differs beyond the reviewed aliases",
    )
    return {"ontology.source.json": source_digest, "ontology.json": export_digest}


def _compare_copy(current, bundled, pin, *, historical):
    """Check the entire v5 table, including unresolved labels and per-term text."""
    require(
        pin["repository"] == "ActiveInferenceInstitute/Active_Inference_Ontology"
        and pin["release"] == current["release"]["version"]
        and pin["path"] == _BRIDGE
        and pin["copy"] == _BUNDLED
        and pin["schema"]
        == current["schema"]
        == "active-inference-ontology/gnn-terms/v1",
        "unexpected bundled ontology origin",
    )
    # Only historical readers predate the two aliases. Check the assignments
    # in both profiles since equal totals could hide a reassignment.
    additions = {}
    declared = current["declared"].copy()
    for label, (target, _) in _ALIASES.items():
        require(declared[label]["id"] == target, f"unexpected resolution: {label}")
        if not historical:
            continue
        additions[label] = target
        declared[label] = {
            "id": None,
            "match": None,
            "ontologyTerm": None,
            "status": "unresolved",
        }
    counts = current["counts"].copy()
    counts["resolvedDeclaredLabels"] -= len(additions)
    counts["unresolvedDeclaredLabels"] += len(additions)
    expected = {
        **current,
        "source": {**current["source"], "sha256": pin["sourceSha256"]},
        "export": {**current["export"], "sha256": pin["exportSha256"]},
        "counts": counts,
        "declared": declared,
    }
    require(bundled == expected, "unexpected difference in GNN's bundled ontology")
    return {
        "bundled_ontology_commit": pin["commit"],
        "bundled_sha256": pin["sha256"],
        "identical_terms": len(current["terms"]),
        "bundled_resolved": counts["resolvedDeclaredLabels"],
        "current_resolved": current["counts"]["resolvedDeclaredLabels"],
        "resolved_only_in_current": additions,
    }


def _check_reader(fep, gnn, live, exchange, bindings):
    """Compare the exact W2 reader's bundled copy with the live ontology export."""
    raw_pin = _bounded_bytes(fep, PIN)
    pair = load_strict_json(raw_pin)
    require(
        isinstance(pair, dict) and type(pair.get("schema_version")) is int,
        "invalid W2 source pin",
    )
    for name in owner_roster(gnn, "gnn"):
        require(
            contained_file(gnn, name).stat().st_size <= _MAX_OWNER,
            f"oversized owner: {name}",
        )
    errors = check_sources(fep, gnn, pair)
    require(not errors, ", ".join(errors))
    pin_digest = hashlib.sha256(raw_pin).hexdigest()
    bindings.bind(fep, {PIN: pin_digest})
    for root, party in ((fep, "fep_lean"), (gnn, "gnn")):
        roster = pair[party]["owners"]
        bindings.bind(root, roster)
        bindings.rosters[root, party] = set(roster)
    # W2 alone could be recomputed alongside a replacement reader.
    revision = pair["gnn"]["commit"]
    historical = revision in _READER_REVISIONS
    if historical:
        expected_owners = _READER_OWNERS_SHA256
        expected_pin = _READER_PIN_SHA256
    else:
        require(revision == _CURRENT_READER_REVISION, "unreviewed GNN reader revision")
        expected_owners = _CURRENT_READER_OWNERS_SHA256
        expected_pin = _CURRENT_READER_PIN_SHA256
    require(
        binding_digest(pair["gnn"]["owners"]) == expected_owners,
        "unreviewed GNN reader owners",
    )
    pin = _read_json_owner(gnn, _READER_PIN, expected_pin)
    if not historical:
        digests = exchange["owners_sha256"]
        require(
            pin["sha256"] == digests[_BRIDGE]
            and pin["sourceSha256"] == digests["ontology.source.json"]
            and pin["exportSha256"] == digests["ontology.json"],
            "current reader differs from the ontology exchange",
        )
    owners = {
        _READER_PIN: expected_pin,
        _BUNDLED: pin["sha256"],
        _VOCABULARY: exchange["gnn"]["vocabulary_sha256"],
    }
    vocabulary = _read_json_owner(gnn, _VOCABULARY, owners[_VOCABULARY])
    labels = live["GNN/declared-labels.json"]["labels"]
    require(
        {name: row["uri"] for name, row in vocabulary.items()}
        == {row["label"]: row["declaredUri"] for row in labels},
        "GNN label or declared URI drift",
    )
    bundled = _read_json_owner(gnn, _BUNDLED, owners[_BUNDLED])
    bindings.bind(gnn, owners)
    comparison = _compare_copy(live[_BRIDGE], bundled, pin, historical=historical)
    prior = _check_alias_history(live, pin) if historical else {}
    return {
        "reader_revision": revision,
        "source_pin_sha256": pin_digest,
        "reader_owners": len(pair["gnn"]["owners"]),
        "ontology_owners_sha256": owners,
        "current_sha256": exchange["owners_sha256"][_BRIDGE],
        "reconstructed_sha256": prior,
        **comparison,
    }


def _read_live(root, expected):
    """Check a fixed roster of files as data. Never import a sibling checkout."""
    _keys(expected, OWNERS, "ontology owner roster")
    live = {}
    for name in OWNERS:
        if name in (
            "ontology.source.json",
            "ontology.json",
            "releases.json",
            ".github/gnn-pin.json",
            "GNN/declared-labels.json",
            _BRIDGE,
        ):
            live[name] = _read_json_owner(root, name, expected[name])
        else:
            _read_owner(root, name, expected[name])
    return live


def _check_terms(live, exchange):
    """Reconstruct the v2 term join and bind it to the release manifest."""
    expected = exchange["owners_sha256"]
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
    return terms


def _check_labels(live, exchange, terms):
    """Recompute the current GNN projection from every source term and alias."""
    expected = exchange["owners_sha256"]
    source, export = live["ontology.source.json"], live["ontology.json"]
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
        and vocabulary["path"] == _VOCABULARY,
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
        require(isinstance(text, str), "invalid GNN spelling")
        return re.sub("[^a-z0-9]", "", text.casefold())

    candidates = {}
    for key, row in terms.items():
        require(isinstance(row["aliases"], list), f"invalid aliases: {key}")
        for spelling in (row["term"], *row["aliases"]):
            candidates.setdefault(normalize(spelling), []).append(key)
    resolved = {}
    for declaration in declared["labels"]:
        label = declaration["label"]
        require(label not in resolved, "duplicate GNN declaration")
        hits = candidates.get(normalize(label), [])
        if len(hits) == 1:
            # A lexical match can lie outside the reviewed theorem selection.
            require(
                terms[hits[0]].get("status") == "published",
                f"unpublished GNN target: {label} -> {hits[0]}",
            )
        resolved[label] = hits[0] if len(hits) == 1 else None
    bridge = live[_BRIDGE]
    projected = {
        row["term"]: {
            "id": key,
            "status": row["status"],
            "description": row["definitions"]["primary"],
            "tag": row["tag"],
        }
        for key, row in terms.items()
    }
    require(
        bridge["schema"] == "active-inference-ontology/gnn-terms/v1"
        and len(projected) == len(terms)
        and bridge["terms"] == projected,
        "GNN term projection drift",
    )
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
    return {"gnn_labels": len(resolved), "resolved": count}


def _check_live(root, exchange, *, fep_root=ROOT, gnn_root=None, bindings=None):
    """Recheck after the local join, or defer to the enclosing replay's check."""
    retained = bindings if bindings is not None else _Bindings()
    expected = exchange["owners_sha256"]
    live = _read_live(root, expected)
    retained.bind(root, expected)
    terms = _check_terms(live, exchange)
    result = {
        "owners": len(expected),
        "terms": len(terms),
        **_check_labels(live, exchange, terms),
    }
    if gnn_root is not None:
        result["reader"] = _check_reader(fep_root, gnn_root, live, exchange, retained)
    if bindings is None:
        retained.check()
    return result


def reviewed_exchange(root=ROOT):
    """Read the exact producer artifact after checking its locally curated links."""
    return _reviewed_exchange(root, None)


def _reviewed_exchange(root, bindings):
    raw = _bounded_bytes(root, FIXTURE, 256 * 1024)
    model = build_mathematical_positioning(root).as_dict()
    index = model["ontology"]
    sources = model["source_sha256"]
    require(
        hashlib.sha256(raw).hexdigest()
        == index["exchange_sha256"]
        == sources["inputs/formal-exchange.json"],
        "unreviewed exchange bytes",
    )
    if bindings is not None:
        # Retain the model's own validated hashes. A fresh read here could
        # bind different proofs or links under the same declaration names.
        paths = _source_paths(root, _input_paths(root))
        _keys(sources, paths, "positioning sources")
        bindings.bind(
            root,
            {
                path.relative_to(root).as_posix(): sources[key]
                for key, path in paths.items()
            },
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


def audit(root=ROOT, ontology_root=None, *, formalism_audit=None, gnn_root=None):
    """Join one positioning model to optional source and receipt evidence.

    A supplied audit adds two linear passes over its source bytes around
    the producer's own validation, plus checks of generated file rosters.
    """
    require(
        gnn_root is None or ontology_root is not None,
        "--gnn-root requires --ontology-root",
    )
    bindings = _Bindings()
    audit_source = _source_digest(root) if formalism_audit is not None else None
    _, index, exchange = _reviewed_exchange(root, bindings)
    if formalism_audit is not None:
        bindings.bind_projections(root)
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
    live = (
        _check_live(
            ontology_root,
            exchange,
            fep_root=root,
            gnn_root=gnn_root,
            bindings=bindings,
        )
        if ontology_root is not None
        else None
    )
    evidence = {}
    if formalism_audit is not None:
        snapshot, errors = _validated_formalism_audit(formalism_audit, root)
        require(snapshot is not None, "; ".join(errors[:5]))
        # Compare the receipt itself even if the old tree has been restored
        # by the time we check the paths. Never reopen the validated receipt.
        require(
            snapshot.payload["source_sha256"] == audit_source,
            "formalism sources changed during replay",
        )
        evidence["formalism_audit"] = _linked_evidence(index, snapshot)
        # A fixed roster of hashes alone would miss newly added files.
        require(
            _source_digest(root) == audit_source
            and not fep_all_projection_drift(root)
            and not formal_resource_manifest_drift(root),
            "formalism sources or projections changed during replay",
        )
    bindings.check()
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
        "--gnn-root",
        type=Path,
        help="compare the W2 reader's bundled copy with --ontology-root",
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
                    gnn_root=args.gnn_root,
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
