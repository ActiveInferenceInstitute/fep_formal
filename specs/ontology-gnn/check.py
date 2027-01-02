"""Check the maintained crosswalk offline. External comparison is explicit."""

from __future__ import annotations

import argparse
import json
import re
from collections import defaultdict
from pathlib import Path
from typing import Any

from fep_formal.bridge import DOCUMENTS, PIN, ontology_bindings
from fep_formal.bridge.custody import contained_file, valid_commit, write_text
from fep_formal.bridge.operations import read_object
from fep_formal.catalogue.registry import BODY_MODULE_MANIFEST
from fep_formal.formal import formal_theorem_modules, topic_theorem_declarations
from fep_formal.output.fsutil import sha256_bytes

ROOT = Path(__file__).resolve().parents[2]
SOURCE = "specs/ontology-gnn/bindings.yaml"
COPY = "src/fep_formal/data/ontology-gnn.yaml"
AIO = "ActiveInferenceInstitute/Active_Inference_Ontology"
GNN = "ActiveInferenceInstitute/Generalized_Notation_Notation"
LABELS = "src/gnn/ontology/act_inf_ontology_terms.json"
GNN_PIN = "src/gnn/ontology/ontology-pin.json"
GNN_COPY = "src/gnn/ontology/active_inference_ontology_terms.json"
DECLARED = "GNN/declared-labels.json"
EXPORT = "GNN/act_inf_ontology_terms.json"
ONTOLOGY = "ontology.json"
TERMS = "ontology.source.json"
# The sealed crosswalk records two historical readers with identical labels.
# The execution reader is reviewed separately against the newer export.
CROSSWALK_W2 = "16188499178b1c6249eb16315900a8961108b850"
EXECUTION_W2 = "b7b963ea1b88d511f61fd7134e4ff38803668a2a"
ROSTERS = {
    "ontology": (AIO, {TERMS, ONTOLOGY, DECLARED, EXPORT}),
    "gnn": (GNN, {LABELS, GNN_PIN, GNN_COPY}),
    "gnn_w2": (GNN, {LABELS, GNN_PIN, GNN_COPY}),
}
Object = dict[str, Any]


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


def model_annotations(text: str) -> dict[str, str]:
    """Read only the restricted annotation section of our two emitted models."""
    headers = re.split(r"^## ActInfOntologyAnnotation[ \t]*$", text, flags=re.MULTILINE)
    require(len(headers) == 2, "missing or repeated ActInfOntologyAnnotation")
    section = re.split(r"^## ", headers[1], maxsplit=1, flags=re.MULTILINE)[0]
    result: dict[str, str] = {}
    for line in section.strip().splitlines():
        name, _, label = line.partition("=")
        if not name.isidentifier() or name in result or not label.isidentifier():
            raise ValueError(f"invalid or duplicate model annotation: {line!r}")
        result[name] = label
    require(bool(result), "empty annotation section")
    return result


def theorem_owners() -> dict[str, str]:
    owners = formal_theorem_modules(ROOT)
    shard = {
        "fep_fep"
        + topic.removeprefix("fep-"): entry.lean_projection_relative_path.removeprefix(
            "lean/"
        )
        .removesuffix(".lean")
        .replace("/", ".")
        for entry in BODY_MODULE_MANIFEST
        for topic in entry.bodies
    }
    for symbol in topic_theorem_declarations():
        require(symbol not in owners, f"ambiguous declaration: {symbol}")
        owners[symbol] = shard[symbol.split(".")[0]]
    return owners


def execution_pin() -> Object:
    pin = read_object(contained_file(ROOT, PIN))
    require(
        pin["gnn"]["commit"] == EXECUTION_W2,
        "unreviewed GNN W2 execution revision",
    )
    return pin


def check_sources(sources: Object) -> None:
    require(sources.keys() == ROSTERS.keys(), "incorrect source roster")
    for role, (repository, paths) in ROSTERS.items():
        source = sources[role]
        require(
            source.keys() == {"repository", "commit", "sha256"}
            and source["repository"] == repository
            and valid_commit(source["commit"]),
            f"invalid source identity: {role}",
        )
        owners = source["sha256"]
        require(
            owners.keys() == paths
            and all(
                re.fullmatch(r"[0-9a-f]{64}", digest) for digest in owners.values()
            ),
            f"invalid source owners: {role}",
        )
    require(
        sources["gnn_w2"]["commit"] == CROSSWALK_W2,
        "GNN W2 source mismatch",
    )
    require(
        sources["gnn"]["sha256"] == sources["gnn_w2"]["sha256"],
        "GNN vocabulary differs across revisions. Review the two resolutions separately.",
    )


def check_rows(rows: list[Object], vocabulary: Object, owners: dict[str, str]) -> None:
    """Require exact named declarations and complete label sets per bound term."""
    by_term: dict[str, list[str]] = defaultdict(list)
    for label, entry in sorted(vocabulary.items()):
        term_id = entry["ontology_term_id"]
        if term_id is not None:
            by_term[term_id].append(label)
        require(entry["gnn_term_id"] in (None, term_id), f"conflicting label: {label}")
    names: dict[str, str] = {}
    previous = ("", "")
    require(bool(rows), "empty bindings")
    for row in rows:
        require(
            row.keys()
            == {
                "module",
                "symbol",
                "relation",
                "term_id",
                "term",
                "scope",
                "gnn_labels",
                "gnn_resolved",
            },
            "incorrect binding fields",
        )
        symbol, term_id = row["symbol"], row["term_id"]
        require(
            (symbol, term_id) > previous, f"duplicate or unordered binding: {symbol}"
        )
        previous = symbol, term_id
        require(
            symbol in owners and owners[symbol] == row["module"],
            f"wrong theorem owner: {symbol}",
        )
        require(
            row["scope"].strip() != ""
            and row["relation"] in ("represents", "applies", "specializes"),
            f"invalid relationship: {symbol}",
        )
        require(
            bool(re.fullmatch(r"term-[a-z0-9-]+", term_id))
            and row["term"].strip() != ""
            and names.setdefault(term_id, row["term"]) == row["term"],
            f"invalid term: {term_id}",
        )
        labels = by_term[term_id]
        resolved = [
            label for label in labels if vocabulary[label]["gnn_term_id"] == term_id
        ]
        require(
            row["gnn_labels"] == labels and row["gnn_resolved"] == resolved,
            f"inconsistent labels: {symbol}",
        )


def load_owners(root: Path, hashes: dict[str, str]) -> Object:
    from fep_formal.bridge.certificates import _semantic_json

    result = {}
    for path, digest in hashes.items():
        data = contained_file(root, path).read_bytes()
        require(sha256_bytes(data) == digest, f"external owner has changed: {path}")
        result[path] = _semantic_json(data.decode("utf-8"))
    return result


def external_vocabulary(data: Object, roots: dict[str, Path]) -> tuple[Object, str]:
    """Reconcile export chains by exact IDs and bytes. Never run sibling code."""
    sources = data["sources"]
    aio_hashes = sources["ontology"]["sha256"]
    gnn_hashes = sources["gnn"]["sha256"]
    aio = load_owners(roots["ontology"], aio_hashes)
    gnn = load_owners(roots["gnn"], gnn_hashes)
    load_owners(roots["gnn_w2"], sources["gnn_w2"]["sha256"])
    export, copy, pin = aio[EXPORT], gnn[GNN_COPY], gnn[GNN_PIN]
    require(
        pin["repository"] == AIO
        and valid_commit(pin["commit"])
        and pin["path"] == EXPORT
        and pin["copy"] == GNN_COPY
        and pin["sha256"] == gnn_hashes[GNN_COPY]
        and pin["schema"]
        == copy["schema"]
        == export["schema"]
        == "active-inference-ontology/gnn-terms/v1"
        and pin["sourceSha256"] == copy["source"]["sha256"]
        and pin["exportSha256"] == copy["export"]["sha256"],
        "invalid GNN ontology pin",
    )
    require(
        export["source"]["sha256"]
        == aio[ONTOLOGY]["source"]["sha256"]
        == aio_hashes[TERMS]
        and export["export"]["sha256"] == aio_hashes[ONTOLOGY]
        and aio[TERMS]["terms"] == aio[ONTOLOGY]["terms"],
        "inconsistent ontology exports",
    )
    terms = {term["id"]: term["term"] for term in aio[TERMS]["terms"]}
    require(
        len(terms) == len(aio[TERMS]["terms"])
        and {item["id"]: name for name, item in export["terms"].items()} == terms,
        "inconsistent term identities",
    )
    for row in data["bindings"]:
        require(
            terms.get(row["term_id"]) == row["term"], f"unknown term: {row['term_id']}"
        )
    declared = aio[DECLARED]
    uris = {x["label"]: x["declaredUri"] for x in declared["labels"]}
    require(
        declared["source"]["sha256"] == gnn_hashes[LABELS]
        and len(uris) == len(declared["labels"])
        and uris == {key: item["uri"] for key, item in gnn[LABELS].items()}
        and uris.keys() == export["declared"].keys() == copy["declared"].keys(),
        "GNN declaration drift",
    )
    return {
        label: {
            "ontology_term_id": resolution(export, label),
            "gnn_term_id": resolution(copy, label),
        }
        for label in sorted(uris)
    }, pin["commit"]


def resolution(export: Object, label: str) -> str | None:
    item = export["declared"][label]
    term_id: str | None = item["id"]
    if term_id is None:
        require(
            item["status"] == "unresolved" and item["ontologyTerm"] is None,
            f"invalid unresolved label: {label}",
        )
    else:
        require(
            item["status"] == "resolved"
            and export["terms"][item["ontologyTerm"]]["id"] == term_id,
            f"invalid resolved label: {label}",
        )
    return term_id


def check(roots: dict[str, Path], *, write: bool = False) -> Object:
    require(
        not roots or roots.keys() == ROSTERS.keys(),
        "supply all three external roots together",
    )
    require(not write or bool(roots), "--write requires all three external roots")
    source = contained_file(ROOT, SOURCE)
    data = read_object(source)
    require(
        data["schema"] == "fep-formal/ontology-gnn/v1"
        and {"schema", "sources", "bindings"}
        <= data.keys()
        <= {
            "schema",
            "sources",
            "bindings",
            "vocabulary",
            "models",
            "gnn_ontology_commit",
        },
        "unknown binding schema",
    )
    check_sources(data["sources"])
    execution = execution_pin()
    models = {
        name: model_annotations(contained_file(ROOT, path).read_text(encoding="utf-8"))
        for name, path in DOCUMENTS.items()
    }
    if roots:
        vocabulary, commit = external_vocabulary(data, roots)
    else:
        vocabulary, commit = data["vocabulary"], data["gnn_ontology_commit"]
    require(valid_commit(commit), "invalid GNN ontology source")
    check_rows(data["bindings"], vocabulary, theorem_owners())
    data.update(vocabulary=vocabulary, models=models, gnn_ontology_commit=commit)
    text = json.dumps(data, ensure_ascii=False, allow_nan=False, indent=2) + "\n"
    if write:
        write_text(source, text)
        write_text(ROOT / COPY, text)
    else:
        require(
            source.read_bytes() == text.encode(),
            "stale vocabulary, model annotations or formatting",
        )
        require(
            contained_file(ROOT, COPY).read_bytes() == text.encode(),
            "stale packaged ontology bindings",
        )
        ontology_bindings(project_root=ROOT)
    return {
        "sha256": sha256_bytes(text.encode()),
        "bindings": len(data["bindings"]),
        "labels": len(vocabulary),
        "variables": {name: len(values) for name, values in models.items()},
        "external_owners_checked": sorted(roots),
        "gnn_crosswalk_w2_revision": data["sources"]["gnn_w2"]["commit"],
        "gnn_execution_revision": execution["gnn"]["commit"],
        "written": write,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ontology-root", type=Path)
    parser.add_argument("--gnn-root", type=Path)
    parser.add_argument("--w2-root", type=Path)
    parser.add_argument(
        "--write",
        action="store_true",
        help="rebuild derived fields and package copy after review",
    )
    args = parser.parse_args()
    roots = {
        role: root
        for role, root in (
            ("ontology", args.ontology_root),
            ("gnn", args.gnn_root),
            ("gnn_w2", args.w2_root),
        )
        if root is not None
    }
    try:
        result = check(roots, write=args.write)
    except (OSError, KeyError, ValueError, TypeError, AttributeError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, allow_nan=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
