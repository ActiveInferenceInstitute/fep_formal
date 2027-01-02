"""Join reviewed ontology relations to native declarations by module and Lean name."""

from __future__ import annotations

from collections import Counter, defaultdict
from pathlib import Path

from profiles import Tag

from fep_formal.bridge.operations import PIN, ontology_bindings, read_object

OWNERS = (
    Path("specs/ontology-gnn/bindings.yaml"),
    Path("src/fep_formal/data/ontology-gnn.yaml"),
    Path("src/fep_formal/bridge/operations.py"),
    Path(PIN),
)


def linked_evidence(rows: list[Tag], root: Path) -> Tag:
    """Read the pinned bridge through the same offline API used by the CLI."""
    data = ontology_bindings(project_root=root)
    reader = read_object(root / PIN)["gnn"]["commit"]
    if data["sources"]["gnn_w2"]["commit"] != reader:
        raise ValueError("ontology bindings and W2 reader disagree")
    return join(rows, data)


def join(rows: list[Tag], data: Tag) -> Tag:
    """A label match records a reviewed link. It never promotes a model to a proof."""
    declarations = {(row["module"], row["name"]): row for row in rows}
    if len(declarations) != len(rows):
        raise ValueError("non-unique Lean declaration")
    relations = []
    seen = set()
    by_label: dict[str, list[Tag]] = defaultdict(list)
    for binding in data["bindings"]:
        key = (binding["module"], binding["symbol"])
        term = binding["term_id"]
        identity = (*key, term, binding["relation"])
        if identity in seen:
            raise ValueError(f"duplicate ontology relation {identity}")
        seen.add(identity)
        r = declarations.get(key)
        if not r or r["internal"] or r["private"] or not r["line"]:
            raise ValueError(f"missing public theorem for {identity}")
        for label in binding["gnn_resolved"]:
            entry = data["labels"].get(label, {})
            if (
                not entry.get("declared")
                or label not in binding["gnn_labels"]
                or entry.get("ontology_term_id") != term
                or entry.get("gnn_term_id") != term
            ):
                raise ValueError(f"unverified resolution of {label} for {identity}")
            by_label[label].append(
                {"module": key[0], "name": key[1], "relation": binding["relation"]}
            )
        relations.append(
            {
                **binding,
                **{
                    field: r[field]
                    for field in (
                        "source",
                        "line",
                        "choice",
                        "axioms",
                        "statement_axioms",
                        "execution",
                        "realization",
                    )
                },
            }
        )
    variables = []
    assigned = set()
    for annotation in data["annotations"]:
        slot = (annotation["model"], annotation["variable"])
        if slot in assigned:
            raise ValueError(f"ambiguous model variable {slot}")
        assigned.add(slot)
        label = annotation["label"]
        info = data["labels"][label]
        term_id = info.get("ontology_term_id")
        resolved = info.get("gnn_term_id")
        if not info["declared"]:
            state = "undeclared"
        elif term_id is None:
            state = "unresolved"
        elif resolved != term_id:
            state = "reader-mismatch"
        elif label not in by_label:
            state = "resolved-without-theorem"
        else:
            state = "linked"
        variables.append(
            {
                **annotation,
                "status": state,
                "ontology_term_id": term_id,
                "gnn_term_id": resolved,
                "theorems": by_label[label] if state == "linked" else [],
            }
        )
    return {
        "schema": "fep-formal/ontology-proof-links/v1",
        "sources": data["sources"],
        "binding_sha256": data["binding_sha256"],
        "summary": {
            "relations": len(relations),
            "terms": len({r["term_id"] for r in relations}),
            "declarations": len({(r["module"], r["symbol"]) for r in relations}),
            "variables": dict(sorted(Counter(a["status"] for a in variables).items())),
        },
        "relations": relations,
        "variables": variables,
    }
