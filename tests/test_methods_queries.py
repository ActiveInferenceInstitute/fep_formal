"""Exact queries on the genuine immutable mathematical positioning snapshot."""

from __future__ import annotations

import copy
import json
from dataclasses import replace
from pathlib import Path
from typing import Any

import pytest

from fep_formal.methods import (
    MathematicalPositioning,
    PositioningError,
    analyze_topic,
    build_mathematical_positioning,
    cross_corpus_embedding,
    inspect_family,
    inspect_theorem,
    inspect_topic,
    positioning_neighbors,
)


@pytest.fixture(scope="module")
def model() -> MathematicalPositioning:
    return build_mathematical_positioning()


def test_full_roster_and_analysis_match_canonical_rows(
    model: MathematicalPositioning,
) -> None:
    data = model.as_dict()
    declarations = data["theorem_analysis"]["declarations"]
    for name, declaration in declarations.items():
        assert inspect_theorem(model, name) == declaration
    for row in data["topics"]:
        assert inspect_topic(model, row["id"]) == row
        analysis = analyze_topic(model, row["id"])
        assert analysis["primary"] == declarations[row["primary_theorem_qualified"]]
        for role in ("supporting", "boundary"):
            names = row["reviewed_theorems_qualified"][role + "_theorems"]
            assert analysis[role] == [declarations[name] for name in names]
    assert cross_corpus_embedding(model) == data["cross_corpus_embedding"]


def test_family_order_and_exact_neighbor_cardinalities(
    model: MathematicalPositioning,
) -> None:
    data = model.as_dict()
    domains = {r["family"]: set(r["domains"]) for r in data["family_positions"]}
    for row in data["family_positions"]:
        name = row["family"]
        ids = [r["id"] for r in data["topics"] if r["family"] == name]
        assert inspect_family(model, name) == {**row, "topic_ids": ids}
        expected = []
        for family, other in domains.items():
            if family != name:
                shared, union = len(domains[name] & other), len(domains[name] | other)
                expected.append(
                    {
                        "family": family,
                        "shared_domains": shared,
                        "union_domains": union,
                        "jaccard": shared / union,
                    }
                )
        expected.sort(key=lambda r: (-r["jaccard"], r["family"]))
        for limit in (1, 3, len(domains) + 1):
            assert positioning_neighbors(model, name, limit) == expected[:limit]
        assert data["retrieval_candidates"][name] == expected[:3]


def test_results_are_deeply_detached(model: MathematicalPositioning) -> None:
    original = model.as_dict()
    topic = original["topics"][0]
    name, family = topic["id"], topic["family"]
    inspect_topic(model, name)["semantic_review"].clear()
    inspect_family(model, family)["topic_ids"].clear()
    analyze_topic(model, name)["primary"].clear()
    positioning_neighbors(model, family)[0].clear()
    cross_corpus_embedding(model)["projection"].clear()
    assert inspect_topic(model, name) == topic
    assert name in inspect_family(model, family)["topic_ids"]
    assert (
        analyze_topic(model, name)["primary"]
        == original["theorem_analysis"]["declarations"][
            topic["primary_theorem_qualified"]
        ]
    )
    assert (
        positioning_neighbors(model, family) == original["retrieval_candidates"][family]
    )
    assert cross_corpus_embedding(model) == original["cross_corpus_embedding"]
    assert model.as_dict() == original


def test_replacement_does_not_inherit_old_answers(
    model: MathematicalPositioning,
) -> None:
    data = model.as_dict()
    topic = data["topics"][0]
    name = topic["id"]
    previous = inspect_topic(model, name)
    assert inspect_topic(copy.deepcopy(model), name) == previous
    topic["title"] = "New snapshot"
    data["cross_corpus_embedding"] = None
    changed = replace(model, _json=json.dumps(data))
    assert inspect_topic(changed, name) == topic
    assert inspect_topic(model, name) == previous
    with pytest.raises(PositioningError, match="not configured"):
        cross_corpus_embedding(changed)
    assert cross_corpus_embedding(model)


def test_query_batch_decodes_at_most_one_full_document(
    model: MathematicalPositioning, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Test document reads rather than a machine-dependent wall clock budget.
    fresh = replace(model)
    original = MathematicalPositioning.as_dict
    reads = 0

    def count(snapshot: MathematicalPositioning) -> dict[str, Any]:
        nonlocal reads
        reads += 1
        return original(snapshot)

    monkeypatch.setattr(MathematicalPositioning, "as_dict", count)
    for _ in range(3):
        topic = inspect_topic(fresh, "fep-038")
        analyze_topic(fresh, topic["id"])
        inspect_family(fresh, topic["family"])
        positioning_neighbors(fresh, topic["family"])
        cross_corpus_embedding(fresh)
        with pytest.raises(PositioningError, match="unknown fully qualified theorem"):
            inspect_theorem(fresh, topic["semantic_review"]["primary_theorem"])
        with pytest.raises(PositioningError, match="positive limit"):
            positioning_neighbors(fresh, topic["family"], 0)
    assert reads <= 1


def test_exact_ontology_queries_match_all_ordered_reverse_links(
    model: MathematicalPositioning,
) -> None:
    from fep_formal.methods import inspect_ontology

    whole = inspect_ontology(model)
    labels = whole["gnn_labels"]
    selectors = set(labels) | set(whole["links"])
    for row in whole["links"].values():
        selectors.update(row["topics"])
        selectors.update(row["declarations"])
    for selector in sorted(selectors):
        selected = labels.get(selector, selector)
        links = {
            k: v
            for k, v in whole["links"].items()
            if selected in (k, *v["topics"], *v["declarations"])
        }
        result = inspect_ontology(model, selector)
        assert list(result["links"].items()) == list(links.items())
        assert result["vocabulary"] == {k: whole["vocabulary"][k] for k in links}
        assert result["gnn_labels"] == {
            k: v
            for k, v in labels.items()
            if k == selector or (selector not in labels and v in links)
        }
        assert result["declaration_count"] == len(
            {n for row in links.values() for n in row["declarations"]}
        )
        assert "experiments" not in result
        result["links"].clear()
        assert inspect_ontology(model, selector)["links"] == links
    for name, calculation in whole["experiments"]["cases"].items():
        result = inspect_ontology(model, example=name)
        assert result["calculation"] == calculation
        result["calculation"].clear()
        assert inspect_ontology(model, example=name)["calculation"] == calculation
    assert inspect_ontology(model) == whole


def test_joint_ontology_trace_counts_both_reviews_once(
    model: MathematicalPositioning,
) -> None:
    from fep_formal.bridge import ontology_bindings, ontology_trace
    from fep_formal.methods import inspect_ontology

    current = inspect_ontology(model)
    bindings = ontology_bindings()["bindings"]
    rows = ontology_trace(model)
    left = {(k, n) for k, v in current["links"].items() for n in v["declarations"]}
    right = {(row["term_id"], row["symbol"]) for row in bindings}
    assert len(left & right) == 2
    assert rows["counts"] == {"terms": 51, "symbols": 179, "pairs": 214}
    assert set(rows["terms"]) == {k for k, _ in left | right}
    assert set(rows["declarations"]) == {n for _, n in left | right}
    for k, n in left & right:
        record = rows["terms"][k]
        assert n in record["methods"]["declarations"]
        assert any(r["symbol"] == n for r in record["crosswalk"])
        assert (
            rows["declarations"][n]["statement"]
            == inspect_theorem(model, n)["statement"]
        )
    names = rows["declarations"]
    for name, row in names.items():
        assert row["module"].startswith("FepSketches.")
        assert (
            row["statement_sha256"] == inspect_theorem(model, name)["statement_sha256"]
        )
    assert len(rows["annotations"]) == 21


def test_joint_trace_exact_selection_and_distinct_label_versions(
    model: MathematicalPositioning,
) -> None:
    from fep_formal.bridge import ontology_trace

    risk = ontology_trace(model, term_id="term-risk")
    root = Path(__file__).resolve().parents[1]
    with pytest.raises(ValueError, match="positioning model or a project root"):
        ontology_trace(model, project_root=root)
    checkout = ontology_trace(project_root=root, term_id="term-risk")
    assert risk["compared_owners"] == []
    assert checkout == {**risk, "compared_owners": ["bindings"]}
    assert list(risk["terms"]) == ["term-risk"]
    assert (
        risk["terms"]["term-risk"]["methods"]["role"]
        and not risk["terms"]["term-risk"]["crosswalk"]
    )
    label = ontology_trace(model, label="LikelihoodMatrix")
    assert list(label["terms"]) == ["term-likelihood"]
    assert label["labels"]["LikelihoodMatrix"] == {
        "declared": True,
        "gnn_term_id": "term-likelihood",
        "ontology_term_id": "term-likelihood",
    }
    assert label["annotations"] == [
        {"model": "finite", "variable": "A", "label": "LikelihoodMatrix"}
    ]
    label["terms"]["term-likelihood"]["methods"].clear()
    assert ontology_trace(model, term_id="term-likelihood")["terms"]["term-likelihood"][
        "methods"
    ]
    for key, declared in [
        ("GeneralizedFreeEnergy", False),
        ("Habit", True),
        ("ContinuousObservation", False),
    ]:
        view = ontology_trace(model, label=key)
        assert view["labels"][key]["declared"] is declared
        assert not view["terms"] and not view["declarations"]
    symbol = "FEP.StateResolution.policy_regret_le"
    by_name = ontology_trace(model, symbol=symbol)
    assert list(by_name["declarations"]) == [symbol]
    assert by_name["declarations"][symbol]["module"] == "FepSketches.state_resolution"
    assert by_name["terms"]["term-policy"]["methods"]["declarations"] == [symbol]
    with pytest.raises(ValueError, match="only one"):
        ontology_trace(model, label="Habit", symbol=symbol)
    with pytest.raises(ValueError, match="unknown"):
        ontology_trace(model, symbol="policy_regret_le")
    with pytest.raises(ValueError, match="unknown"):
        ontology_trace(model, label="likelihoodmatrix")


def test_joint_trace_rejects_reassigned_labels_and_moved_symbols(
    model: MathematicalPositioning,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from fep_formal.bridge import ontology_bindings, ontology_trace, operations

    data = model.as_dict()
    labels = data["ontology"]["gnn_labels"]
    labels["LikelihoodMatrix"], labels["PriorOverHiddenStates"] = (
        labels["PriorOverHiddenStates"],
        labels["LikelihoodMatrix"],
    )
    with pytest.raises(ValueError, match="assignment mismatch"):
        ontology_trace(replace(model, _json=json.dumps(data)))
    data = model.as_dict()
    data["ontology"]["export_sha256"] = "0" * 64
    with pytest.raises(ValueError, match="incompatible"):
        ontology_trace(replace(model, _json=json.dumps(data)))
    data = model.as_dict()
    data["ontology"]["links"]["term-policy"]["label"] = "Policy selection"
    with pytest.raises(ValueError, match="conflicting term identity: term-policy"):
        ontology_trace(replace(model, _json=json.dumps(data)))
    data = model.as_dict()
    data["theorem_analysis"]["declarations"][
        "FEPComposed.PortfolioTarget.average_target"
    ]["source_owner"] = "local/portfolio_target.lean"
    with pytest.raises(ValueError, match="unrecognized formal source"):
        ontology_trace(replace(model, _json=json.dumps(data)))
    data = model.as_dict()
    data["theorem_analysis"]["declarations"][
        "FEPComposed.PortfolioTarget.average_target"
    ]["source_owner"] = "src/fep_formal/formal/active_inference.lean"
    with pytest.raises(ValueError, match="owner mismatch"):
        ontology_trace(replace(model, _json=json.dumps(data)))

    # A single theorem may have several term links but only one import owner.
    symbol = "FEP.GnnRenderStatements.statement5DiscreteMatrices_holds"
    cross = ontology_bindings()
    names = [row for row in cross["bindings"] if row["symbol"] == symbol]
    assert len(names) > 1
    names[-1]["module"] = "FepSketches.active_inference"
    monkeypatch.setattr(operations, "ontology_bindings", lambda **kwargs: cross)
    with pytest.raises(ValueError, match="conflicting Lean module"):
        ontology_trace(model, symbol=symbol)
