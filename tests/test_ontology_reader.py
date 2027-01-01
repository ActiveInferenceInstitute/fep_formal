"""Three local roots, with a tiny paired ontology and real content hashes."""

from __future__ import annotations

import copy
import hashlib
import json
from importlib import import_module
from pathlib import Path

import pytest

from fep_formal.bridge.custody import binding_digest, fingerprint

replay = import_module("specs.ontology-bridge.replay")
ROOT = Path(__file__).resolve().parents[1]


def _bytes(value):
    return (
        json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n"
    ).encode()


def _digest(value):
    return hashlib.sha256(_bytes(value)).hexdigest()


def _write(root, name, value):
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(_bytes(value))


def _documents(terms, resolutions):
    """Construct an independent source, export and label table for one epoch."""
    release = {"version": "v5"}
    source = {
        "schema": "active-inference-ontology/source/v2",
        "release": release,
        "terms": terms,
    }
    export = {
        **source,
        "schema": "active-inference-ontology/export/v2",
        "schemaVersion": "2.0",
        "source": {
            "path": "ontology.source.json",
            "schema": source["schema"],
            "sha256": _digest(source),
        },
        "counts": {"terms": len(terms)},
    }
    by_id = {row["id"]: row for row in terms}
    matches = sum(target is not None for target in resolutions.values())
    bridge = {
        "schema": "active-inference-ontology/gnn-terms/v1",
        "release": release,
        "source": export["source"],
        "export": {
            "path": "ontology.json",
            "schema": export["schema"],
            "schemaVersion": "2.0",
            "sha256": _digest(export),
        },
        "counts": {
            "terms": len(terms),
            "declaredLabels": len(resolutions),
            "resolvedDeclaredLabels": matches,
            "unresolvedDeclaredLabels": len(resolutions) - matches,
        },
        "terms": {
            row["term"]: {
                "id": row["id"],
                "status": "published",
                "tag": None,
                "description": row["definitions"]["primary"],
            }
            for row in terms
        },
        "declared": {
            label: {
                "id": target,
                "status": "resolved" if target else "unresolved",
                "ontologyTerm": by_id[target]["term"] if target else None,
                "match": "normalized-label" if target else None,
            }
            for label, target in resolutions.items()
        },
    }
    return source, export, bridge


@pytest.fixture
def roots(tmp_path, monkeypatch):
    fep, ontology, gnn = (tmp_path / name for name in ("fep", "ontology", "gnn"))
    origins = {"schema_version": 1}
    for name, root in [("fep_lean", fep), ("gnn", gnn)]:
        roster = replay.owner_roster(root, name)
        for path in roster:
            _write(root, path, {"owner": path})
        origins[name] = {
            "commit": replay._READER_REVISIONS[0] if name == "gnn" else "f" * 40,
            "owners": fingerprint(root, roster),
        }
    _write(fep, replay.PIN, origins)

    prior = [
        {
            "term": title,
            "id": "term-" + title.lower(),
            "aliases": aliases,
            "status": "published",
            "tag": None,
            "definitions": {"primary": "π" + title},
        }
        for title, aliases in [
            ("Prior", []),
            ("Likelihood", ["Likelihood Mapping"]),
            ("Action", []),
        ]
    ]
    older = {
        "Action": "term-action",
        "LikelihoodMapping": "term-likelihood",
        "Prior": "term-prior",
        "LikelihoodMatrix": None,
        "PriorOverHiddenStates": None,
        "ExpectedFreeEnergyPerPolicy": None,
    }
    before, previous, bundled = _documents(prior, older)
    pin = {
        "repository": "ActiveInferenceInstitute/Active_Inference_Ontology",
        "commit": "a" * 40,
        "release": "v5",
        "schema": bundled["schema"],
        "path": "GNN/act_inf_ontology_terms.json",
        "copy": replay._BUNDLED,
        "sourceSha256": _digest(before),
        "exportSha256": _digest(previous),
        "sha256": _digest(bundled),
    }
    _write(gnn, replay._READER_PIN, pin)
    _write(gnn, replay._BUNDLED, bundled)
    # The synthetic owners and bundled ontology use their own reviewed bytes.
    monkeypatch.setattr(
        replay, "_READER_OWNERS_SHA256", binding_digest(origins["gnn"]["owners"])
    )
    monkeypatch.setattr(replay, "_READER_PIN_SHA256", _digest(pin))
    vocabulary = {label: {"uri": "local:" + label} for label in older}
    _write(gnn, replay._VOCABULARY, vocabulary)

    terms = copy.deepcopy(prior)
    terms[0]["aliases"].append("Prior over Hidden States")
    terms[1]["aliases"].append("Likelihood Matrix")
    resolved = {
        **older,
        "LikelihoodMatrix": "term-likelihood",
        "PriorOverHiddenStates": "term-prior",
    }
    source, export, current = _documents(terms, resolved)
    repo = "ActiveInferenceInstitute/Generalized_Notation_Notation"
    documents = {
        "ontology.source.json": source,
        "ontology.json": export,
        "releases.json": {
            "currentRelease": "v5",
            "releases": [
                {
                    "status": "current",
                    "version": "v5",
                    "artifacts": [export["source"], current["export"]],
                }
            ],
        },
        replay._BRIDGE: current,
        ".github/gnn-pin.json": {
            "schema": "gnn-importer-pin/v1",
            "repository": repo,
            "revision": "c" * 40,
            "tag": "v6",
        },
        "GNN/declared-labels.json": {
            "source": {
                "repository": repo,
                "path": replay._VOCABULARY,
                "sha256": _digest(vocabulary),
                "commit": "c" * 40,
                "release": "v6",
            },
            "labels": [
                {"label": name, "declaredUri": data["uri"]}
                for name, data in vocabulary.items()
            ],
        },
    }
    for path in replay.OWNERS:
        _write(ontology, path, documents.get(path, {"owner": path}))
    exchange = {
        "release": source["release"],
        "terms": {
            row["id"]: {
                key: row[key] for key in ("status", "term", "definitions", "aliases")
            }
            for row in terms
        },
        "gnn": {
            "revision": "c" * 40,
            "declared": resolved,
            "vocabulary_sha256": _digest(vocabulary),
        },
        "owners_sha256": fingerprint(ontology, replay.OWNERS),
    }
    return fep, ontology, gnn, exchange


@pytest.fixture
def current_roots(roots, monkeypatch):
    """A separate W2 owner group whose reader already carries both aliases."""
    fep, ontology, gnn, exchange = roots
    pair = json.loads((fep / replay.PIN).read_bytes())
    _write(gnn, "src/gnn/main.py", {"reader": "current"})
    pair["gnn"]["commit"] = replay._CURRENT_READER_REVISION
    pair["gnn"]["owners"] = fingerprint(gnn, replay.owner_roster(gnn, "gnn"))
    _write(fep, replay.PIN, pair)
    pin = json.loads((gnn / replay._READER_PIN).read_bytes())
    digests = exchange["owners_sha256"]
    pin.update(
        commit="b" * 40,
        sourceSha256=digests["ontology.source.json"],
        exportSha256=digests["ontology.json"],
        sha256=digests[replay._BRIDGE],
    )
    _write(gnn, replay._READER_PIN, pin)
    (gnn / replay._BUNDLED).write_bytes((ontology / replay._BRIDGE).read_bytes())
    monkeypatch.setattr(
        replay, "_CURRENT_READER_OWNERS_SHA256", binding_digest(pair["gnn"]["owners"])
    )
    monkeypatch.setattr(replay, "_CURRENT_READER_PIN_SHA256", _digest(pin))
    return roots


def _join(roots):
    fep, ontology, gnn, exchange = roots
    return replay._check_live(ontology, exchange, fep_root=fep, gnn_root=gnn)


@pytest.mark.parametrize("revision", replay._READER_REVISIONS)
def test_three_root_replay_checks_actual_owner_files(roots, revision):
    fep, ontology, gnn, exchange = roots
    pair = json.loads((fep / replay.PIN).read_bytes())
    pair["gnn"]["commit"] = revision
    _write(fep, replay.PIN, pair)
    unchanged = copy.deepcopy(exchange)
    assert "reader" not in replay._check_live(ontology, exchange, fep_root=fep)
    reader = _join(roots)["reader"]
    pin = json.loads((gnn / replay._READER_PIN).read_bytes())
    assert reader["reader_revision"] == revision
    assert (
        reader["source_pin_sha256"]
        == hashlib.sha256((fep / replay.PIN).read_bytes()).hexdigest()
    )
    assert reader["identical_terms"] == reader["bundled_resolved"] == 3
    assert reader["current_resolved"] == 5
    assert reader["resolved_only_in_current"] == {
        "LikelihoodMatrix": "term-likelihood",
        "PriorOverHiddenStates": "term-prior",
    }
    assert reader["reconstructed_sha256"] == {
        "ontology.source.json": pin["sourceSha256"],
        "ontology.json": pin["exportSha256"],
    }
    assert exchange == unchanged


def test_current_reader_matches_the_exchange_without_reconstruction(current_roots):
    reader = _join(current_roots)["reader"]
    assert reader["reader_revision"] == replay._CURRENT_READER_REVISION
    assert reader["bundled_sha256"] == reader["current_sha256"]
    assert reader["bundled_resolved"] == reader["current_resolved"] == 5
    assert reader["identical_terms"] == 3
    assert reader["resolved_only_in_current"] == reader["reconstructed_sha256"] == {}


@pytest.mark.parametrize("key", ["sha256", "sourceSha256", "exportSha256"])
def test_current_reader_requires_exchange_bytes_even_with_reviewed_pin(
    current_roots, monkeypatch, key
):
    gnn = current_roots[2]
    pin = json.loads((gnn / replay._READER_PIN).read_bytes())
    if key == "sha256":
        # Equal JSON and resolution counts still cannot substitute for owner bytes.
        bundled = gnn / replay._BUNDLED
        bundled.write_bytes(bundled.read_bytes() + b" ")
        pin[key] = hashlib.sha256(bundled.read_bytes()).hexdigest()
    else:
        pin[key] = "d" * 64
    _write(gnn, replay._READER_PIN, pin)
    monkeypatch.setattr(replay, "_CURRENT_READER_PIN_SHA256", _digest(pin))
    with pytest.raises(ValueError, match="differs from the ontology exchange"):
        _join(current_roots)


def test_current_reader_cannot_be_relabelled_as_historical(current_roots):
    fep, _, gnn, _ = current_roots
    pair = json.loads((fep / replay.PIN).read_bytes())
    pair["gnn"]["commit"] = replay._READER_REVISIONS[0]
    _write(fep, replay.PIN, pair)
    assert not replay.check_sources(fep, gnn, pair)
    with pytest.raises(ValueError, match="unreviewed GNN reader owners"):
        _join(current_roots)


@pytest.mark.parametrize(
    "name", [replay._BUNDLED, replay._READER_PIN, replay._VOCABULARY, "src/gnn/main.py"]
)
def test_reader_rejects_unreviewed_bytes(roots, name):
    path = roots[2] / name
    path.write_bytes(path.read_bytes() + b" ")
    with pytest.raises(ValueError, match="changed"):
        _join(roots)


def test_reader_rejects_unknown_revision_even_with_unchanged_owners(roots):
    fep, _, gnn, _ = roots
    pair = json.loads((fep / replay.PIN).read_bytes())
    pair["gnn"]["commit"] = "d" * 40
    _write(fep, replay.PIN, pair)
    assert not replay.check_sources(fep, gnn, pair)
    with pytest.raises(ValueError, match="unreviewed GNN reader revision"):
        _join(roots)


@pytest.mark.parametrize("revision", replay._READER_REVISIONS)
def test_reader_rejects_a_changed_owner_even_if_w2_is_updated(roots, revision):
    fep, _, gnn, _ = roots
    pair = json.loads((fep / replay.PIN).read_bytes())
    name = "src/gnn/main.py"
    replacement = {"owner": name, "changed": True}
    _write(gnn, name, replacement)
    pair["gnn"]["commit"] = revision
    pair["gnn"]["owners"][name] = _digest(replacement)
    _write(fep, replay.PIN, pair)
    assert not replay.check_sources(fep, gnn, pair)
    with pytest.raises(ValueError, match="unreviewed GNN reader owners"):
        _join(roots)


def test_reader_refuses_a_placeholder_uri_change_even_with_an_updated_digest(roots):
    _, ontology, _, exchange = roots
    name = "GNN/declared-labels.json"
    labels = json.loads((ontology / name).read_bytes())
    labels["labels"][0]["declaredUri"] = "other"
    _write(ontology, name, labels)
    exchange["owners_sha256"][name] = _digest(labels)
    with pytest.raises(ValueError, match="declared URI drift"):
        _join(roots)


@pytest.mark.parametrize(
    "name, reason",
    [("ontology.source.json", "bundled source"), ("ontology.json", "bundled export")],
)
def test_alias_history_refuses_changes_outside_the_projected_fields(
    roots, name, reason
):
    _, ontology, gnn, exchange = roots
    live = replay._read_live(ontology, exchange["owners_sha256"])
    pin = json.loads((gnn / replay._READER_PIN).read_bytes())
    live[name]["unrelated_field"] = "additional change"
    with pytest.raises(ValueError, match=reason):
        replay._check_alias_history(live, pin)


def test_reader_review_matches_w2_and_extends_its_roster():
    pair = json.loads((ROOT / replay.PIN).read_bytes())
    assert pair["gnn"]["commit"] == replay._CURRENT_READER_REVISION
    assert replay._CURRENT_READER_REVISION not in replay._READER_REVISIONS
    assert len(set(replay._READER_REVISIONS)) == 2
    owners = pair["gnn"]["owners"]
    assert len(owners) == 6
    assert binding_digest(owners) == replay._CURRENT_READER_OWNERS_SHA256
    assert replay._CURRENT_READER_OWNERS_SHA256 != replay._READER_OWNERS_SHA256
    assert replay._CURRENT_READER_PIN_SHA256 != replay._READER_PIN_SHA256
    assert {replay._READER_PIN, replay._BUNDLED, replay._VOCABULARY}.isdisjoint(owners)


def test_reader_comparison_requires_both_inputs(tmp_path, capsys):
    assert replay.main(["--gnn-root", str(tmp_path)]) == 1
    captured = capsys.readouterr()
    assert not captured.out
    assert json.loads(captured.err)["message"] == "--gnn-root requires --ontology-root"


def test_reader_owners_are_bounded_data(tmp_path):
    source = tmp_path / "terms.json"
    source.write_bytes(b'{"id": 1, "id": 2}')
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    with pytest.raises(ValueError, match="duplicate key id"):
        replay._read_json_owner(tmp_path, source.name, digest)
    source.write_bytes(b'{"id": 1}')
    with pytest.raises(ValueError, match="changed owner"):
        replay._read_json_owner(tmp_path, source.name, digest)
    link = tmp_path / "redirect"
    link.symlink_to(source)
    with pytest.raises(ValueError, match="symlink"):
        replay._read_json_owner(tmp_path, link.name, digest)
    with source.open("wb") as stream:
        stream.truncate(replay._MAX_OWNER + 1)
    with pytest.raises(ValueError, match="oversized owner"):
        replay._read_json_owner(tmp_path, source.name, digest)


@pytest.mark.parametrize(
    "change",
    [
        "reassign",
        "move",
        "new",
        "term",
        "counts",
        "source",
        "export",
        "copy",
        "current",
    ],
)
def test_reader_join_rejects_unreviewed_differences(roots, change):
    _, ontology, gnn, _ = roots
    current = json.loads((ontology / replay._BRIDGE).read_bytes())
    bundled = json.loads((gnn / replay._BUNDLED).read_bytes())
    pin = json.loads((gnn / replay._READER_PIN).read_bytes())
    rows = bundled["declared"]
    if change == "reassign":
        rows["Action"]["id"] = "term-likelihood"
    elif change == "move":
        rows["LikelihoodMatrix"], rows["LikelihoodMapping"] = (
            rows["LikelihoodMapping"],
            rows["LikelihoodMatrix"],
        )
    elif change == "new":
        rows["GeneralizedFreeEnergy"] = rows["Action"]
    elif change == "term":
        bundled["terms"]["Prior"]["description"] = "Other"
    elif change == "counts":
        bundled["counts"]["resolvedDeclaredLabels"] += 1
    elif change == "source":
        pin["sourceSha256"] = current["source"]["sha256"]
    elif change == "export":
        bundled["export"]["sha256"] = current["export"]["sha256"]
    elif change == "copy":
        pin["copy"] = "../other/bridge.json"
    elif change == "current":
        current["declared"]["PriorOverHiddenStates"]["id"] = "term-action"
    with pytest.raises(ValueError, match="unexpected"):
        replay._compare_copy(current, bundled, pin, historical=True)
