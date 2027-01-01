"""Reviewed source identities, wheel queries and independent annotation drift."""

from __future__ import annotations

import argparse
import importlib.util
import json
from pathlib import Path
from types import ModuleType

import pytest

from fep_formal.bridge import cli, ontology_bindings, operations
from fep_formal.catalogue.registry import BODY_MODULE_MANIFEST
from fep_formal.cli import main
from fep_formal.output.fsutil import sha256_bytes

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture(scope="module")
def checker() -> ModuleType:
    spec = importlib.util.spec_from_file_location(
        "ontology_gnn_check", ROOT / "specs/ontology-gnn/check.py"
    )
    assert spec is not None and spec.loader is not None
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    return checker


def test_crosswalk_matches_both_package_and_declared_lean_owners(
    checker: ModuleType,
) -> None:
    summary = checker.check({})
    lookup = ontology_bindings(project_root=ROOT)
    assert lookup["binding_sha256"] == summary["sha256"]
    assert lookup["compared_owners"] == ["bindings"]
    assert summary["external_owners_checked"] == []
    assert len(lookup["bindings"]) == summary["bindings"]
    modules = {row["module"] for row in lookup["bindings"]}
    assert all(
        entry.lean_projection_relative_path.removeprefix("lean/")
        .removesuffix(".lean")
        .replace("/", ".")
        in modules
        for entry in BODY_MODULE_MANIFEST
    )
    assert lookup["gnn_ontology_commit"] != lookup["sources"]["ontology"]["commit"]
    for role in ("ontology_term_id", "gnn_term_id"):
        resolved = {label for label, item in lookup["labels"].items() if item.get(role)}
        expected = "gnn_labels" if role == "ontology_term_id" else "gnn_resolved"
        assert resolved == {
            label for row in lookup["bindings"] for label in row[expected]
        }


def test_bidirectional_exact_queries_return_independent_scoped_rows() -> None:
    matrix = ontology_bindings(label="LikelihoodMatrix")
    assert matrix["annotations"] == [
        {"model": "finite", "variable": "A", "label": "LikelihoodMatrix"}
    ]
    assert matrix["labels"] == {
        "LikelihoodMatrix": {
            "declared": True,
            "ontology_term_id": "term-likelihood",
            "gnn_term_id": None,
        }
    }
    term = ontology_bindings(term_id="term-likelihood")
    assert set(term["labels"]) == {"LikelihoodMapping", "LikelihoodMatrix"}
    assert term["bindings"] == matrix["bindings"]
    assert term["labels"]["LikelihoodMapping"]["gnn_term_id"] == "term-likelihood"
    symbol = "FEP.GnnRenderStatements.statement5DiscreteMatrices_holds"
    rows = ontology_bindings(symbol=symbol)["bindings"]
    assert {row["term_id"] for row in rows} == {
        "term-likelihood",
        "term-transition",
        "term-preference",
        "term-prior",
    }
    rows[0]["gnn_labels"].clear()
    assert ontology_bindings(symbol=symbol)["bindings"][0]["gnn_labels"]
    assert ontology_bindings(term_id="term-belief-updating")["bindings"]
    with pytest.raises(ValueError, match="only one"):
        ontology_bindings(label="Habit", term_id="term-likelihood")
    for kwargs in (
        {"symbol": "statement5DiscreteMatrices_holds"},
        {"term_id": "Likelihood"},
        {"label": "habit"},
    ):
        with pytest.raises(ValueError, match="unknown"):
            ontology_bindings(**kwargs)


def test_no_inferred_targets_or_implicit_verification() -> None:
    habit = ontology_bindings(label="Habit")
    assert not habit["compared_owners"] and not habit["bindings"]
    assert habit["labels"]["Habit"] == {
        "declared": True,
        "ontology_term_id": None,
        "gnn_term_id": None,
    }
    hidden = ontology_bindings(label="ContinuousHiddenState")
    assert hidden["labels"] == {"ContinuousHiddenState": {"declared": False}}
    assert hidden["annotations"] == [
        {"variable": "x", "label": "ContinuousHiddenState", "model": "continuous"}
    ]
    assert not hidden["bindings"]


def test_drift_and_missing_roots_fail_closed(
    checker: ModuleType, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = tmp_path / checker.SOURCE
    owner.parent.mkdir(parents=True)
    owner.write_text("{}")
    with pytest.raises(ValueError, match="checkout and packaged"):
        ontology_bindings(project_root=tmp_path)
    for role in ("ontology_root", "gnn_root"):
        with pytest.raises(ValueError, match="missing or uncontained"):
            ontology_bindings(**{role: tmp_path})
    # Exercise successful external comparisons with independently owned files.
    # Changing just one file must invalidate the next lookup in this process.
    source = operations.read_object(ROOT / checker.SOURCE)
    for role in ("ontology", "gnn"):
        directory = tmp_path / role
        directory.mkdir()
        resource = directory / "release.json"
        resource.write_text(json.dumps({"role": role}))
        source["sources"][role]["sha256"] = {
            resource.name: sha256_bytes(resource.read_bytes())
        }
    snapshot = tmp_path / "snapshot"
    snapshot.mkdir()
    (snapshot / "ontology-gnn.yaml").write_text(json.dumps(source))
    with monkeypatch.context() as local:
        local.setattr("importlib.resources.files", lambda package: snapshot)
        local.setattr(
            operations,
            "_ONTOLOGY_SHA256",
            sha256_bytes((snapshot / "ontology-gnn.yaml").read_bytes()),
        )
        roots = {"ontology_root": tmp_path / "ontology", "gnn_root": tmp_path / "gnn"}
        assert ontology_bindings(**roots)["compared_owners"] == ["ontology", "gnn"]
        (tmp_path / "gnn/release.json").write_text("{}")
        with pytest.raises(ValueError, match="gnn vocabulary"):
            ontology_bindings(**roots)
    with pytest.raises(ValueError, match="three external roots"):
        checker.check({"gnn": tmp_path})
    with pytest.raises(ValueError, match="three external roots"):
        checker.check({}, write=True)
    monkeypatch.setattr(operations, "_ONTOLOGY_SHA256", "0" * 64)
    with pytest.raises(ValueError, match="reviewed digest"):
        ontology_bindings()
    assert owner.read_text() == "{}"


def test_owner_bytes_no_aliases_or_duplicate_keys(
    checker: ModuleType, tmp_path: Path
) -> None:
    path = tmp_path / "terms.json"
    path.write_text('{"id":"a"}')
    digests = {path.name: sha256_bytes(path.read_bytes())}
    assert checker.load_owners(tmp_path, digests) == {path.name: {"id": "a"}}
    path.write_text('{"id":"a","id":"b"}')
    with pytest.raises(ValueError, match="changed"):
        checker.load_owners(tmp_path, digests)
    with pytest.raises(ValueError, match="duplicate"):
        checker.load_owners(tmp_path, {path.name: sha256_bytes(path.read_bytes())})
    (tmp_path / "alias").symlink_to(path)
    with pytest.raises(ValueError, match="symlink"):
        checker.load_owners(tmp_path, {"alias": digests[path.name]})


def test_invalid_binding_cannot_be_accepted_by_field_or_name_only(
    checker: ModuleType,
) -> None:
    data = operations.read_object(ROOT / checker.SOURCE)
    row = data["bindings"][0]
    vocabulary = data["vocabulary"]
    owners = {row["symbol"]: row["module"]}
    for patch in [
        {"symbol": "missing"},
        {"module": "FepSketches.composed"},
        {"scope": " "},
        {"relation": "equivalent"},
        {"gnn_resolved": ["invented"]},
        {"term_id": "obo:ACTO_123"},
        {"override": True},
    ]:
        with pytest.raises(ValueError):
            checker.check_rows([{**row, **patch}], vocabulary, owners)
    with pytest.raises(ValueError, match="duplicate"):
        checker.check_rows([row, row], vocabulary, owners)
    sources = data["sources"]
    sources["gnn_w2"]["commit"] = "0" * 40
    with pytest.raises(ValueError, match="W2 source"):
        checker.check_sources(sources)
    del sources["ontology"]["sha256"][checker.EXPORT]
    with pytest.raises(ValueError, match="source owners"):
        checker.check_sources(sources)


@pytest.mark.parametrize(
    "body",
    [
        "",
        "A=HiddenState\nA=Action",
        "A=Action=Other",
        "A=X\n## ActInfOntologyAnnotation\nA=Y",
    ],
)
def test_annotation_shape_is_closed(checker: ModuleType, body: str) -> None:
    with pytest.raises(ValueError):
        checker.model_annotations(
            "## ActInfOntologyAnnotation\n" + body + "\n## ModelParameters\n"
        )


def test_cli_separates_lookup_from_emission(
    capsys: pytest.CaptureFixture[str], tmp_path: Path
) -> None:
    assert (
        main(
            [
                "--project-root",
                str(ROOT),
                "bridge",
                "ontology",
                "--label",
                "LikelihoodMatrix",
            ]
        )
        == 0
    )
    data = json.loads(capsys.readouterr().out)
    assert data["status"] == "ok" and data["compared_owners"] == ["bindings"]
    parser = argparse.ArgumentParser()
    cli.add_arguments(parser)
    assert cli.run(ROOT, parser.parse_args(["ontology", "--label", "Habit"])) == 0
    for argv in (
        ["ontology", "--model", "finite"],
        ["ontology", "--receipt", str(tmp_path / "output")],
        ["ontology", "--symbol", "x"],
        ["ontology", "--refresh-digests"],
        ["status", "--term-id", "term-prior"],
        ["status"],
    ):
        assert cli.run(ROOT, parser.parse_args(argv)) != 0
    assert not list(tmp_path.iterdir())
    with pytest.raises(SystemExit) as exc:
        main(["bridge", "status"])
    assert exc.value.code == 2


def test_historical_reader_cannot_substitute_for_execution_pin(
    checker: ModuleType, monkeypatch: pytest.MonkeyPatch
) -> None:
    review = checker.check({})
    pin = checker.execution_pin()
    assert review["gnn_execution_revision"] == pin["gnn"]["commit"]
    historical = review["gnn_crosswalk_w2_revision"]
    assert historical != review["gnn_execution_revision"]

    # Both reviewed snapshots remain valid for the packaged lookup. Neither
    # authorizes silently reversing a reader upgrade in the active bridge.
    pin["gnn"]["commit"] = historical
    monkeypatch.setattr(checker, "read_object", lambda _path: pin)
    with pytest.raises(ValueError, match="unreviewed GNN W2 execution revision"):
        checker.execution_pin()
