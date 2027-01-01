"""Static historical views authenticate current sources without renewing evidence."""

from __future__ import annotations

import copy
import json
import shutil
from pathlib import Path

import pytest

from fep_formal.methods.model import _theorem_sources
from tests._support import source_epoch

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture
def current(tmp_path):
    record = json.loads((ROOT / source_epoch.TRANSITION_PATH).read_text())
    paths = [
        source_epoch.TRANSITION_PATH,
        record["h3_partition"]["facade_path"],
        *record["pairs"],
        *(part["path"] for part in record["h3_partition"]["parts"]),
    ]
    for name in paths:
        current_path = source_epoch.current_source_path(name)
        target = tmp_path / current_path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / current_path, target)
    return tmp_path


def test_partition_and_exact_source_preimages_are_static_only(current):
    source_epoch.authenticate_h3_partition(current)
    record = source_epoch._transition(current)
    assert (
        record["native_execution"]
        is record["scientific_acceptance"]
        is record["historical_evidence_renewed"]
        is False
    )
    for name, pair in record["pairs"].items():
        before = source_epoch.predecessor_source(
            current,
            name,
            (current / source_epoch.current_source_path(name)).read_bytes(),
        )
        assert source_epoch._sha(before) == pair["before_sha256"]


def test_series_roster_and_aggregate_preserve_exact_prior_epoch():
    formal = ROOT / "src/fep_formal/formal"
    manifest = (formal / "manifest.py").read_bytes()
    aggregate = (formal / "composed.lean").read_bytes()
    earlier_manifest = source_epoch.before_portfolio_manifest(manifest)
    earlier_aggregate = source_epoch.before_portfolio_aggregate(aggregate)
    for live, earlier, inverse in (
        (manifest, earlier_manifest, source_epoch.before_portfolio_manifest),
        (aggregate, earlier_aggregate, source_epoch.before_portfolio_aggregate),
    ):
        assert b"portfolio_target" in live and b"portfolio_target" not in earlier
        for changed in (
            earlier,
            live.replace(b"portfolio_target", b"unreviewed"),
            live.replace(b"signed_market", b"changed_previous"),
            live + b"\n",
        ):
            with pytest.raises(AssertionError):
                inverse(changed)
    assert source_epoch.predecessor_source(
        ROOT, source_epoch.MANIFEST, manifest
    ) == source_epoch.predecessor_source(ROOT, source_epoch.MANIFEST, earlier_manifest)
    manifest, aggregate = earlier_manifest, earlier_aggregate
    earlier_manifest = source_epoch.before_market_manifest(manifest)
    earlier_aggregate = source_epoch.before_market_aggregate(aggregate)
    for live, earlier, inverse in (
        (manifest, earlier_manifest, source_epoch.before_market_manifest),
        (aggregate, earlier_aggregate, source_epoch.before_market_aggregate),
    ):
        assert b"signed_market" in live and b"signed_market" not in earlier
        for changed in (
            earlier,
            live.replace(b"signed_market", b"unreviewed"),
            live.replace(b"sensor_limit", b"changed_previous"),
            live + b"\n",
        ):
            with pytest.raises(AssertionError):
                inverse(changed)
    assert source_epoch.predecessor_source(
        ROOT, source_epoch.MANIFEST, manifest
    ) == source_epoch.predecessor_source(ROOT, source_epoch.MANIFEST, earlier_manifest)
    manifest, aggregate = earlier_manifest, earlier_aggregate
    earlier_manifest = source_epoch.before_belief_manifest(manifest)
    earlier_aggregate = source_epoch.before_belief_aggregate(aggregate)
    for live, earlier, inverse in (
        (manifest, earlier_manifest, source_epoch.before_belief_manifest),
        (aggregate, earlier_aggregate, source_epoch.before_belief_aggregate),
    ):
        assert b"sensor_limit" in live and b"sensor_limit" not in earlier
        for changed in (
            earlier,
            live.replace(b"sensor_limit", b"unreviewed"),
            live.replace(b"active_series", b"changed_previous"),
            live + b"\n",
        ):
            with pytest.raises(AssertionError):
                inverse(changed)
    assert source_epoch.predecessor_source(
        ROOT, source_epoch.MANIFEST, manifest
    ) == source_epoch.predecessor_source(ROOT, source_epoch.MANIFEST, earlier_manifest)
    manifest, aggregate = earlier_manifest, earlier_aggregate
    prior = source_epoch.before_series_manifest(manifest)
    prior_aggregate = source_epoch.before_series_aggregate(aggregate)
    assert source_epoch.predecessor_source(
        ROOT, source_epoch.MANIFEST, manifest
    ) == source_epoch.predecessor_source(ROOT, source_epoch.MANIFEST, prior)
    for live, earlier, inverse in (
        (manifest, prior, source_epoch.before_series_manifest),
        (aggregate, prior_aggregate, source_epoch.before_series_aggregate),
    ):
        assert b"active_series" in live and b"active_series" not in earlier
        for changed in (
            earlier,
            live.replace(b"active_series", b"unreviewed"),
            live.replace(b"h3_case_study_cost_feedback", b"changed_baseline"),
            live + b"\n",
        ):
            with pytest.raises(AssertionError):
                inverse(changed)
    tampered = manifest.replace(b"vector_control", b"unreviewed")
    assert not source_epoch.recognized_postimage(ROOT, source_epoch.MANIFEST, tampered)
    with pytest.raises(AssertionError, match="unrecognized current source epoch"):
        source_epoch.predecessor_source(ROOT, source_epoch.MANIFEST, tampered)


@pytest.mark.parametrize(
    "leaf",
    [
        "h3_case_study",
        "h3_case_study_model_control",
        "h3_case_study_path_information",
        "h3_case_study_cost_feedback",
    ],
)
@pytest.mark.parametrize("change", ["body", "missing", "symlink"])
def test_changed_h3_source_cannot_be_hidden_by_historical_replay(current, leaf, change):
    path = current / "src/fep_formal/formal/compositions" / (leaf + ".lean")
    raw = path.read_bytes()
    if change == "body":
        path.write_bytes(raw + b"\n-- changed source\n")
    else:
        path.unlink()
        if change == "symlink":
            outside = current / "same-bytes.lean"
            outside.write_bytes(raw)
            path.symlink_to(outside)
    with pytest.raises((AssertionError, FileNotFoundError)):
        source_epoch.predecessor_source(
            current,
            source_epoch.MANIFEST,
            (
                current / source_epoch.current_source_path(source_epoch.MANIFEST)
            ).read_bytes(),
        )


def test_changed_transition_refuses_before_json_decode(current, monkeypatch):
    path = current / source_epoch.TRANSITION_PATH
    path.write_bytes(path.read_bytes() + b"\n")

    def forbidden(*args, **kwargs):
        raise RuntimeError("untrusted JSON was decoded")

    monkeypatch.setattr(source_epoch.json, "loads", forbidden)
    with pytest.raises(AssertionError, match="identity changed"):
        source_epoch.authenticate_h3_partition(current)


def _declarations(current):
    result = {}
    record = source_epoch._transition(current)
    for part in record["h3_partition"]["parts"]:
        path = source_epoch.current_source_path(part["path"])
        result.update(_theorem_sources((current / path).read_text(), path))
    return result


def test_owner_view_preserves_current_objects_and_exact_statements(current):
    declarations = _declarations(current)
    before = copy.deepcopy(declarations)
    historical = source_epoch.historical_h3_owner_view(declarations, current)
    assert declarations == before
    assert len(historical) == 93
    for name in historical:
        assert historical[name]["statement"] == declarations[name]["statement"]
        assert (
            historical[name]["source_owner"]
            == "src/fep_lean/formal/compositions/h3_case_study.lean"
        )


@pytest.mark.parametrize("change", ["missing", "extra", "owner", "statement"])
def test_wrong_declaration_cannot_inherit_historical_owner(current, change):
    declarations = _declarations(current)
    name = next(iter(declarations))
    if change == "missing":
        del declarations[name]
    elif change == "extra":
        declarations["FEPComposed.H3CaseStudy.unreviewed"] = declarations[name]
    elif change == "owner":
        declarations[name]["source_owner"] = "unreviewed.lean"
    else:
        declarations[name]["statement"] += " "
    with pytest.raises(AssertionError):
        source_epoch.historical_h3_owner_view(declarations, current)
