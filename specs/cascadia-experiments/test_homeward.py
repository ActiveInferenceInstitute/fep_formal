"""Local exact-model, movement, support and custody regressions."""

from __future__ import annotations

import json
import shutil
from copy import deepcopy
from pathlib import Path

import homeward
import homeward_models as models
import pytest
import verify_homeward as native


def reference():
    return homeward.load(models.REFERENCE / homeward.ARTIFACT)["matrices"]


def test_exact_tables_and_mutation_targets():
    assert native.verify(False)["compiled"] is False
    source = models.render()
    for original, changed in native.MUTATIONS.values():
        assert source.count(original) == 1 and original != changed
    assert models.identify(reference()) == "reference"
    finer = reference()
    finer["E"] = [1 / 64, 15 / 64, 1 / 2, 1 / 4]
    assert models.identify(finer) is None


def test_audit_forbids_extra_axioms():
    with pytest.raises(ValueError, match="unexpected axiom"):
        native.audit("'Homeward.false' depends on axioms: [sorryAx]", ["false"])


def test_role_specific_support():
    agent, process = reference(), reference()
    steps = [{"observation": 1, "action": 2}] * 2
    homeward.support(agent, process, [0, 1], [1, 1], steps)
    for s in range(26):
        for t in range(26):
            for a in (2, 3):
                process["B"][t][s][a] = int(t == s)
    assert models.identify(process) == "no_upstream"
    assert homeward.distances(process) == {0: 0}
    assert homeward.distances(agent)[25] == 14
    with pytest.raises(ValueError, match="impossible process movement"):
        homeward.support(agent, process, [0, 1], [1, 1], steps)
    homeward.support(agent, process, [0, 0], [1, 1], steps)
    homeward.support(process, agent, [0, 1], [1, 1], steps)


def test_cue_and_evidence_have_different_owners():
    normal = reference()
    changed = deepcopy(normal)
    for s in [0, 1]:
        changed["A"][0][s] += changed["A"][1][s]
        changed["A"][1][s] = 0
    step = [{"observation": 1, "action": 2}]
    with pytest.raises(ValueError, match="zero agent predictive evidence"):
        homeward.support(changed, normal, [0], [1], step)
    with pytest.raises(ValueError, match="impossible process cue"):
        homeward.support(normal, changed, [0], [1], step)


def test_surplus_entries_refused():
    model = reference()
    homeward.matrix_layout(model)
    model["B"][0][0].append(0)
    with pytest.raises(ValueError, match="matrix shape"):
        homeward.matrix_layout(model)


def put(path, value):
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_text(json.dumps(value), encoding="utf-8")


def seal(folder, name, schema, **fields):
    put(
        folder / name,
        dict(
            schema_version="geo-infer-act/" + schema + "/1",
            complete=True,
            native_claim_ready=False,
            files={f: homeward.digest(folder / f) for f in homeward.files(folder)},
            **fields,
        ),
    )


def single_observation(root: Path):
    """Wrap the actual reference fixture in a minimal single-step test envelope."""
    m = root / "models" / "ref"
    m.mkdir(parents=True)
    for file in models.REFERENCE.glob("smith_river_homing.*"):
        shutil.copyfile(file, m / file.name)
    artifact = m / homeward.ARTIFACT
    ids = homeward.load(artifact)["space"]["state_ids"]
    put(m / "smith_river_homing.state_ids.json", ids)
    export = homeward.load(m / "smith_river_homing.export.json")
    raw = homeward.digest(artifact)
    canonical = export["artifact_canonical_sha256"]
    cases = [{"name": "pair", "agent": "ref", "process": "ref"}]
    run = {"seeds": [7], "steps": 1, "agent_seed": 0}
    matrix = root / "matrix"
    pair = matrix / "pairs" / "pair"
    put(
        pair / "seed_7" / "closed_loop.json",
        {
            "process_seed": 7,
            "agent_seed": 0,
            "true_states": [0],
            "observations": [1],
            "process_artifact_sha256": canonical,
            "trace": {
                "state_ids": ids,
                "artifact_sha256": canonical,
                "steps": [{"action": 2, "observation": 1}],
            },
        },
    )
    for role in ("agent", "process"):
        shutil.copyfile(artifact, pair / f"{role}.geo-infer.json")
    seal(
        pair,
        "pair_manifest.json",
        "model-pair",
        design=dict(run, initial_state=0),
        agent_artifact_sha256=canonical,
        process_artifact_sha256=canonical,
    )
    (matrix / "models").mkdir()
    shutil.copyfile(artifact, matrix / "models" / "ref.geo-infer.json")
    design = {
        "schema_version": "geo-infer-act/model-matrix-design/1",
        "models": [{"name": "ref", "artifact": "ref/" + homeward.ARTIFACT}],
        "cases": cases,
        "run": dict(run, initial_state=0),
    }
    put(matrix / "matrix_design.json", design)
    digests = {"input_sha256": raw, "artifact_sha256": canonical}
    seal(
        matrix,
        "matrix_manifest.json",
        "model-matrix",
        design=design,
        cases=[
            {
                "name": "pair",
                "manifest_sha256": homeward.digest(pair / "pair_manifest.json"),
            }
        ],
        models=[dict(name="ref", **digests)],
    )
    put(
        root / "experiment.json",
        {
            "schema_version": "geo-infer-act/homeward-experiment/1",
            "models": [{"name": "ref", "preset": "reference"}],
            "cases": cases,
            "run": run,
        },
    )
    names = {
        "matrix/matrix_manifest.json",
        "experiment.json",
        *("models/ref/" + n for n in homeward.files(m)),
    }
    put(
        root / "experiment_manifest.json",
        {
            "schema_version": "geo-infer-act/homeward-experiment-result/1",
            "complete": True,
            "native_claim_ready": False,
            "run_count": 1,
            "observed_steps": 1,
            "models": {
                "ref": dict(
                    preset="reference", gnn_revision=export["gnn_revision"], **digests
                )
            },
            "files": {n: homeward.digest(root / n) for n in names},
        },
    )


def test_scientific_manifest_round_trip(tmp_path):
    single_observation(tmp_path)
    result = homeward.worksheet(tmp_path)
    assert result["native_claim_ready"] is False
    assert result["models"]["ref"]["named_instance"] == "reference"
    assert result["cases"][0]["trajectories"][0]["status"] == "censored"
    put(tmp_path / "matrix/pairs/pair/seed_7/closed_loop.json", {})
    with pytest.raises(ValueError, match="content mismatch"):
        homeward.worksheet(tmp_path)


def test_scientific_manifest_rejects_link(tmp_path):
    single_observation(tmp_path)
    (tmp_path / "models/ref/extra").symlink_to(tmp_path / "experiment.json")
    with pytest.raises(ValueError, match="linked scientific"):
        homeward.worksheet(tmp_path)
