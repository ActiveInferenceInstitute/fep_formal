"""Local exact-model, movement, support and custody regressions."""

from __future__ import annotations

import json
import math
import shutil
from copy import deepcopy
from decimal import Decimal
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


def single_observation(root: Path, *, random_seed=0, **override):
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
                "random_seed": random_seed,
                "artifact_sha256": canonical,
                "steps": [
                    {
                        "action": 2,
                        "observation": 1,
                        "prior": [0.75, 0.25] + [0] * 24,
                        "posterior": [18 / 19, 1 / 19] + [0] * 24,
                        "free_energy": -math.log(57 / 128),
                        **override,
                    }
                ],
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
    trajectory = result["cases"][0]["trajectories"][0]
    assert trajectory["status"] == "censored"
    first = trajectory["first_update"]
    assert first["cue"] == 1 and first["cue_label"] == "marine|faint"
    assert first["agent_evidence"] == {"numerator": 57, "denominator": 128}
    assert first["process_cue_given_start"] == {"numerator": 9, "denominator": 16}
    assert first["true_start_h3"] == "88281c3663fffff"
    by_cell = first["agent_by_h3"]
    assert set(by_cell) == {"88281c3663fffff", "88281c3667fffff"}
    sea = by_cell["88281c3663fffff"]
    assert sea["joint"] == {"numerator": 27, "denominator": 64}
    assert sea["posterior"] == {"numerator": 18, "denominator": 19}
    assert by_cell["88281c3667fffff"]["posterior"] == {
        "numerator": 1,
        "denominator": 19,
    }
    put(tmp_path / "matrix/pairs/pair/seed_7/closed_loop.json", {})
    with pytest.raises(ValueError, match="content mismatch"):
        homeward.worksheet(tmp_path)


def test_scientific_manifest_rejects_link(tmp_path):
    single_observation(tmp_path)
    (tmp_path / "models/ref/extra").symlink_to(tmp_path / "experiment.json")
    with pytest.raises(ValueError, match="linked scientific"):
        homeward.worksheet(tmp_path)


@pytest.mark.parametrize(
    ("field", "value", "problem"),
    [
        ("prior", [0.25, 0.75] + [0] * 24, "prior differs"),
        ("posterior", [0.9, 0.1] + [0] * 24, "posterior differs"),
        ("posterior", [18 / 19, 1 / 19], "posterior length"),
        ("posterior", [18 / 19, 1 / 19] + [0] * 23 + [1e-16], "cell 25"),
        ("posterior", [18 / 19, 1 / 19] + [0] * 23 + [False], "cell 25"),
        ("observation", True, "invalid state or cue"),
        ("random_seed", False, "trace identity"),
        ("random_seed", 1, "trace identity"),
        ("free_energy", 0.0, "free energy differs"),
        ("free_energy", None, "free energy differs"),
    ],
)
def test_resealed_wrong_first_observation(tmp_path, field, value, problem):
    single_observation(tmp_path, **{field: value})
    with pytest.raises(ValueError, match=problem):
        homeward.worksheet(tmp_path)


def test_first_cue_uses_distinct_laws_and_can_exclude_true_start():
    """A possible process cue can give the true sea cell zero agent posterior."""
    agent, process = reference(), reference()
    ids = homeward.load(models.REFERENCE / homeward.ARTIFACT)["space"]["state_ids"]
    # Put a little sea probability on cue 7 in the process only.
    process["A"][7][0] = Decimal("0.0625")
    process["A"][1][0] -= process["A"][7][0]
    step = {
        "observation": 7,
        "prior": agent["D"],
        "posterior": [0, 1] + [0] * 24,
        "free_energy": Decimal(str(-math.log(3 / 128))),
    }
    update = homeward.first_update(agent, process, ids, step)
    assert update["agent_evidence"] == {"numerator": 3, "denominator": 128}
    assert update["process_cue_given_start"] == {"numerator": 1, "denominator": 16}
    assert update["agent_by_h3"][ids[0]]["posterior"] == {
        "numerator": 0,
        "denominator": 1,
    }
    with pytest.raises(ValueError, match="impossible process cue"):
        homeward.first_update(process, agent, ids, step)
    agent["A"][1][1] += agent["A"][7][1]
    agent["A"][7][1] = 0
    with pytest.raises(ValueError, match="zero agent predictive evidence"):
        homeward.first_update(agent, process, ids, step)


def test_two_equally_likely_first_cells_are_both_retained():
    agent = reference()
    ids = homeward.load(models.REFERENCE / homeward.ARTIFACT)["space"]["state_ids"]
    step = {
        "observation": 4,
        "prior": agent["D"],
        "posterior": [Decimal("0.5")] * 2 + [0] * 24,
        "free_energy": Decimal(str(-math.log(9 / 32))),
    }
    update = homeward.first_update(agent, agent, ids, step)
    assert update["agent_evidence"] == {"numerator": 9, "denominator": 32}
    assert [entry["posterior"] for entry in update["agent_by_h3"].values()] == [
        {"numerator": 1, "denominator": 2},
        {"numerator": 1, "denominator": 2},
    ]


def test_odor_comparison_has_both_directions():
    """Require the general criterion, its example and the changed-prior control."""
    assert {
        "same_posterior_iff_proportional",
        "initial_cue_partition",
        "initial_posteriors",
        "equal_evidence_reversal",
    } <= native.REQUIRED
    assert {"wrong_odor_scale", "wrong_reversal", "wrong_support"} <= set(
        native.MUTATIONS
    )


def test_all_cues_and_equal_evidence_reversal():
    """Compute in probability space, independently of Lean's integer grids."""
    from fractions import Fraction

    agent = reference()
    likelihood = agent["A"]

    def update(cue, prior, weak):
        def chance(state):
            if not weak:
                return Fraction(likelihood[cue][state])
            start = 3 * (cue // 3)
            habitat = sum(Fraction(r[state]) for r in likelihood[start : start + 3])
            return habitat * Fraction([2, 1, 1][cue % 3], 4)

        joint = [Fraction(p) * chance(i) for i, p in enumerate(prior)]
        evidence = sum(joint)
        return evidence, [j / evidence for j in joint] if evidence else None

    for cue in range(12):
        normal, p = update(cue, agent["D"], False)
        changed, q = update(cue, agent["D"], True)
        if cue < 9:
            assert normal > 0 and changed > 0 and normal != changed
            assert normal / changed == [Fraction(1, 4), 3, Fraction(1, 2)][cue % 3]
            assert p == q
        else:
            assert normal == changed == 0
            assert p is q is None

    alternative = [0] * 26
    alternative[0], alternative[17] = Fraction(1, 25), Fraction(24, 25)
    normal, p = update(1, alternative, False)
    changed, q = update(1, alternative, True)
    assert normal == changed == Fraction(3, 80)
    assert (p[0], p[17]) == (Fraction(3, 5), Fraction(2, 5))
    assert (q[0], q[17]) == (Fraction(1, 5), Fraction(4, 5))
