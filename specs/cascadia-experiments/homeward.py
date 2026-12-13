"""Build a proof-impact worksheet for a GEO-validated Homeward experiment."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from dataclasses import asdict
from decimal import Decimal
from pathlib import Path

import proof_impact
from homeward_cues import TRACE_TOLERANCE, first_update
from homeward_models import LEAN, identify, render

GENERATOR = proof_impact.generator_module()
load = GENERATOR.load_json
STEM = "smith_river_homing"
ARTIFACT = STEM + ".geo-infer.json"
EXTENSIONS = (
    "domain.json",
    "export.json",
    "geo-infer.json",
    "gnn.md",
    "state_ids.json",
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def files(folder):
    result = set()
    for path in folder.rglob("*"):
        require(not path.is_symlink(), "linked scientific entry")
        if path.is_file():
            result.add(path.relative_to(folder).as_posix())
    return result


def inventory(folder, name, schema, expected):
    path = folder / name
    require(not path.is_symlink(), "linked manifest")
    manifest = load(path)
    require(
        manifest["schema_version"] == schema
        and manifest["complete"] is True
        and manifest["native_claim_ready"] is False,
        f"inadmissible {name}",
    )
    require(set(manifest["files"]) == expected, f"{name} inventory differs")
    for entry in expected:
        file = folder / entry
        require(
            not file.is_symlink() and digest(file) == manifest["files"][entry],
            f"content mismatch: {entry}",
        )
    return manifest


def index(rows):
    names = [row["name"] for row in rows]
    require(
        len(set(names)) == len(names)
        and all(re.fullmatch("[a-z][a-z0-9_]{0,63}", n) for n in names),
        "invalid name",
    )
    return dict(zip(names, rows, strict=True))


def manifests(root):
    matrix = root / "matrix"
    require(
        not any(
            p.is_symlink()
            for p in (root, matrix, root / "models", root / "experiment.json")
        ),
        "linked experiment",
    )
    design = load(root / "experiment.json")
    require(
        design["schema_version"] == "geo-infer-act/homeward-experiment/1",
        "experiment schema",
    )
    names = index(design["models"])
    cases = index(design["cases"])
    run = design["run"]
    seeds = run["seeds"]
    require(
        1 <= len(names) <= 8
        and 1 <= len(cases) <= 64
        and 1 <= len(seeds) <= 64
        and len(set(seeds)) == len(seeds)
        and all(type(seed) is int and 0 <= seed < 2**32 for seed in seeds)
        and type(run["agent_seed"]) is int
        and 0 <= run["agent_seed"] < 2**32
        and type(run["steps"]) is int
        and 1 <= run["steps"] <= 512
        and len(seeds) * len(cases) * run["steps"] <= 8192,
        "invalid design",
    )
    ordered = [(case["agent"], case["process"]) for case in cases.values()]
    require(
        set(names) == {n for roles in ordered for n in roles}
        and len(ordered) == len(set(ordered)),
        "invalid model selection",
    )
    model_files = {f"{name}/{STEM}.{ext}" for name in names for ext in EXTENSIONS}
    require(files(root / "models") == model_files, "model roster differs")
    expected = {
        "experiment.json",
        "matrix/matrix_manifest.json",
        *(f"models/{f}" for f in model_files),
    }
    outer = inventory(
        root,
        "experiment_manifest.json",
        "geo-infer-act/homeward-experiment-result/1",
        expected,
    )
    count = len(cases) * len(seeds)
    require(
        set(names) == set(outer["models"])
        and outer["run_count"] == count
        and outer["observed_steps"] == count * run["steps"],
        "experiment counts or models",
    )
    manifest = inventory(
        matrix,
        "matrix_manifest.json",
        "geo-infer-act/model-matrix/1",
        files(matrix) - {"matrix_manifest.json"},
    )
    proposed = {
        "schema_version": "geo-infer-act/model-matrix-design/1",
        "models": [{"name": n, "artifact": f"{n}/{ARTIFACT}"} for n in names],
        "cases": list(cases.values()),
        "run": dict(run, initial_state=0),
    }
    require(
        manifest["design"] == proposed == load(matrix / "matrix_design.json"),
        "design differs from matrix",
    )
    require(
        list(index(manifest["models"])) == list(names)
        and list(index(manifest["cases"])) == list(cases),
        "matrix ordering",
    )
    return design, outer, manifest


def matrix_layout(values):
    """Check exact axes and reject surplus values before the reference loader."""

    def shaped(entry, shape):
        if not shape:
            return type(entry) in (int, Decimal)
        return (
            isinstance(entry, list)
            and len(entry) == shape[0]
            and all(shaped(v, shape[1:]) for v in entry)
        )

    shapes = {"A": (12, 26), "B": (26, 26, 4), "C": (12,), "D": (26,), "E": (4,)}
    require(
        values.keys() == shapes.keys()
        and all(shaped(values[k], v) for k, v in shapes.items()),
        "invalid matrix shape or number",
    )


def inspect_model(root, model, outer, identity):
    name = model["name"]
    folder = root / "models" / name
    artifact = folder / ARTIFACT
    data = load(artifact)
    matrix_layout(data["matrices"])
    # Match the consumer's canonical digest separately from the raw-byte hash.
    canonical = json.dumps(
        json.loads(artifact.read_bytes()),
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
    ).encode()
    meta = outer["models"][name]
    export = load(folder / f"{STEM}.export.json")
    require(
        meta["preset"] == model["preset"]
        and digest(artifact)
        == identity["input_sha256"]
        == meta["input_sha256"]
        == digest(root / "matrix" / "models" / f"{name}.geo-infer.json")
        and hashlib.sha256(canonical).hexdigest()
        == identity["artifact_sha256"]
        == meta["artifact_sha256"]
        == export["artifact_canonical_sha256"]
        and meta["gnn_revision"] == export["gnn_revision"]
        and export["gnn_dirty"] is False
        and digest(folder / f"{STEM}.gnn.md") == export["source_sha256"]
        and load(folder / f"{STEM}.state_ids.json") == data["space"]["state_ids"],
        f"artifact identity mismatch: {name}",
    )
    changes = proof_impact.assess(folder)
    require(
        dict(changes.candidate_file_sha256)[ARTIFACT] == meta["input_sha256"],
        "worksheet hash mismatch",
    )
    require(
        not {"clock", "carrier", "geometry"}.intersection(changes.changed_components),
        "unexpected carrier, geometry or clock",
    )
    domain = load(folder / f"{STEM}.domain.json")
    require(data["time"]["step_seconds"] == domain["step_seconds"], "clock mismatch")
    named = identify(data["matrices"])
    require(model["preset"] == "custom" or model["preset"] == named, "preset differs")
    # The carrier review above binds these cue labels to the reference.
    return dict(data, observation_labels=domain["observation_labels"]), dict(
        identity,
        named_instance=named,
        gnn_revision=meta["gnn_revision"],
        impact=asdict(changes),
    )


def distances(process):
    distance = {0: 0}
    queue = [0]
    for source in queue:
        for target, row in enumerate(process["B"]):
            if target not in distance and any(row[source]):
                distance[target] = distance[source] + 1
                queue.append(target)
    return distance


def support(agent, process, states, cues, steps):
    """Track exact positive support, avoiding floating-point underflow."""
    prior = {s for s, mass in enumerate(agent["D"]) if mass > 0}
    previous = action = None
    require(states[0] == 0, "wrong true start")
    for state, cue, step in zip(states, cues, steps, strict=True):
        require(
            type(state) is int
            and 0 <= state < 26
            and type(cue) is int
            and 0 <= cue < 12
            and type(step["observation"]) is int
            and cue == step["observation"],
            "invalid state or cue",
        )
        if previous is not None:
            require(
                process["B"][state][previous][action] > 0, "impossible process movement"
            )
        require(process["A"][cue][state] > 0, "impossible process cue")
        posterior = {s for s in prior if agent["A"][cue][s] > 0}
        require(posterior, "zero agent predictive evidence")
        action = step["action"]
        require(type(action) is int and 0 <= action < 4, "invalid action")
        prior = {
            t
            for t, row in enumerate(agent["B"])
            if any(row[s][action] > 0 for s in posterior)
        }
        previous = state


def inspect_case(root, case, binding, outer, run, models):
    folder = root / "matrix" / "pairs" / case["name"]
    pair = inventory(
        folder,
        "pair_manifest.json",
        "geo-infer-act/model-pair/1",
        files(folder) - {"pair_manifest.json"},
    )
    require(
        digest(folder / "pair_manifest.json") == binding["manifest_sha256"]
        and pair["design"] == dict(run, initial_state=0),
        "pair identity",
    )
    for role in ("agent", "process"):
        expected = outer["models"][case[role]]
        require(
            pair[role + "_artifact_sha256"] == expected["artifact_sha256"]
            and digest(folder / f"{role}.geo-infer.json") == expected["input_sha256"],
            f"{role} artifact differs",
        )
    agent, process = (models[case[role]] for role in ("agent", "process"))
    depths = distances(process["matrices"])
    observations = []
    for seed in run["seeds"]:
        record = load(folder / f"seed_{seed}" / "closed_loop.json")
        trace = record["trace"]
        states = record["true_states"]
        require(
            type(record["process_seed"]) is int
            and record["process_seed"] == seed
            and type(record["agent_seed"]) is int
            and type(trace["random_seed"]) is int
            and trace["random_seed"] == record["agent_seed"] == run["agent_seed"]
            and len(states) == run["steps"]
            and trace["state_ids"] == agent["space"]["state_ids"]
            and record["process_artifact_sha256"] == pair["process_artifact_sha256"]
            and trace["artifact_sha256"] == pair["agent_artifact_sha256"],
            "trace identity",
        )
        support(
            agent["matrices"],
            process["matrices"],
            states,
            record["observations"],
            trace["steps"],
        )
        arrival = states.index(25) if 25 in states else None
        status = (
            "arrived"
            if arrival is not None
            else ("censored" if 25 in depths else "unreachable")
        )
        observations.append(
            {
                "seed": seed,
                "first_update": {
                    "cue_label": agent["observation_labels"][record["observations"][0]],
                    **first_update(
                        agent["matrices"],
                        process["matrices"],
                        trace["state_ids"],
                        trace["steps"][0],
                    ),
                },
                "horizon": run["steps"] - 1,
                "first_home_step": arrival,
                "status": status,
            }
        )
    return dict(
        case,
        minimum_process_steps=depths.get(25),
        positive_evidence_on_recorded_paths=True,
        trajectories=observations,
    )


def worksheet(root):
    require(render().encode() == LEAN.read_bytes(), "stale Lean transcription")
    design, outer, matrix = manifests(root)
    artifacts, reviews = {}, {}
    for model, binding in zip(design["models"], matrix["models"], strict=True):
        artifacts[model["name"]], reviews[model["name"]] = inspect_model(
            root, model, outer, binding
        )
    cases = [
        inspect_case(root, case, binding, outer, design["run"], artifacts)
        for case, binding in zip(design["cases"], matrix["cases"], strict=True)
    ]
    return {
        "schema_version": "fep-formal/homeward-impact/1",
        "native_claim_ready": False,
        "experiment_manifest_sha256": digest(root / "experiment_manifest.json"),
        "lean_source_sha256": digest(LEAN),
        "worksheet_sha256": digest(Path(__file__)),
        "first_update_sha256": digest(Path(__file__).with_name("homeward_cues.py")),
        "first_update_absolute_tolerance": TRACE_TOLERANCE,
        "transcription_sha256": digest(LEAN.with_name("homeward_models.py")),
        "models": reviews,
        "cases": cases,
        "observations_checked": outer["observed_steps"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("experiment", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    content = json.dumps(worksheet(args.experiment), indent=2, sort_keys=True) + "\n"
    if args.output:
        with args.output.open("x", encoding="utf-8") as stream:
            stream.write(content)
    print(content, end="")
