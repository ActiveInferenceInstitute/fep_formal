"""Check a frozen scalar OU filter by conditioning each full observation prefix.

Use the frozen GNN environment and the FEP fixture from the two commits in
README.md. The output directory must be new. No repository file is changed.
"""

import argparse
import hashlib
import importlib.metadata
import importlib.util
import json
import math
import os
import platform
import subprocess
import sys
from decimal import Decimal as D
from decimal import getcontext
from pathlib import Path

EXPECTED = "07f34e713d5dff0addf17af90c45eb2cab925ee18a0d6b5b34b98a744519c8d0"
TOL = 1e-12
CASES = {
    "stationary": ("0", "1", ["1", "-1", "0", "2", "-0.5", "0"]),
    "displaced": ("2", "4", ["0", "2", "-1", "0.5", "1", "-1"]),
    "concentrated": ("-1", "0.125", ["0.2", "-0.25", "0.75", "0", "-1", "1"]),
    "impulse": ("0", "1", ["4", "0", "0", "0", "0", "0"]),
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(test, description):
    if not test:
        raise ValueError(description)


def solve(matrix, rhs):
    """Eliminate one column at a time, pivoting on the largest remaining entry."""
    aug = [list(row) + [b] for row, b in zip(matrix, rhs, strict=True)]
    n = len(aug)
    for j in range(n):
        k = max(range(j, n), key=lambda i: abs(aug[i][j]))
        aug[k], aug[j] = aug[j], aug[k]
        pivot = aug[j][j]
        require(pivot != 0, "singular observation covariance")
        aug[j] = [x / pivot for x in aug[j]]
        for i in range(n):
            if i != j:
                m = aug[i][j]
                aug[i] = [x - m * y for x, y in zip(aug[i], aug[j], strict=True)]
    return [row[-1] for row in aug]


def condition(m0, v0, observations):
    """Direct Gaussian conditioning. No recursive predictions or updates."""
    ix = range(len(observations))
    mean = [m0 * D(-i).exp() for i in ix]
    cov = [[D(-abs(i - j)).exp() + (v0 - 1) * D(-i - j).exp() for j in ix] for i in ix]
    obs = [[cov[i][j] + int(i == j) for j in ix] for i in ix]
    weights = solve(obs, cov[-1])
    m = mean[-1] + sum(weights[i] * (observations[i] - mean[i]) for i in ix)
    v = cov[-1][-1] - sum(weights[i] * cov[-1][i] for i in ix)
    require(v > 0, "nonpositive conditional variance")
    return m, v


def loss(approximation, target):
    """VFE(q) - VFE(p) in nats at fixed data and predictive prior."""
    a, b = approximation
    m, v = map(float, target)
    require(b > 0 and v > 0, "invalid covariance")
    return 0.5 * (math.log(v / b) + (b + (a - m) ** 2) / v - 1)


def run_file(path, out):
    runs = []
    for n in (1, 2):
        root = out / f"run-{n}"
        root.mkdir()
        proc = subprocess.run(
            [sys.executable, "-I", "-B", str(path)],
            env={**os.environ, "GNN_OUTPUT_DIR": str(root)},
            cwd=root,
            check=False,
            capture_output=True,
            timeout=180,
            stdin=subprocess.DEVNULL,
        )
        for stream in ("stdout", "stderr"):
            (root / f"{stream}.txt").write_bytes(getattr(proc, stream))
        proc.check_returncode()
        data = json.loads((root / "simulation_results.json").read_text())
        require(
            data["generated_script_sha256"] == EXPECTED, "generated runner identity"
        )
        require(
            data["num_timesteps"] == 1 and data["random_seed"] == 42, "baseline shape"
        )
        require(
            data["dtype"] == "float64" and data["validation"]["all_valid"],
            "baseline validation",
        )
        require(
            data["control_mode"] == "passive" and data["controls"] == [[0.0]], "control"
        )
        y = data["observations_continuous"][0][0]
        x = data["true_states_continuous"][0][0]
        expected = (y / 2, 0.5, abs(x - y / 2))
        actual = (
            data["beliefs"][0][0],
            data["posterior_cov"][0][0][0],
            data["rmse_vs_true"],
        )
        require(
            all(abs(a - b) < TOL for a, b in zip(expected, actual, strict=True)),
            "one-step check",
        )
        del data["execution_time_seconds"]
        runs.append(data)
    require(runs[0] == runs[1], "repeated outputs differ")
    return runs[0]


def probes(runner):
    arr = runner.arr
    inputs = [arr(x) for x in (runner.F_RAW, runner.H_RAW, runner.Q_RAW, runner.R_RAW)]
    results = []
    for name, (m, v, strings) in CASES.items():
        observations = list(map(D, strings))
        state = arr([float(m)]), arr([[float(v)]])
        control = state
        for i, y in enumerate(observations):
            args = (arr([float(y)]), *inputs, arr([0.0]))
            state = runner.kalman_step(*state, *args, first=i == 0)
            control = runner.kalman_step(*control, *args, first=True)
            post = float(state[0][0]), float(state[1][0, 0])
            naive = float(control[0][0]), float(control[1][0, 0])
            ref = condition(D(m), D(v), observations[: i + 1])
            errors = [
                abs(float(D.from_float(a) - b)) for a, b in zip(post, ref, strict=True)
            ]
            require(
                all(e < TOL for e in errors),
                f"{name}/{i} disagrees with joint conditioning",
            )
            gap = loss(naive, ref)
            require(
                math.isfinite(gap) and gap >= -TOL and post[1] > 0, "numerical domain"
            )
            if i == 0:
                require(naive == post and abs(gap) < TOL, "initial prior control")
            results.append(
                {
                    "case": name,
                    "index": i,
                    "observation": float(y),
                    "mean": post[0],
                    "variance": post[1],
                    "target_mean": str(ref[0]),
                    "target_variance": str(ref[1]),
                    "mean_error": errors[0],
                    "variance_error": errors[1],
                    "no_prediction_mean": naive[0],
                    "no_prediction_variance": naive[1],
                    "no_prediction_excess_nats": gap,
                }
            )
    require(
        all(x["no_prediction_excess_nats"] > TOL for x in results if x["index"]),
        "insensitive control",
    )
    return results


def main():
    getcontext().prec = 75
    parser = argparse.ArgumentParser()
    parser.add_argument("runner", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    source, out = args.runner.resolve(), args.output.resolve()
    require(sha(source) == EXPECTED, "wrong runner bytes")
    out.mkdir(parents=True, exist_ok=False)
    os.environ.update(
        JAX_PLATFORMS="cpu",
        JAX_ENABLE_X64="true",
        OMP_NUM_THREADS="1",
        OPENBLAS_NUM_THREADS="1",
    )
    meta = {
        "script_sha256": sha(Path(__file__)),
        "runner_sha256": sha(source),
        "source": source.name,
        "python": sys.version,
        "binary_sha256": sha(Path(sys.executable)),
        "machine": platform.machine(),
        "system": platform.system(),
        "versions": {
            k: importlib.metadata.version(k)
            for k in ("jax", "jaxlib", "numpy", "scipy", "ml_dtypes", "opt_einsum")
        },
    }
    (out / "environment.json").write_text(json.dumps(meta, indent=2) + "\n")
    baseline = run_file(source, out)
    spec = importlib.util.spec_from_file_location("scalar_ou", source)
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    require(
        runner.jax.default_backend() == "cpu" and runner.jax.config.x64_enabled,
        "backend",
    )
    results = probes(runner)
    require(sha(source) == EXPECTED, "runner drift")
    summary = {
        "cases": CASES,
        "observations": len(results),
        "predictions": sum(x["index"] > 0 for x in results),
        "tolerance": TOL,
        "max_mean_error": max(x["mean_error"] for x in results),
        "max_variance_error": max(x["variance_error"] for x in results),
        "peak_control_gap_nats": max(x["no_prediction_excess_nats"] for x in results),
        "runner_sha256": EXPECTED,
        "baseline_observation": baseline["observations_continuous"][0][0],
        "baseline_mean": baseline["beliefs"][0][0],
        "baseline_variance": baseline["posterior_cov"][0][0][0],
        "baseline_runs": 2,
    }
    (out / "results.json").write_text(
        json.dumps({"summary": summary, "results": results}, indent=2, allow_nan=False)
        + "\n"
    )
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
