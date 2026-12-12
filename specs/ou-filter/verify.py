"""Independently verify the saved scalar OU probes using only Python's standard library.

Run from the kit directory with
    python3 -I -B verify.py results.json

The JSON report goes to standard output. This check reads the recorded probes,
does not import the runner, and does not regenerate observations.
"""

import argparse
import hashlib
import json
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction
from pathlib import Path


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def reported(row, name):
    """Recover the exact binary64 number represented by a JSON numeric field."""
    value = D.from_float(float(row[name]))
    require(value.is_finite(), f"nonfinite {name}")
    return value


def energy(mean, variance, prior_mean, prior_variance, y):
    """E_q[log q - log prior - log likelihood], up to a shared additive constant.

    The noise variance is one. The omitted constant is (log(2*pi) - 1)/2.
    Both trial beliefs are scored against the *same* dynamic predictive prior.
    """
    prior_term = (variance + (mean - prior_mean) ** 2) / prior_variance
    observation_term = variance + (y - mean) ** 2
    entropy_term = (prior_variance / variance).ln()
    return (prior_term + observation_term + entropy_term) / 2


def check_residuals(data):
    """Recover binary64 variance values, then use rational arithmetic throughout."""
    # The exact dyadics in Q7 generated/probe.lean, independent of the JAX run.
    decay = Fraction(828390857088487, 2251799813685248)
    noise = Fraction(7788207392432013, 9007199254740992)
    tolerance = Fraction(1, 10**16)
    priors = {
        "stationary": Fraction(1),
        "displaced": Fraction(4),
        "concentrated": Fraction(1, 8),
        "impulse": Fraction(1),
    }
    cases = data["summary"]["cases"]
    rows = data["results"]
    if set(cases) != set(priors) or len(rows) != 24:
        raise ValueError("Expected four named cases and 24 variance records")
    initial = []
    transitions = []
    for case, prior in priors.items():
        if Fraction(cases[case][1]) != prior:
            raise ValueError(f"Unexpected initial variance for {case}")
        samples = [row for row in rows if row["case"] == case]
        if [row["index"] for row in samples] != list(range(6)):
            raise ValueError(f"Expected indices 0 through 5 for {case}")
        predicted = prior
        for index, row in enumerate(samples):
            observed = Fraction.from_float(float(row["variance"]))
            if not 0 <= observed <= 1:
                raise ValueError(f"Variance outside [0, 1] at {case}[{index}]")
            residual = abs(predicted / (1 + predicted) - observed)
            if residual > tolerance:
                raise ValueError(f"Excess variance residual at {case}[{index}]")
            (transitions if index else initial).append(residual)
            # Restart from the recorded posterior, isolating this step's error.
            predicted = decay**2 * observed + noise
    return {
        "initial_checks": len(initial),
        "transition_checks": len(transitions),
        "max_initial_residual": str(max(initial)),
        "max_transition_residual": str(max(transitions)),
        "local_tolerance": str(tolerance),
        "posterior_bound": str(Fraction(11, 10**17)),
        "theorem": "OUVariance.Q7.record_bound",
    }


def verify(data):
    with localcontext() as context:
        context.prec = 95
        return _verify(data)


def _verify(data):
    summary = data["summary"]
    cases, rows = summary["cases"], data["results"]
    require(len(cases) == 4 and len(rows) == 24, "expected four six-step cases")
    require(summary["tolerance"] == 1e-12, "unexpected comparison tolerance")
    # The checker owns the comparison design independently of the runner.
    encoded = json.dumps(cases, sort_keys=True, separators=(",", ":")).encode()
    require(
        hashlib.sha256(encoded).hexdigest()
        == "c1afc2da6c643c0a3e786b60bb017d0d3fd6576c161b7a23568c5bb08984eeb5",
        "input design",
    )
    require(
        summary["runner_sha256"]
        == "07f34e713d5dff0addf17af90c45eb2cab925ee18a0d6b5b34b98a744519c8d0",
        "runner identity",
    )
    require(
        summary["baseline_runs"] == 2
        and abs(summary["baseline_observation"] - 1.0590271662872408) < 1e-12
        and abs(summary["baseline_mean"] - summary["baseline_observation"] / 2) < 1e-12
        and abs(summary["baseline_variance"] - 0.5) < 1e-12,
        "one-step update",
    )
    tolerance = D("1e-12")
    alpha = D(-1).exp()
    process_variance = 1 - alpha**2
    residuals = check_residuals(data)
    maxima = {}
    gaps = []

    def compare(name, actual, expected, limit=tolerance):
        error = abs(actual - expected)
        require(error < limit, f"{name} error {error} at {case}[{i}]")
        maxima[name] = max(maxima.get(name, D(0)), error)

    for case, (m0, v0, values) in cases.items():
        samples = [row for row in rows if row["case"] == case]
        require(len(samples) == len(values) == 6, f"case length for {case}")
        u, p = D(m0), D(v0)
        require(p > 0, f"initial variance for {case}")
        observation_sum = D(0)
        for i, (raw, row) in enumerate(zip(values, samples, strict=True)):
            y = D(raw)
            require(row["index"] == i and row["observation"] == float(y), "input order")
            # Scalar Bayesian update in precision coordinates. Prediction comes
            # after the update so the first observation sees the original prior.
            v = 1 / (1 / p + 1)
            m = v * (u / p + y)
            compare("joint_mean", D(row["target_mean"]), m, D("1e-68"))
            compare("joint_variance", D(row["target_variance"]), v, D("1e-68"))
            estimate = reported(row, "mean")
            variance = reported(row, "variance")
            require(variance > 0, "posterior variance")
            compare("runner_mean", estimate, m)
            compare("runner_variance", variance, v)
            require(
                row["mean_error"] == float(abs(estimate - D(row["target_mean"])))
                and row["variance_error"]
                == float(abs(variance - D(row["target_variance"]))),
                "stored absolute error",
            )

            # Skipping every prediction reuses a single static latent variable.
            # Its posterior is available directly from the observation sum.
            observation_sum += y
            b = 1 / (1 / D(v0) + i + 1)
            a = b * (D(m0) / D(v0) + observation_sum)
            compare("static_mean", reported(row, "no_prediction_mean"), a)
            compare("static_variance", reported(row, "no_prediction_variance"), b)
            gap = energy(a, b, u, p, y) - energy(m, v, u, p, y)
            compare("excess_nats", reported(row, "no_prediction_excess_nats"), gap)
            if i == 0:
                require(abs(gap) < D("1e-68"), "first update must agree")
            else:
                require(gap > tolerance, "prediction control did not separate")
                gaps.append((gap, case, i))
            u, p = alpha * m, alpha**2 * v + process_variance

    require(summary["observations"] == len(rows), "observation count")
    require(summary["predictions"] == len(gaps) == 20, "prediction count")
    for field, key in (
        ("max_mean_error", "mean_error"),
        ("max_variance_error", "variance_error"),
        ("peak_control_gap_nats", "no_prediction_excess_nats"),
    ):
        require(summary[field] == max(row[key] for row in rows), f"summary {field}")

    def describe(item):
        gap, case_name, index = item
        return {"case": case_name, "zero_based_index": index, "nats": float(gap)}

    return {
        "verified": True,
        "variance_certificate": residuals,
        "scope": "Current-state filtering on the saved scalar OU prefixes with zero control.",
        "decimal_precision": 95,
        "cases": len(cases),
        "observations": len(rows),
        "post_initial_predictions": len(gaps),
        "max_absolute_discrepancy": {k: float(v) for k, v in maxima.items()},
        "minimum_post_initial_excess": describe(min(gaps)),
        "maximum_post_initial_excess": describe(max(gaps)),
    }


def unique_keys(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "results",
        type=Path,
        nargs="?",
        default=Path(__file__).with_name("results.json"),
    )
    parser.add_argument(
        "--html", type=Path, help="Write the verified interactive study to a new file"
    )
    args = parser.parse_args()
    source = args.results.read_bytes()
    data = json.loads(source, object_pairs_hook=unique_keys)
    report = verify(data)
    if args.html:
        template = (
            Path(__file__).with_name("filter.html.in").read_text(encoding="utf-8")
        )
        require(template.count("__STUDY__") == 1, "template")
        serialized = json.dumps(data, allow_nan=False).replace("<", "\\u003c")
        with args.html.open("x", encoding="utf-8") as stream:
            stream.write(template.replace("__STUDY__", serialized))
    report["results_sha256"] = hashlib.sha256(source).hexdigest()
    report["checker_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(report, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
