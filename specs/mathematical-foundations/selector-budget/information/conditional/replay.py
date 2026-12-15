"""Check the conditional first-improvement theorem against the pinned jsCoq library."""

import importlib.util
import json
import re
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent


def verify():
    location = HERE.parents[2] / "selector-coq/replay.py"
    spec = importlib.util.spec_from_file_location("selector_coq", location)
    if not spec or not spec.loader:
        raise ImportError(location)
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    exe, version, package = replay.engine()
    source = (HERE / "Threshold.v").read_text(encoding="utf-8")
    if (
        re.search(
            r"\b(?:admit|Admitted|Axiom|Abort|Conjecture|Parameter|Hypothesis)\b",
            source,
        )
        or source.count("Qed.") != 2
    ):
        raise ValueError("Unexpected proof inventory")
    result = replay.execute(exe, package, source)
    if result.returncode or any(
        tag in result.stdout
        for tag in ("[Error]", "[Anomaly]", "[Exception]", "Aborted.")
    ):
        raise ValueError(result.stdout[-1200:])
    signature = re.search(
        r"\[Notice\] strict_cutoff\s+:\s*(.*?)\n----+", result.stdout, re.DOTALL
    )
    if not signature:
        raise ValueError("Missing theorem statement")
    report = {
        "jscoq": version,
        "library_sha256": replay.LIBRARY,
        "source_sha256": sha256(source.encode()).hexdigest(),
        "type": " ".join(signature[1].split()),
        "dependencies": replay.dependencies(result.stdout, ["strict_cutoff"]),
        "warnings": sorted(
            set(re.findall(r"^\[Warning\].*$", result.stdout, re.MULTILINE))
        ),
        "rejected": [],
    }
    for name, before, after, error in [
        ("accept_equality", "j+2*k)<L).", "j+2*k)<=L).", "No such assumption."),
        ("drop_positive_witness", "0<z<1/2 ->", "0<z<1/2 -> z=0 ->", "In environment"),
    ]:
        if source.count(before) != 1:
            raise ValueError(name)
        trial = replay.execute(exe, package, source.replace(before, after))
        if (
            not trial.returncode
            or (
                name == "drop_positive_witness"
                and 'The term "lower" has type "z = 0 ->' not in trial.stdout
            )
            or "[Error] " + error not in trial.stdout
            or any(
                line != error
                for line in re.findall(
                    r"^\[Exception\] (.+)$", trial.stdout, re.MULTILINE
                )
            )
            or any(tag in trial.stdout for tag in ("[Anomaly]", "Syntax error"))
        ):
            raise ValueError((name, trial.stdout[-1200:]))
        report["rejected"].append(name)
    return report


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
