"""Validate the Homeward transcription, then optionally compile and mutate it."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

from homeward_models import LEAN, REFERENCE, render

WORKSPACE = LEAN.parents[2] / "lean"
MUTATIONS = {
    "wrong_odor_scale": ("[(4,1), (1,3), (2,1)]", "[(4,1), (1,2), (2,1)]"),
    "wrong_support": ("↔ 9 ≤ i.val", "↔ 10 ≤ i.val"),
    "wrong_reversal": ("y.getD 17 0 = 48", "y.getD 17 0 = 24"),
    "wrong_reference_posterior": ("= 18 * evidence", "= 17 * evidence"),
    "wrong_odor_evidence": ("uninformativeOdor 38", "uninformativeOdor 39"),
    "wrong_habit": (
        "uniformHabit.habits = [2,2,2,2]",
        "uniformHabit.habits = [1,1,4,2]",
    ),
    "false_closure": ("targets noUpstream.motion 0 =", "targets reference.motion 0 ="),
    "swapped_agent_process": ("[(0,2),(1,2)] ∧", "[(0,4)] ∧"),
    "wrong_home": ("(v := 24) h12", "(v := 25) h12"),
}
REQUIRED = {
    "same_posterior_iff_proportional",
    "initial_cue_partition",
    "initial_posteriors",
    "equal_evidence_reversal",
    "reference_valid",
    "odor_valid",
    "habit_valid",
    "blocked_valid",
    "habit_uniform",
    "odor_independent",
    "odor_preserves_habitat",
    "upstream_at_sea",
    "blocked_never_home",
    "home_from_sea",
    "home_from_prior",
    "reference_bayes",
    "odor_bayes",
    "habit_bayes",
    "blocked_bayes",
    "reference_path",
    "odor_path",
    "habit_path",
    "outlet_path",
}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def run_lean(source: str) -> subprocess.CompletedProcess:
    return subprocess.run(
        ["lean", "-DwarningAsError=true", "--stdin"],
        cwd=WORKSPACE,
        text=True,
        input=source,
        capture_output=True,
        timeout=120,
        check=False,
    )


def audit(text: str, names: list[str]) -> dict:
    lines = text.splitlines()
    if len(lines) != len(names):
        raise ValueError(f"unexpected Lean output: {text[:300]}")
    result = {}
    for name, line in zip(names, lines, strict=True):
        match = re.fullmatch(
            rf"'Homeward\.{name}' (?:does not depend on any axioms|depends on axioms: \[(.+)\])",
            line,
        )
        if not match:
            raise ValueError(f"missing axiom audit for {name}")
        axioms = match[1].split(", ") if match[1] else []
        if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"unexpected axiom in {name}")
        result[name] = axioms
    return result


def verify(compile_source: bool) -> dict:
    source = render()
    if LEAN.read_bytes() != source.encode():
        raise ValueError("Lean transcription differs from the four exact tables")
    names = re.findall(r"^theorem (\w+)", source, re.MULTILINE)
    if REQUIRED - set(names) or re.search(
        r"\b(?:axiom|sorry|admit|native_decide)\b", source
    ):
        raise ValueError("missing theorem or unsupported proof primitive")
    paths = [
        LEAN,
        LEAN.with_name("homeward_models.py"),
        Path(__file__),
        WORKSPACE / "lean-toolchain",
        REFERENCE / "smith_river_homing.geo-infer.json",
    ]
    report = {
        "schema_version": "fep-formal/homeward-native/1",
        "files": {p.name: digest(p.read_bytes()) for p in paths},
        "scope": "Four exact finite models, all initial cue comparisons, altered prior and movement support",
        "compiled": False,
    }
    if not compile_source:
        return report
    compiler = subprocess.check_output(
        ["lean", "--version"], cwd=WORKSPACE, text=True
    ).strip()
    version = (WORKSPACE / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not compiler.startswith(f"Lean (version {version},"):
        raise ValueError("compiler differs from the pinned Lean toolchain")
    commands = "".join(f"#print axioms Homeward.{name}\n" for name in names)
    checked = run_lean(source + commands)
    if checked.returncode or checked.stderr:
        raise ValueError((checked.stdout + checked.stderr)[:1000])
    axioms = audit(checked.stdout, names)
    rejected = {}
    for name, (old, new) in MUTATIONS.items():
        if source.count(old) != 1:
            raise ValueError(f"ambiguous mutation {name}")
        mutated = source.replace(old, new)
        result = run_lean(mutated)
        if result.returncode != 1 or "Tactic `decide` proved" not in result.stdout:
            raise ValueError(
                f"{name} did not produce the expected rejection: {result.stdout[:300]}"
            )
        rejected[name] = {
            "input_sha256": digest(mutated.encode()),
            "exit": result.returncode,
            "diagnostic_sha256": digest(result.stdout.encode()),
        }
    return dict(
        report, compiled=True, compiler=compiler, axioms=axioms, rejected=rejected
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--compile", action="store_true")
    mode.add_argument(
        "--check", type=Path, help="Recompile and compare a retained native receipt"
    )
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    if args.receipt and not args.compile:
        parser.error("a native receipt requires --compile")
    content = (
        json.dumps(verify(args.compile or bool(args.check)), indent=2, sort_keys=True)
        + "\n"
    )
    if args.check and args.check.read_bytes() != content.encode():
        parser.error("retained receipt differs from the fresh build")
    if args.receipt:
        with args.receipt.open("x", encoding="utf-8") as stream:
            stream.write(content)
    print(content, end="")
