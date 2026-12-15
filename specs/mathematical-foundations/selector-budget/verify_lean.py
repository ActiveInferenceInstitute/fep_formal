"""Compile the selector budget and sensor against pinned dependencies and audit every new declaration."""

import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
DEPENDENCIES = HERE.parent
BASE = "a1088835807114d014fa5dc8752d8747805d4485"
PIN = "leanprover/lean4:v4.37.0"
MATHLIB = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"
EXPECTED = {
    "lakefile.lean": "92bcb2a179b29e7ceedc371d90750d7d1943435064383b5355c86a73a9c6bb37",
    "lean-toolchain": "32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e",
    "lake-manifest.json": "a8a5970d08416e6bfc416c01498a751249b1bbc2facee3346c09a75be243d59a",
    "FepSketches/finite_probability.lean": "5e56d40d623ac93653c89f0fa9e2502ecd7207f0dfc06a4afe97ed999eea45b2",
    "FepSketches/finite_information.lean": "91bbd43b29d34f3db4a8e979a41a8a6f17ba39af75e58f1b3ac4c90c699207ec",
    "Continuity.lean": "74b9e852c5f597f31f3d9658b06caf1c46b13651ec104ef8d05b77cf4cf164e8",
    "HiddenTransition.lean": "f993f42353e51273f784080181de1e7dda69ba38cce51d38f5446e67c877c0e6",
    "SelectorMargin.lean": "4607d9c2eb78c9f90f777fe33aca7647054a53be739a4d554897695a55b4821e",
    "SelectorExample.lean": "ffeb2aab55f0ab4331d516e32b62a0de0fee1888309608399c8a0e952adae9cc",
    "Frontier.lean": "1cb3f39fe7adb4059608915c6b3da030bbc626ac35a8309965a5fa13c3eb8248",
    "SelectorSensor.lean": "866cc9eb8d16c50f0faa6fdac17a6dfd85fb0e2e4ccb58378c696f04e43aab75",
}
DECLARATIONS = [
    "Mode",
    "channel",
    "P",
    "Q",
    "pick",
    "policy",
    "x",
    "z",
    "y",
    "logits",
    "model",
    "transitions",
    "predictions",
    "expectedAmbiguity",
    "J",
    "sign",
    "level",
    "entropyGaps",
    "ambiguityGaps",
    "scoreTerms",
    "baselines",
    "logSigns",
    "oppositeLevels",
    "cap",
    "threshold",
    "margin",
    "increment",
    "thresholds",
    "differences",
    "commonFormula",
    "witness",
    "optimal",
    "curve",
    "scientificOptimum",
    "matchOnlyMidpoint",
    "risingPart",
    "plateau",
    "onset",
    "clearSigns",
    "clearStrict",
    "noisyNegative",
    "noisyObstruction",
    "noisyNever",
    "clearPhysical",
    "tie",
    "entropyControl",
    "optimizerIff",
    "dualWitness",
    "thresholdWitness",
    "distinguishingScore",
    "differentFromCoin",
    "marginContrast",
]
THEOREMS = [
    "transitions",
    "predictions",
    "expectedAmbiguity",
    "entropyGaps",
    "ambiguityGaps",
    "scoreTerms",
    "baselines",
    "logSigns",
    "oppositeLevels",
    "thresholds",
    "differences",
    "commonFormula",
    "witness",
    "optimal",
    "curve",
    "scientificOptimum",
    "matchOnlyMidpoint",
    "risingPart",
    "plateau",
    "onset",
    "clearSigns",
    "clearStrict",
    "noisyNegative",
    "noisyObstruction",
    "noisyNever",
    "clearPhysical",
    "tie",
    "entropyControl",
    "optimizerIff",
    "dualWitness",
    "thresholdWitness",
    "distinguishingScore",
    "differentFromCoin",
    "marginContrast",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(argv, cwd, env):
    proc = subprocess.run(
        argv,
        cwd=cwd,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=300,
        check=False,
    )
    if proc.returncode:
        raise RuntimeError(proc.stdout)
    return proc.stdout


def verify(root, lean):
    env = {**os.environ, "ELAN_TOOLCHAIN": PIN, "LEAN_NUM_THREADS": "2"}
    inputs = {}
    hashes = {}
    for name, expected in EXPECTED.items():
        if name.endswith(".lean") and name != "lakefile.lean" and "/" not in name:
            folder = DEPENDENCIES
        else:
            folder = root
        data = (folder / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f"changed dependency: {name}")
        hashes[name] = expected
        if name != "lakefile.lean" and name.endswith(".lean"):
            inputs[name] = data
    manifest = json.loads((root / "lake-manifest.json").read_bytes())
    packages = root / manifest["packagesDir"]
    library_paths = []
    revisions = {}
    for item in manifest["packages"]:
        folder = packages / item["name"]
        actual = run(["git", "rev-parse", "HEAD"], folder, env).strip()
        if actual != item["rev"]:
            raise ValueError(f"changed package revision: {item['name']}")
        revisions[item["name"]] = actual
        library_paths.append(str((folder / ".lake/build/lib/lean").resolve()))
    if revisions["mathlib"] != MATHLIB:
        raise ValueError("Mathlib pin mismatch")
    frontier = re.findall(
        r"^theorem\s+(\w+)", inputs["Frontier.lean"].decode(), re.MULTILINE
    )
    sensor = inputs["SelectorSensor.lean"].decode()
    declarations = re.findall(
        r"^(?:theorem|def|inductive)\s+(\w+)", sensor, re.MULTILINE
    )
    theorems = re.findall(r"^theorem\s+(\w+)", sensor, re.MULTILINE)
    if len(frontier) != 47 or declarations != DECLARATIONS or theorems != THEOREMS:
        raise ValueError("declaration inventory changed")
    names = ["Frontier." + name for name in frontier] + [
        "SelectorSensor." + name for name in declarations
    ]
    if len(set(names)) != len(names):
        raise ValueError("repeated declaration")
    audit = "import SelectorSensor\n" + "".join(
        f"#print axioms {name}\n" for name in names
    )
    inputs["Audit.lean"] = audit.encode()
    inputs["Types.lean"] = (
        "import SelectorSensor\n" + "".join(f"#check {name}\n" for name in names)
    ).encode()
    with TemporaryDirectory(prefix="selector-sensor-") as tmp:
        tmp = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join([str(tmp), *library_paths])
        version = run([lean, "--version"], tmp, env).strip()
        if not re.fullmatch(
            r"Lean \(version 4\.37\.0, [^,]+, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release\)",
            version,
        ):
            raise ValueError(f"unexpected compiler: {version}")
        logs = {}
        for name, data in inputs.items():
            file = tmp / name
            file.parent.mkdir(exist_ok=True)
            file.write_bytes(data)
            hashes[name] = hashlib.sha256(data).hexdigest()
            logs[name] = run(
                [
                    lean,
                    "-DwarningAsError=true",
                    "-R",
                    str(tmp),
                    "-o",
                    str(file.with_suffix(".olean")),
                    str(file),
                ],
                tmp,
                env,
            )
    if (
        re.findall(
            r"^((?:SelectorSensor|Frontier)\.\w+)", logs["Types.lean"], re.MULTILINE
        )
        != names
    ):
        raise ValueError("incomplete type audit")
    reports = re.findall(
        r"^'((?:SelectorSensor|Frontier)\.\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
        logs["Audit.lean"],
        re.MULTILINE,
    )
    dependencies = {k: sorted(v.replace(",", " ").split()) for k, v in reports}
    if len(reports) != len(names) or set(dependencies) != set(names):
        raise ValueError("incomplete axiom audit")
    if any(set(deps) - ALLOWED for deps in dependencies.values()):
        raise ValueError("unexpected axioms")
    if logs["Types.lean"] != (HERE / "lean-types.txt").read_text():
        raise ValueError("printed Lean types differ from the reviewed statements")
    # Pair the reviewed statements by name. Their hypotheses differ in
    # representation and witness packaging, as explained in the guide.
    coq = json.loads((HERE.parent / "selector-coq" / "Frontier.json").read_bytes())
    pairs = {}
    for name, statement in coq.items():
        pattern = rf"^Frontier\.{re.escape(name)}(?=[. :]).*?(?=^\w+\.\w+|\Z)"
        matching = re.findall(pattern, logs["Types.lean"], re.MULTILINE | re.DOTALL)
        if len(matching) != 1 or name not in frontier:
            raise ValueError(f"unmatched public theorem {name}")
        pairs[name] = {"Lean": matching[0].strip(), "Coq": statement}
    if len(pairs) != 17:
        raise ValueError("incomplete comparison index")
    hashes[Path(__file__).name] = hashlib.sha256(
        Path(__file__).read_bytes()
    ).hexdigest()
    return {
        "base": BASE,
        "lean": version,
        "revisions": revisions,
        "sha256": hashes,
        "order": list(inputs),
        "theorems": {"Frontier": frontier, "SelectorSensor": theorems},
        "declarations": names,
        "comparison": pairs,
        "type_queries": inputs["Types.lean"].decode(),
        "dependencies": dependencies,
        "audit": audit,
        "axioms": logs["Audit.lean"],
        "types": logs["Types.lean"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean-root",
        default=HERE.parents[2] / "lean",
        type=Path,
        help="FEP Formal lean directory with pinned Mathlib",
    )
    parser.add_argument("--lean", default="lean", help="Lean executable")
    args = parser.parse_args()
    print(
        json.dumps(
            verify(args.lean_root.resolve(), args.lean), indent=2, sort_keys=True
        )
    )
