"""Compile the selector proof under the repository pins and audit every theorem."""

import hashlib
import json
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean"
SOURCES = (
    "Continuity.lean",
    "HiddenTransition.lean",
    "SelectorMargin.lean",
    "SelectorExample.lean",
)
REQUIRED = {
    "certificate",
    "minimax",
    "possible",
    "contact",
    "uniform",
    "uniformSpan",
    "spanRange",
    "scientific",
    "selector",
    "coin",
    "coinUniform",
    "forecasts",
    "ambiguities",
    "logBounds",
    "pairOptima",
    "jointOptimum",
    "threshold",
    "obstruction",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def pins():
    manifest = json.loads((LEAN / "lake-manifest.json").read_bytes())
    revision = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    checkout = LEAN / manifest["packagesDir"] / "mathlib"
    actual = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=checkout, text=True
    ).strip()
    version = subprocess.check_output(
        ["lake", "env", "lean", "--version"], cwd=LEAN, text=True
    ).strip()
    pin = (LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if actual != revision or not version.startswith(f"Lean (version {pin},"):
        raise ValueError("Unexpected compiler or Mathlib checkout")
    return version, revision


def verify():
    version, revision = pins()
    sources = {name: (HERE / name).read_bytes() for name in SOURCES}
    source = "\n".join(sources[name].decode() for name in SOURCES[2:])
    names = re.findall(r"^theorem\s+(\w+)", source, re.MULTILINE)
    if not REQUIRED.issubset(names) or len(names) != len(set(names)):
        raise ValueError("Missing or repeated selector theorems")
    with TemporaryDirectory(prefix="selector-margin-") as tmp:
        # Rebuild the supplement and all local imports. Avoid stale .olean files.
        audit = "import SelectorExample\n" + "".join(
            f"#print axioms SelectorMargin.{name}\n" for name in names
        )
        for name, data in [*sources.items(), ("Audit.lean", audit.encode())]:
            path = Path(tmp) / name
            path.write_bytes(data)
            proc = subprocess.run(
                [
                    "lake",
                    "env",
                    "lean",
                    "-DwarningAsError=true",
                    "-R",
                    tmp,
                    "-o",
                    str(path.with_suffix(".olean")),
                    str(path),
                ],
                cwd=LEAN,
                env={**os.environ, "LEAN_PATH": tmp},
                capture_output=True,
                text=True,
                timeout=300,
                check=False,
            )
            if proc.returncode:
                raise RuntimeError(proc.stdout + proc.stderr)
        reports = re.findall(
            r"^'SelectorMargin\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
            proc.stdout,
            re.MULTILINE,
        )
        deps = {k: sorted(v.replace(",", " ").split()) for k, v in reports}
        if set(deps) != set(names) or len(reports) != len(names):
            raise ValueError(f"Incomplete axiom inventory: {proc.stdout}")
        if any(set(a) - ALLOWED for a in deps.values()):
            raise ValueError(f"Unexpected axiom dependency: {deps}")
    sources[Path(__file__).name] = Path(__file__).read_bytes()
    return {
        "lean": version,
        "mathlib": revision,
        "sha256": {name: hashlib.sha256(v).hexdigest() for name, v in sources.items()},
        "dependencies": deps,
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
