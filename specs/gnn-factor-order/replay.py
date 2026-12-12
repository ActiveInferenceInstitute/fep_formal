"""Recompile the factorized module and audit the factor-axis results."""

import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

SOURCE = "gnn_denotation_factorized"
SOURCE_HASH = "b6a9c76b0758750c14af7ac287c6c54dfac6fc52f767afdd8f30abdeb0dbdf4d"
MANIFEST_HASH = "2697ffddd1e028c0452543c172356302f33b0e18cfb38208a1dca1bb281458d1"
KIT = Path(__file__).resolve().parent


def output(*args, cwd, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, reason):
    if not condition:
        raise SystemExit(reason)


def audit(report):
    """Check the executable controls, every named theorem and its dependencies."""
    controls, _, proofs = report.partition("\n")
    require(
        controls == "[true, true, false, false, false]", "Unexpected axis decisions"
    )
    examples = re.findall(r"^example ", (KIT / "Audit.lean").read_text(), re.MULTILINE)
    require(len(examples) == 13, "Missing consumer examples")
    names = re.findall(
        r"^#print axioms (\S+)$", (KIT / "Audit.lean").read_text(), re.MULTILINE
    )
    declared = re.findall(
        r"^theorem (\S+)",
        "\n".join(
            (KIT / f).read_text() for f in ("FactorAxes.lean", "Representations.lean")
        ),
        re.MULTILINE,
    )
    require(
        len(declared) == len(set(names)) == len(names) == 36, "Unexpected theorem count"
    )
    require(
        all(n.endswith("." + d) for n, d in zip(names, declared, strict=True)),
        "Audit order",
    )
    records = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", proofs)
    require([name for name, _ in records] == names, "Unmatched audit declaration")
    for name, axioms in records:
        deps = {item.strip() for item in axioms.split(",")}
        require(
            deps <= {"propext", "Classical.choice", "Quot.sound"}, f"{name} uses {deps}"
        )
    print(report)
    print(
        f"PASS  {len(names)} theorem audits, 5 executable decisions, 13 consumer examples"
    )


def replay(repo):
    lib = repo / "lean"
    canonical = repo / f"src/fep_formal/formal/{SOURCE}.lean"
    projection = lib / f"FepSketches/{SOURCE}.lean"
    manifest = lib / "lake-manifest.json"
    custody = repo / "specs/gnn-bridge-w2-source-custody/source-pin.json"
    record = json.loads(custody.read_text(encoding="utf-8"))["fep_lean"]
    require(
        record["owners"][canonical.relative_to(repo).as_posix()] == SOURCE_HASH,
        "Mismatch between the imported module and W2",
    )
    require(
        digest(canonical) == digest(projection) == SOURCE_HASH,
        "Unexpected module source",
    )
    require(digest(manifest) == MANIFEST_HASH, "Unexpected Lake manifest")
    pin = (lib / "lean-toolchain").read_text().strip()
    require(pin == "leanprover/lean4:v4.36.0", "Unexpected compiler pin")
    env = dict(os.environ, ELAN_TOOLCHAIN=pin)
    compiler = output("elan", "which", "lean", cwd=lib, env=env)
    version = output(compiler, "--version", cwd=lib, env=env)
    require("version 4.36.0," in version, "Unexpected compiler")
    print(version)
    print("FEP_Formal", output("git", "rev-parse", "HEAD", cwd=repo))
    paths = []
    for pkg in reversed(json.loads(manifest.read_text())["packages"]):
        checkout = lib / ".lake/packages" / pkg["name"]
        revision = output("git", "rev-parse", "HEAD", cwd=checkout)
        require(revision == pkg["rev"], f"Dependency drift for {pkg['name']}")
        paths.append(checkout / ".lake/build/lib/lean")
        print(pkg["name"], revision)
    for file in (
        manifest,
        canonical,
        projection,
        KIT / "FactorAxes.lean",
        KIT / "Representations.lean",
        KIT / "Audit.lean",
    ):
        print(
            file.relative_to(repo) if repo in file.parents else file.name, digest(file)
        )

    with tempfile.TemporaryDirectory(prefix="axis283-") as scratch:
        tmp = Path(scratch)
        # Lean resolves a package from one search root. Overlay its remaining
        # imports read-only and leave every artifact of the target out.
        overlay = tmp / "FepSketches"
        overlay.mkdir()
        for item in (lib / ".lake/build/lib/lean/FepSketches").iterdir():
            if not item.name.startswith(SOURCE + "."):
                (overlay / item.name).symlink_to(
                    item, target_is_directory=item.is_dir()
                )
        env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp, *paths]))
        for root, file in [
            (lib, projection),
            (KIT, KIT / "FactorAxes.lean"),
            (KIT, KIT / "Representations.lean"),
            (KIT, KIT / "Audit.lean"),
        ]:
            artifact = file.relative_to(root).with_suffix(".olean")
            result = output(
                compiler,
                "-DwarningAsError=true",
                "-R",
                root,
                "-o",
                artifact,
                file,
                cwd=tmp,
                env=env,
            )
            require((tmp / artifact).is_file(), f"Missing output for {file.name}")
            print("checked", file.name)
            if file.name == "Audit.lean":
                audit(result)
            else:
                require(not result, result)


if __name__ == "__main__":
    replay(KIT.parents[1])
