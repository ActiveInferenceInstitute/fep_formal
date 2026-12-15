"""Check the binary sensor proof from source against a preconfigured pinned Lake workspace."""

import argparse
import json
import os
import re
from datetime import UTC, datetime
from hashlib import sha256
from pathlib import Path
from subprocess import PIPE, STDOUT, run
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
PIN = "leanprover/lean4:v4.36.0"
COMPILER = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LOCK = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lake-manifest.json": "2697ffddd1e028c0452543c172356302f33b0e18cfb38208a1dca1bb281458d1",
    "lakefile.lean": "336e01f56c770de8b113fc35043975219927256e1d986272a78174dba3940509",
}
SOURCES = {
    "InformationPrice.lean": "035d7b5b7aac67331fbe0deaabb2984a8d07bf062c99c32accf325fa81555ce3",
    "Controls.lean": "710e4dc17ce795b51b942fd5120f79efb0d7c89cc074cbc136c377f6bfd94c70",
    "Audit.lean": "3991e9fe35580fa1cf8d2298af9ae24137f29445828f8fab8173af2e67354db4",
    "lean-types.txt": "cda960afc85882b93dfe4acfb5ec2c4e0af4d68a9255f577a9fb57398d21c21f",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = {"InformationPrice": "InformationPrice", "Controls": "PriceControls"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def invoke(command, cwd, env):
    at = monotonic()
    result = run(
        command,
        cwd=cwd,
        env=env,
        text=True,
        stdout=PIPE,
        stderr=STDOUT,
        check=False,
        timeout=240,
    )
    require(result.returncode == 0, f"{command!r} failed\n{result.stdout}")
    return result.stdout, round(monotonic() - at, 3)


def pins(root, env):
    for filename, expected in LOCK.items():
        require(digest(root / filename) == expected, f"changed dependency {filename}")
    manifest = json.loads((root / "lake-manifest.json").read_text())
    packages = root / manifest["packagesDir"]
    revisions = {}
    for row in manifest["packages"]:
        path = packages / row["name"]
        revision = invoke(["git", "rev-parse", "HEAD"], path, env)[0].strip()
        require(revision == row["rev"], f"dependency HEAD changed in {row['name']}")
        status = invoke(
            ["git", "status", "--porcelain", "--untracked-files=no"], path, env
        )[0]
        require(not status.strip(), f"tracked dependency changes in {row['name']}")
        revisions[row["name"]] = revision
    require(revisions["mathlib"] == MATHLIB, "unexpected mathlib revision")
    return revisions


def verify(root, output, scratch, lake):
    env = {
        k: os.environ[k]
        for k in ("HOME", "PATH", "ELAN_HOME", "TMPDIR")
        if k in os.environ
    }
    env.update(ELAN_TOOLCHAIN=PIN, LEAN_NUM_THREADS="1", GIT_OPTIONAL_LOCKS="0")
    env.update(GIT_ALLOW_PROTOCOL="file", GIT_TERMINAL_PROMPT="0")
    if lake is None:
        home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
        lake = (
            home
            / "toolchains"
            / PIN.replace("/", "--").replace(":", "---")
            / "bin"
            / "lake"
        )
    lake = lake.resolve()
    require(lake.is_file(), "Install the pinned toolchain first or supply --lake")
    env["PATH"] = str(lake.parent) + os.pathsep + env.get("PATH", "")
    head = invoke(["git", "rev-parse", "HEAD"], root, env)[0].strip()
    if output:
        require(
            not output.resolve().is_relative_to(root),
            "keep receipts outside the Lean workspace",
        )
        require(
            not any(
                (output / name).exists()
                for name in (
                    "compiler.log",
                    "checked.json",
                    "axioms.txt",
                    "signatures.txt",
                )
            ),
            "choose a new receipt directory",
        )
    for name, expected in SOURCES.items():
        require(digest(HERE / name) == expected, f"changed reviewed input {name}")
    revisions = pins(root, env)
    sources = {}
    declarations = []
    for module in [*MODULES, "Audit"]:
        name = module + ".lean"
        path = HERE / name
        sources[name] = SOURCES[name]
        text = path.read_text()
        require(
            not re.search(r"\b(?:sorry|admit|axiom|unsafe|set_option)\b", text),
            f"unexpected proof escape or override in {name}",
        )
        if module in MODULES:
            declarations.extend(
                (kind, MODULES[module] + "." + decl)
                for kind, decl in re.findall(
                    r"^(theorem|structure|def) (\w+)", text, re.MULTILINE
                )
            )
    names = [name for _, name in declarations]
    theorems = [name for kind, name in declarations if kind == "theorem"]
    require(
        len(names) == 84 and len(set(names)) == 84 and len(theorems) == 53,
        "unexpected scope",
    )
    audit = (HERE / "Audit.lean").read_text()
    require(
        re.findall(r"^#print axioms (\S+)", audit, re.MULTILINE) == names,
        "missing axiom query",
    )
    require(
        re.findall(r"^#check (\S+)", audit, re.MULTILINE) == theorems,
        "missing type query",
    )
    lean = [str(lake), "env", "lean"]
    version = invoke([*lean, "--version"], root, env)[0].strip()
    require("version 4.36.0," in version and COMPILER in version, "unexpected compiler")
    commands = []
    with TemporaryDirectory(dir=scratch) as td:
        work = Path(td)
        env["LEAN_PATH"] = str(work)
        for name, expected in sources.items():
            (work / name).write_bytes((HERE / name).read_bytes())
            require(digest(work / name) == expected, "source changed during copy")
            command = [*lean, "-j1", "-DwarningAsError=true", f"--root={work}"]
            if name != "Audit.lean":
                command.extend(["-o", str((work / name).with_suffix(".olean"))])
            command.append(str(work / name))
            out, seconds = invoke(command, root, env)
            commands.append(
                {
                    "argv": [
                        s.replace(str(work), "$TEMP").replace(str(lake), "lake")
                        for s in command
                    ],
                    "seconds": seconds,
                    "exit_code": 0,
                }
            )
            if name != "Audit.lean":
                require(not out.strip(), f"compiler diagnostics for {name}\n{out}")
            require(digest(HERE / name) == expected, "source changed during build")
    reports = re.findall(
        r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        out,
        re.MULTILINE,
    )
    require([name for name, _ in reports] == names, "incomplete axiom report")
    dependencies = {
        n: sorted({v.strip() for v in raw.split(",") if v.strip()})
        for n, raw in reports
    }
    require(all(set(v) <= ALLOWED for v in dependencies.values()), "unexpected axiom")
    require(
        "sorryAx" not in out and "warning:" not in out and "error:" not in out,
        "unexpected diagnostic or unsoundness marker",
    )
    require(pins(root, env) == revisions, "dependency drift")
    for name, expected in SOURCES.items():
        require(digest(HERE / name) == expected, f"changed reviewed input {name}")
    lines = out.splitlines()
    first_type = next(
        i for i, line in enumerate(lines) if line.startswith("InformationPrice.")
    )
    types = "\n".join(lines[first_type:]) + "\n"
    require(
        types == (HERE / "lean-types.txt").read_text(), "theorem signatures changed"
    )
    for name in theorems:
        require(
            re.search(r"^" + re.escape(name) + r"(?: |\n|:)", types, re.MULTILINE),
            "missing type " + name,
        )
    receipt = {
        "checked_at": datetime.now(UTC).isoformat(),
        "workspace_commit": head,
        "compiler": version,
        "toolchain": PIN,
        "dependency_sha256": LOCK,
        "packages": revisions,
        "sources": SOURCES,
        "verifier_sha256": digest(Path(__file__)),
        "commands": commands,
        "declarations": len(names),
        "main_theorems": sum(n.startswith("InformationPrice.") for n in theorems),
        "controls": sum(n.startswith("PriceControls.") for n in theorems),
        "allowed_axioms": sorted(ALLOWED),
        "axioms": dependencies,
        "qualification": "Standalone Lean files and six controls against installed dependencies.",
    }
    if output:
        output.mkdir(exist_ok=True, parents=True)
        (output / "checked.json").write_text(json.dumps(receipt, indent=2) + "\n")
        (output / "compiler.log").write_text(
            version
            + "\n"
            + "\n".join(
                f"exit={c['exit_code']} seconds={c['seconds']} " + " ".join(c["argv"])
                for c in commands
            )
            + "\n\n"
            + out
        )
        (output / "signatures.txt").write_text(types)
        (output / "axioms.txt").write_text("\n".join(lines[:first_type]) + "\n")
    print(version)
    print(
        f"Verified {len(names)} explicit declarations and {len(theorems)} theorems including "
        f"{receipt['controls']} controls. Mathlib {MATHLIB}."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean-root",
        type=Path,
        default=HERE.parents[3] / "lean",
        help="Configured fep_formal/lean directory",
    )
    parser.add_argument(
        "--lake", type=Path, help="Path to the installed pinned Lake binary"
    )
    parser.add_argument("--output", type=Path, help="Optional receipt directory")
    parser.add_argument(
        "--scratch", type=Path, help="Optional temporary parent outside the checkout"
    )
    args = parser.parse_args()
    verify(args.lean_root.resolve(), args.output, args.scratch, args.lake)
