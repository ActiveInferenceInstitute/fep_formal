"""Check the strict sensor cutoff from source against a preconfigured pinned Lake workspace."""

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
PIN = "leanprover/lean4:v4.37.0"
COMPILER = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
MATHLIB = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"
LOCK = {
    "lean-toolchain": "32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e",
    "lake-manifest.json": "a8a5970d08416e6bfc416c01498a751249b1bbc2facee3346c09a75be243d59a",
    "lakefile.lean": "92bcb2a179b29e7ceedc371d90750d7d1943435064383b5355c86a73a9c6bb37",
}
SOURCES = {
    "../InformationPrice.lean": "035d7b5b7aac67331fbe0deaabb2984a8d07bf062c99c32accf325fa81555ce3",
    "Residuals.lean": "5410dff474662cac3c6262d83964ca5db9414425c5cc269832cf66c4d4444990",
    "ThresholdParameters.lean": "7aaf5caf6e21dcc2a2e770c25627ffdc9a285303ebabdf11397eac48e30e7d58",
    "ScoreReduction.lean": "531f69e186eb870f1cd51c4373cea1d586be006432fdaa6b239d77e2b25e0033",
    "ConstructiveCutoff.lean": "1c04ead827564e09a345d2896744b57aab876d4d899fc087b0fc2f6d20b8afac",
    "ThresholdChecks.lean": "d2115406950c732610bf60758d1318e83b185c6d67a21199dbe05e246f8de474",
    "AuditCutoff.lean": "33e97b1f8e2b5fbd7a33ba8d497bcaeecda901fef8f162dc8f4a5b8d8affb324",
    "lean-types.txt": "8ed4e25352d66b7634b11c5b76353282c13bdd6b305abb71f50d2f9df94bd743",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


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


def read_sources():
    """Read exactly the reviewed parent proof, local modules and printed statements."""
    sources = {}
    names = []
    theorems = []
    for relative, expected in SOURCES.items():
        path = HERE / relative
        data = path.read_bytes()
        require(
            sha256(data).hexdigest() == expected, f"changed reviewed input {relative}"
        )
        text = data.decode()
        if path.suffix != ".lean":
            continue
        require(
            not re.search(r"\b(?:sorry|admit|axiom|unsafe|set_option)\b", text),
            f"unexpected proof escape or override in {relative}",
        )
        sources[path.name] = data
        prefix = (
            "InformationPrice."
            if path.name == "InformationPrice.lean"
            else "SensorCutoff."
        )
        for kind, name in re.findall(
            r"^(theorem|def|structure) (\w+)", text, re.MULTILINE
        ):
            names.append(prefix + name)
            if prefix == "SensorCutoff." and kind == "theorem":
                theorems.append(prefix + name)
    require(len(set(names)) == len(names) == 125, "unexpected declaration roster")
    require(len(theorems) == 39, "unexpected cutoff theorem count")
    audit = sources["AuditCutoff.lean"].decode()
    require(
        re.findall(r"^#print axioms (\S+)", audit, re.MULTILINE) == names,
        "incomplete axiom queries",
    )
    require(
        re.findall(r"^#check (\S+)", audit, re.MULTILINE) == theorems,
        "incomplete type queries",
    )
    return sources, names, theorems


def build(root, env, lake, sources, scratch):
    """Compile one module at a time from bytes held in memory."""
    lean = [str(lake), "env", "lean"]
    version = invoke([*lean, "--version"], root, env)[0].strip()
    require("version 4.37.0," in version and COMPILER in version, "unexpected compiler")
    commands = []
    with TemporaryDirectory(dir=scratch) as td:
        work = Path(td)
        for name, data in sources.items():
            source = work / name
            source.write_bytes(data)
            require(source.read_bytes() == data, f"input copy changed for {name}")
            cmd = [*lean, "-j1", "-DwarningAsError=true", f"--root={work}"]
            if name != "AuditCutoff.lean":
                cmd.extend(["-o", str(source.with_suffix(".olean"))])
            cmd.append(str(source))
            out, duration = invoke(cmd, root, {**env, "LEAN_PATH": str(work)})
            commands.append(
                {
                    "argv": [
                        s.replace(str(work), "$TEMP").replace(str(lake), "lake")
                        for s in cmd
                    ],
                    "seconds": duration,
                    "exit_code": 0,
                }
            )
            if name != "AuditCutoff.lean":
                require(not out.strip(), f"diagnostics for {name}\n{out}")
    return version, commands, out


def audit_output(out, names, theorems):
    """Require an exact declaration roster, axiom allowlist and theorem transcript."""
    require(
        "sorryAx" not in out and "warning:" not in out and "error:" not in out,
        "compiler diagnostic",
    )
    statements = (HERE / "lean-types.txt").read_text()
    require(out.endswith(statements), "theorem signatures changed")
    require(
        re.findall(r"^(SensorCutoff\.\w+)", statements, re.MULTILINE) == theorems,
        "bad type roster",
    )
    axioms = out.removesuffix(statements)
    reports = {}
    for line in axioms.splitlines():
        row = re.fullmatch(
            r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
            line,
        )
        require(row is not None, f"unrecognized audit line {line}")
        name, raw = row.groups()
        require(name not in reports, f"duplicate axiom report {name}")
        deps = {word.strip() for word in (raw or "").split(",") if word.strip()}
        require(deps <= ALLOWED, f"unapproved axiom in {name}")
        reports[name] = sorted(deps)
    require(list(reports) == names, "incomplete axiom audit")
    return reports, axioms, statements


def verify(root, output, scratch, lake):
    sources, names, theorems = read_sources()
    env = {
        k: os.environ[k]
        for k in ("HOME", "PATH", "ELAN_HOME", "TMPDIR")
        if k in os.environ
    }
    env.update(
        ELAN_TOOLCHAIN=PIN,
        LEAN_NUM_THREADS="1",
        GIT_OPTIONAL_LOCKS="0",
        GIT_ALLOW_PROTOCOL="file",
        GIT_TERMINAL_PROMPT="0",
    )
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
    if output:
        require(
            not output.resolve().is_relative_to(root),
            "keep receipts outside the Lean workspace",
        )
        require(
            not output.exists() or (output.is_dir() and not any(output.iterdir())),
            "choose an empty receipt directory",
        )
    revision = invoke(["git", "rev-parse", "HEAD"], root, env)[0].strip()
    packages = pins(root, env)
    verifier = digest(Path(__file__))
    version, commands, out = build(root, env, lake, sources, scratch)
    reports, axioms, statements = audit_output(out, names, theorems)
    require(
        read_sources()[0] == sources and verifier == digest(Path(__file__)),
        "source drift",
    )
    require(pins(root, env) == packages, "dependency drift")
    require(
        invoke(["git", "rev-parse", "HEAD"], root, env)[0].strip() == revision,
        "workspace HEAD drift",
    )
    receipt = {
        "checked_at": datetime.now(UTC).isoformat(),
        "workspace_commit": revision,
        "compiler": version,
        "toolchain": PIN,
        "dependency_sha256": LOCK,
        "packages": packages,
        "sources": SOURCES,
        "verifier_sha256": verifier,
        "commands": commands,
        "declarations": len(names),
        "cutoff_declarations": sum(n.startswith("SensorCutoff.") for n in names),
        "cutoff_theorems": len(theorems),
        "allowed_axioms": sorted(ALLOWED),
        "axioms": reports,
        "qualification": "Standalone Lean proofs importing the parent information-price model.",
    }
    if output:
        output.mkdir(parents=True, exist_ok=True)
        log = (
            version
            + "\n"
            + "\n".join(
                f"exit={c['exit_code']} seconds={c['seconds']} " + " ".join(c["argv"])
                for c in commands
            )
            + "\n\n"
            + out
        )
        for name, text in {
            "checked.json": json.dumps(receipt, indent=2) + "\n",
            "compiler.log": log,
            "axioms.txt": axioms,
            "signatures.txt": statements,
        }.items():
            with (output / name).open("x") as handle:
                handle.write(text)
    print(version)
    print(
        f"Verified {len(theorems)} cutoff theorems and audited {len(names)} declarations "
        f"including the imported model. Mathlib {MATHLIB}."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean-root",
        type=Path,
        default=HERE.parents[4] / "lean",
        help="Prepared FEP Formal Lean workspace",
    )
    parser.add_argument("--lake", type=Path, help="Installed pinned Lake binary")
    parser.add_argument(
        "--output", type=Path, help="Optional new or empty receipt directory"
    )
    parser.add_argument(
        "--scratch", type=Path, help="Optional parent for temporary Lean artifacts"
    )
    args = parser.parse_args()
    verify(args.lean_root.resolve(), args.output, args.scratch, args.lake)
