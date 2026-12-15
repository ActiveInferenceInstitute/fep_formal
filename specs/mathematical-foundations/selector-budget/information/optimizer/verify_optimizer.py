"""Replay the priced optimizer against the prepared, pinned Lean workspace."""

import argparse
import json
import os
import re
import sys
from datetime import UTC, datetime
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
# Share the pinned compiler, lock, package-admission and command helpers.
SUPPORT = HERE.parent / "cutoff" / "verify_cutoff.py"
SUPPORT_PIN = "9911615685315053121e60b529fcb6bfd9c10a6caa9f45dd792fbb0b0e821b0a"
if sha256(SUPPORT.read_bytes()).hexdigest() != SUPPORT_PIN:
    raise RuntimeError("review the shared cutoff verifier before changing its pin")
sys.path.insert(0, str(SUPPORT.parent))
import verify_cutoff as shared

if Path(shared.__file__).resolve() != SUPPORT.resolve():
    raise RuntimeError("unexpected shared verifier")
ALLOWED, LOCK, PIN = shared.ALLOWED, shared.LOCK, shared.PIN
MATHLIB, COMPILER = shared.MATHLIB, shared.COMPILER
require, digest, pins, invoke = (
    shared.require,
    shared.digest,
    shared.pins,
    shared.invoke,
)

SOURCES = {
    "../InformationPrice.lean": "035d7b5b7aac67331fbe0deaabb2984a8d07bf062c99c32accf325fa81555ce3",
    "../cutoff/ThresholdParameters.lean": "7aaf5caf6e21dcc2a2e770c25627ffdc9a285303ebabdf11397eac48e30e7d58",
    "Optimizer.lean": "da6d94b8ba12f9304fe152577a638e9546bde78a62ea3215e76bb3c09faf994b",
    "Scalar.lean": "94bfe2e2421de11b3dbf981ad8188964c842c3c0aa58f3632086987063ed76cc",
    "AllPrices.lean": "f3aa048a635a74affe2de8c360657bcb3dfd23b59d34b339e0e222e77c924d4f",
    "Coordinates.lean": "eaa6a6a5d8f5c473fe8160ccbb764702c7764467c820d04beab01e750e5a04b8",
    "OptimizerChecks.lean": "24295c728d0e659b7bafccdfd30f8c9385108e045c1ec52b922f42cc9217660b",
    "AuditOptimizer.lean": "7c656c6486f651ca3f25b1c142c0a3dc022b8c97f4bff1b1fea04c94073cd451",
    "lean-types.txt": "1624e5393f3f98021ab8f0ebc3faa39dbbea2bb15cbe783f70edd44aa9e8c0e3",
}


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
        prefix = {
            "InformationPrice.lean": "InformationPrice.",
            "ThresholdParameters.lean": "SensorCutoff.",
        }.get(path.name, "PricedOptimizer.")
        for kind, name in re.findall(
            r"^(theorem|def|structure) (\w+)", text, re.MULTILINE
        ):
            names.append(prefix + name)
            if prefix == "PricedOptimizer." and kind == "theorem":
                theorems.append(prefix + name)
    require(len(set(names)) == len(names) == 134, "unexpected declaration roster")
    require(len(theorems) == 33, "unexpected optimizer theorem count")
    audit = sources["AuditOptimizer.lean"].decode()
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
    require("version 4.36.0," in version and COMPILER in version, "unexpected compiler")
    commands = []
    with TemporaryDirectory(dir=scratch) as td:
        work = Path(td)
        for name, data in sources.items():
            source = work / name
            source.write_bytes(data)
            require(source.read_bytes() == data, f"input copy changed for {name}")
            cmd = [*lean, "-j1", "-DwarningAsError=true", f"--root={work}"]
            if name != "AuditOptimizer.lean":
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
            if name != "AuditOptimizer.lean":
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
        re.findall(r"^(PricedOptimizer\.\w+)", statements, re.MULTILINE) == theorems,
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
    require(digest(SUPPORT) == SUPPORT_PIN, "shared verifier drift")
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
        "support_sha256": SUPPORT_PIN,
        "commands": commands,
        "declarations": len(names),
        "optimizer_declarations": sum(n.startswith("PricedOptimizer.") for n in names),
        "optimizer_theorems": len(theorems),
        "allowed_axioms": sorted(ALLOWED),
        "axioms": reports,
        "qualification": "Unique optimizer and strict gain region for the priced binary sensor.",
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
        f"Verified {len(theorems)} optimizer theorems and audited {len(names)} declarations "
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
