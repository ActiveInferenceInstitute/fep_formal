"""Serial execution in an isolated module directory. No pip or Lake updates."""

import os
import re
import runpy
import subprocess
import sys
import tempfile
from pathlib import Path

from inventory import ROOTS
from lean_source import digest

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'(.+)' depends on axioms: \[([^\[\]]+)\]")
EMPTY = re.compile(r"'(.+)' does not depend on any axioms")


def validate_axioms(reports, expected):
    if type(reports) is not dict:
        raise ValueError("Expected a map of axiom reports")
    for name, axioms in reports.items():
        if not isinstance(axioms, list) or any(type(a) is not str for a in axioms):
            raise ValueError(f"Malformed axioms for {name}")
        if set(axioms) - ALLOWED or len(set(axioms)) != len(axioms):
            raise ValueError(f"Unexpected or duplicate axioms for {name}: {axioms}")
    expected = set(expected)
    missing, extra = expected - reports.keys(), reports.keys() - expected
    if missing or extra:
        raise ValueError(
            f"Missing reports {sorted(missing)}, unexpected {sorted(extra)}"
        )


def parse_reports(output, expected):
    reports = {}
    pending = None
    lines = output.split("\n")
    for raw in lines:
        line = raw
        if pending is not None:
            line = pending + " " + raw.strip()
            if not line.rstrip().endswith("]"):
                pending = line
                continue
            pending = None
        elif (
            line.startswith("'")
            and " depends on axioms: [" in line
            and not line.rstrip().endswith("]")
        ):
            pending = line
            continue
        if not line:
            continue
        if match := REPORT.fullmatch(line):
            axioms = match[2].split(", ")
        elif match := EMPTY.fullmatch(line):
            axioms = []
        else:
            raise ValueError(f"Malformed Lean response: {line!r}")
        name = match[1]
        if name in reports:
            raise ValueError(f"Duplicate report for {name}")
        reports[name] = axioms
    if pending is not None:
        raise ValueError(f"Malformed Lean response: {pending!r}")
    validate_axioms(reports, expected)
    return reports


def execute(args, cwd, env, *, combined=False):
    result = subprocess.run(
        args,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT if combined else subprocess.PIPE,
        encoding="utf-8",
        check=False,
    )
    if result.stderr:
        print(result.stderr, file=sys.stderr, end="", flush=True)
    if result.returncode:
        print(result.stdout, file=sys.stderr, end="", flush=True)
        raise RuntimeError(f"{args[0]} exited {result.returncode}")
    return result.stdout


def policy(root):
    """Load only the repository's stdlib toolchain policy and its path owner."""
    source = root / "src"
    sys.path.insert(0, str(source))
    try:
        return runpy.run_path(str(source / "fep_formal/verification/_toolchain.py"))
    finally:
        sys.path.pop(0)


def validate_tools(root, tools):
    api = policy(root)
    pins = api["toolchain_identity"](root / "lean")
    if (
        not all(pins.values())
        or not isinstance(tools, dict)
        or set(tools) != {"lean", "lake", "mathlib"}
    ):
        raise ValueError("Incomplete toolchain identity")
    if tools["mathlib"] != pins["mathlib_revision"]:
        raise ValueError("Mathlib revision differs from the Lake manifest")
    for name in ("lake", "lean"):
        if not isinstance(tools[name], str) or not api[f"{name}_version_matches_pin"](
            tools[name], pins["lean_toolchain"]
        ):
            raise ValueError(f"{name} does not match lean-toolchain")


def tools_for(root):
    api = policy(root)
    lean_dir = root / "lean"
    env = api["subprocess_env"](lean_dir)
    env["LEAN_NUM_THREADS"] = os.environ.get("LEAN_NUM_THREADS", "2")
    tools, paths = {}, {}
    for name in ("lake", "lean"):
        exe = api["find_executable"](name, lean_dir)
        if not exe:
            raise ValueError(f"Missing {name}. Prepare the pinned checkout first.")
        paths[name] = str(Path(exe).absolute())
        tools[name] = execute([paths[name], "--version"], lean_dir, env).strip()
    mathlib = lean_dir / ".lake/packages/mathlib"
    if not (mathlib / ".git").exists():
        raise ValueError("Missing prepared Mathlib checkout")
    git = ["git", "--no-optional-locks"]
    tools["mathlib"] = execute([*git, "rev-parse", "HEAD"], mathlib, env).strip()
    if execute([*git, "status", "--porcelain", "--untracked-files=no"], mathlib, env):
        raise ValueError("Modified tracked Mathlib sources")
    validate_tools(root, tools)
    return paths, env, tools


def targets(data):
    return sorted(
        {
            name
            for row in data["modules"]
            for name in row["imports"]
            if name.startswith("FepSketches.")
        }
    )


def replay(src, data):
    root = src.parents[1]
    lean_dir = root / "lean"
    paths, env, tools = tools_for(root)
    lake = paths["lake"]
    print("Building Lake dependencies", flush=True)
    print(execute([lake, "build", *targets(data)], lean_dir, env), end="", flush=True)
    path = execute([lake, "env", "printenv", "LEAN_PATH"], lean_dir, env).strip()
    if not path or "\n" in path:
        raise ValueError("Malformed Lake search path")
    names = [row["name"] for row in data["theorems"]]
    checked = {}
    with tempfile.TemporaryDirectory(prefix="fep-decision-") as tmp:
        env["LEAN_PATH"] = tmp + os.pathsep + path
        compiler = [paths["lean"], "-DwarningAsError=true"]
        for row in data["modules"]:
            name = row["name"]
            print(f"Building {name}", flush=True)
            args = [
                *compiler,
                "-R",
                src,
                "-o",
                Path(tmp) / (name + ".olean"),
                src / row["file"],
            ]
            output = execute(args, lean_dir, env)
            print(output, end="", flush=True)
            reports = parse_reports(output, row["reports"])
            if name.endswith("Checks"):
                if checked.keys() & reports.keys():
                    raise ValueError(f"Duplicate audit in {name}")
                checked.update(reports)

        # Some focused closures import a proof without importing its check driver.
        # Probe the complete closure independently, including all such dependencies.
        audit = Path(tmp) / "ReplayAudit.lean"
        audit.write_text(
            "".join(
                f"import {m['name']}\n"
                for m in data["modules"]
                if m["role"] == "checks"
            )
            + "".join(f"#print axioms {name}\n" for name in names),
            encoding="utf-8",
        )
        full = parse_reports(
            execute([*compiler, "-R", tmp, audit], lean_dir, env), names
        )
        if any(set(full[name]) != set(value) for name, value in checked.items()):
            raise ValueError("Driver reports and isolated kernel audit disagree")
        if set(data["groups"]) == set(ROOTS):
            validate_axioms(checked, names)
    if tools_for(root)[2] != tools:
        raise ValueError("Toolchain changed during replay")
    return {"tools": tools, "axioms": full}


def numerical(src, data):
    results = {}
    for row in data["numerical"]:
        file = row["file"]
        print(f"Running {file}", flush=True)
        # Original test_menu imports adjacent modules. Isolated mode otherwise.
        argv = [
            sys.executable,
            "-B" if file == "decision-design/test_menu.py" else "-IB",
            src / file,
        ]
        if file.startswith("decision-design/"):
            argv.append("-v")
        env = {
            k: os.environ[k]
            for k in ("HOME", "LANG", "PATH", "TMPDIR")
            if k in os.environ
        }
        out = execute(argv, src, env, combined=True)
        print(out, end="", flush=True)
        results[file] = {"exit": 0, "output_sha256": digest(out.encode())}
    return results
