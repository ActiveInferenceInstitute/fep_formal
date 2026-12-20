#!/usr/bin/env python3
"""Collect or review local installed-wheel evidence; never qualify a release.

The seals detect corruption, not authorship. Review does not authenticate a
runner, attest exact main, or check any of the hosted release jobs.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import itertools
import json
import os
import re
import stat
import subprocess
import tempfile
import tomllib
from collections import Counter
from dataclasses import dataclass
from pathlib import Path, PurePath, PurePosixPath, PureWindowsPath
from typing import Any
from uuid import uuid4
from xml.etree import ElementTree

WORKFLOW = ".github/workflows/ci.yml"
RELEASE_CHECK = "docs/release_check.py"
SUITES = {
    "distribution": "tests/test_distribution.py",
    "methods": "specs/openai-math-methods/test_distribution_methods.py",
}
INPUTS = (
    RELEASE_CHECK,
    WORKFLOW,
    "pyproject.toml",
    "uv.lock",
    ".python-version",
    "tests/conftest.py",
    *SUITES.values(),
)
SYSTEMS = {
    "Darwin": ("macos-latest", "darwin"),
    "Windows": ("windows-latest", "win32"),
    "Linux": ("ubuntu-latest", "linux"),
}
RECORD = "cell.json"
SEAL = "sha256.json"
FILES = (
    "uv-version.log",
    "python-install.log",
    "sync.log",
    "validator.log",
    "distribution.log",
    "distribution.xml",
    "methods.log",
    "methods.xml",
    RECORD,
)
MAX_FILE_SIZE = 16 * 1024 * 1024
SCOPE = "local installed-wheel evidence only; no runner authentication or release authorization"
PROBE = (
    "import json, platform, sys; "
    "print(json.dumps(dict(system=platform.system(), platform=sys.platform, "
    "machine=platform.machine(), kernel=platform.release(), "
    "distribution=platform.freedesktop_os_release()['ID'] if sys.platform == 'linux' else '', "
    "implementation=sys.implementation.name, python=platform.python_version())))"
)
# uv's editable sync and the authored sdist build can create these setuptools
# metadata files. The collector removes only these files from a directory that
# did not exist at the start.
METADATA_DIR = "src/fep_formal.egg-info"
BUILD_METADATA = frozenset(
    {
        "PKG-INFO",
        "SOURCES.txt",
        "dependency_links.txt",
        "entry_points.txt",
        "requires.txt",
        "top_level.txt",
    }
)


class EvidenceError(ValueError):
    """The input cannot establish a complete local evidence cell."""


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise EvidenceError(reason)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def encode(value: object) -> bytes:
    return (
        json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n"
    ).encode()


def _object(data: bytes | str) -> dict[str, Any]:
    def unique(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        result = dict(pairs)
        require(len(result) == len(pairs), "duplicate JSON key")
        return result

    result = json.loads(data, object_pairs_hook=unique)
    if not isinstance(result, dict):
        raise EvidenceError("expected a JSON object")
    return result


def _plain(info: os.stat_result, mode: int) -> bool:
    return (
        stat.S_IFMT(info.st_mode) == mode
        and not getattr(info, "st_file_attributes", 0)
        & stat.FILE_ATTRIBUTE_REPARSE_POINT
    )


def _read(path: Path) -> bytes:
    info = path.lstat()
    require(_plain(info, stat.S_IFREG), f"not a regular file: {path.name}")
    require(info.st_size <= MAX_FILE_SIZE, f"oversized evidence: {path.name}")
    with path.open("rb") as stream:
        data = stream.read(MAX_FILE_SIZE + 1)
    require(len(data) <= MAX_FILE_SIZE, f"oversized evidence: {path.name}")
    return data


def _resolve_path(path: Path, option: str) -> Path:
    try:
        return path.resolve(strict=True)
    except RuntimeError as exc:
        # Python 3.11 and 3.12 raise this instead of OSError for symlink loops.
        if not str(exc).startswith("Symlink loop from "):
            raise
        raise EvidenceError(f"{option}: {exc}") from exc


def _require_outside_checkout(directory: Path, root: Path, reason: str) -> None:
    # Even after resolving symlinks, case aliases can name the same directory.
    checkout = root.stat()
    for ancestor in itertools.chain((directory,), directory.parents):
        require(not os.path.samestat(checkout, ancestor.stat()), reason)


def _git(root: Path, *args: str) -> bytes:
    env = {
        key: value
        for key, value in os.environ.items()
        if not key.upper().startswith("GIT_")
    }
    result = subprocess.run(
        [
            "git",
            "--no-optional-locks",
            "--no-replace-objects",
            "-C",
            str(root),
            "-c",
            "core.fsmonitor=false",
            "-c",
            "core.untrackedCache=false",
            *args,
        ],
        env=env,
        capture_output=True,
        timeout=30,
        check=False,
    )
    require(
        result.returncode == 0,
        f"git {args[0]}: {result.stderr.decode(errors='replace').strip()}",
    )
    return result.stdout


def _tree_inputs(
    root: Path, tree: str, source_bytes: dict[str, bytes] | None
) -> dict[str, str]:
    algorithm = {40: "sha1", 64: "sha256"}.get(len(tree))
    if algorithm is None:
        raise EvidenceError("unsupported Git object format")
    # Filesystem lookups can accept case and Unicode normalization aliases.
    # Cache enumerated names by exact spelling, not platform Path equality.
    directory_entries: dict[str, set[str]] = {}
    inputs = {}
    buffer = memoryview(bytearray(256 * 1024))
    for entry in _git(root, "ls-tree", "-r", "-z", tree).split(b"\0"):
        if not entry:
            continue
        metadata, raw_name = entry.split(b"\t", 1)
        mode, kind, oid = metadata.split(b" ")
        name = os.fsdecode(raw_name)
        require(
            kind == b"blob" and mode in {b"100644", b"100755"},
            f"unsupported tracked entry type: {name}",
        )
        path = root
        for part in name.split("/"):
            directory = os.fspath(path)
            entries = directory_entries.get(directory)
            if entries is None:
                require(
                    _plain(path.lstat(), stat.S_IFDIR),
                    f"tracked path traverses a non-directory or link: {name}",
                )
                entries = directory_entries[directory] = set(os.listdir(directory))
            require(
                part in entries,
                f"checkout tracked path spelling differs from commit: {name}",
            )
            path /= part
        info = path.lstat()
        require(_plain(info, stat.S_IFREG), f"not a regular tracked file: {name}")
        require(
            os.name == "nt" or bool(info.st_mode & stat.S_IXUSR) == (mode == b"100755"),
            f"checkout tracked file mode differs from commit: {name}",
        )
        # Hash the bytes the build actually reads, not Git's filtered or
        # newline-normalized view. Even CRLF conversions require a new checkout.
        digest = hashlib.new(algorithm, f"blob {info.st_size}\0".encode("ascii"))
        if name in INPUTS:
            actual = _read(path)
            digest.update(actual)
            inputs[name] = sha(actual)
            if source_bytes is not None:
                source_bytes[name] = actual
        else:
            with path.open("rb", buffering=0) as stream:
                while count := stream.readinto(buffer):
                    digest.update(buffer[:count])
        require(
            digest.hexdigest() == oid.decode("ascii"),
            f"checkout tracked file differs from commit: {name}",
        )
    require(inputs.keys() == set(INPUTS), "commit is missing required checkout inputs")
    return inputs


def _subject(
    root: Path,
    *,
    after_build: bool = False,
    source_bytes: dict[str, bytes] | None = None,
) -> dict[str, Any]:
    top_level = _git(root, "rev-parse", "--show-toplevel").removesuffix(b"\n")
    if os.name == "nt":
        top_level = top_level.removesuffix(b"\r")
    reason = "--root must be the checkout's top level"
    try:
        same_root = root.samefile(os.fsdecode(top_level))
    except (OSError, ValueError) as exc:
        raise EvidenceError(f"{reason}: {exc}") from exc
    require(same_root, reason)
    commit, tree = _git(root, "rev-parse", "HEAD", "HEAD^{tree}").decode().splitlines()
    tracked = _git(root, "ls-files", "-v", "-z").split(b"\0")
    require(
        all(not entry or entry.startswith(b"H ") for entry in tracked),
        "checkout has hidden index flags or unresolved files",
    )
    require(
        not _git(
            root,
            "status",
            "--porcelain=v1",
            "--untracked-files=all",
            "--ignore-submodules=none",
        ),
        "checkout is not clean",
    )
    # Deliberately omit --exclude-standard: ignored modules, configuration,
    # cached wheels and build directories are inputs even if Git hides them.
    extras = {
        os.fsdecode(name)
        for name in _git(root, "ls-files", "--others", "-z").split(b"\0")
        if name
    }
    allowed = (
        {f"{METADATA_DIR}/{name}" for name in BUILD_METADATA} if after_build else set()
    )
    require(
        extras <= allowed,
        f"checkout contains extra files: {sorted(extras - allowed)[:5]}",
    )
    if not after_build:
        require(
            not os.path.lexists(root / METADATA_DIR),
            "checkout contains preexisting build metadata",
        )
    inputs = _tree_inputs(root, tree, source_bytes)
    require(
        _git(root, "rev-parse", "HEAD").decode().strip() == commit,
        "checkout HEAD changed while taking source snapshot",
    )
    return {"commit": commit, "tree": tree, "inputs": inputs}


def _remove_build_metadata(root: Path) -> None:
    directory = root / METADATA_DIR
    if not os.path.lexists(directory):
        return
    require(
        _plain(directory.lstat(), stat.S_IFDIR),
        "unexpected setuptools metadata directory type",
    )
    paths = list(directory.iterdir())
    require(
        all(
            p.name in BUILD_METADATA and _plain(p.lstat(), stat.S_IFREG) for p in paths
        ),
        "unexpected setuptools metadata contents",
    )
    for path in paths:
        path.unlink()
    directory.rmdir()


def _matrix(source: str) -> tuple[tuple[str, str], ...]:
    # The release module depends on PyYAML. Read only its literal matrix axes,
    # not the module itself, so a base Python can review evidence without uv.
    values = [
        node.value
        for node in ast.parse(source).body
        if isinstance(node, ast.Assign)
        and any(
            isinstance(t, ast.Name) and t.id == "DISTRIBUTION_CELLS"
            for t in node.targets
        )
    ]
    if (
        len(values) != 1
        or not isinstance(call := values[0], ast.Call)
        or len(call.args) != 1
        or not isinstance(gen := call.args[0], ast.GeneratorExp)
        or len(gen.generators) != 2
    ):
        raise EvidenceError("unsupported release_check.DISTRIBUTION_CELLS declaration")
    axes = []
    for clause in gen.generators:
        axes.append(ast.literal_eval(clause.iter))
        clause.iter = ast.Tuple(elts=[], ctx=ast.Load())
    expected = ast.parse(
        'tuple(f"distribution ({os}, {python})" for os in () for python in ())',
        mode="eval",
    ).body
    require(
        ast.dump(call) == ast.dump(expected),
        "unsupported release matrix label or selector",
    )
    systems, versions = axes
    require(
        isinstance(systems, tuple)
        and set(systems) == {os_label for os_label, _ in SYSTEMS.values()}
        and len(systems) == len(SYSTEMS),
        "unsupported release matrix operating systems",
    )
    require(
        isinstance(versions, tuple)
        and bool(versions)
        and all(
            isinstance(v, str) and re.fullmatch(r"3\.\d+", v) is not None
            for v in versions
        )
        and len(set(versions)) == len(versions),
        "invalid release matrix Python minors",
    )
    return tuple(itertools.product(systems, versions))


def _params(decorator: ast.expr, constants: dict[str, ast.expr]) -> list[str]:
    if (
        not isinstance(decorator, ast.Call)
        or ast.unparse(decorator.func) != "pytest.mark.parametrize"
    ):
        raise EvidenceError("unsupported distribution test decorator")
    require(
        len(decorator.args) == 2 and all(k.arg == "ids" for k in decorator.keywords),
        "unsupported distribution parametrization",
    )
    names = ast.literal_eval(decorator.args[0])
    value = decorator.args[1]
    values = ast.literal_eval(
        constants[value.id] if isinstance(value, ast.Name) else value
    )
    if not isinstance(values, (list, tuple)) or not values:
        raise EvidenceError(
            "distribution test parameters must be a nonempty literal sequence"
        )
    if decorator.keywords:
        ids = ast.literal_eval(decorator.keywords[0].value)
        if (
            not isinstance(ids, (tuple, list))
            or len(ids) != len(values)
            or not all(
                isinstance(i, str) and i and i.isascii() and i.isprintable()
                for i in ids
            )
        ):
            raise EvidenceError("unsupported distribution test parameter IDs")
        return list(ids)
    # The authored suites use literal strings, bools and None, for which
    # pytest's default IDs are their string forms. Refuse new forms instead of
    # guessing at pytest's collection behavior.
    width = len(names.split(",")) if isinstance(names, str) else len(names)
    ids = []
    for row in values:
        parts = (row,) if width == 1 else row
        if (
            not isinstance(parts, (tuple, list))
            or len(parts) != width
            or not all(isinstance(part, (str, bool)) or part is None for part in parts)
        ):
            raise EvidenceError("unsupported distribution test parameter values")
        ident = "-".join(map(str, parts))
        require(
            bool(ident) and ident.isascii() and ident.isprintable(),
            "unsupported test parameter ID",
        )
        ids.append(ident)
    return ids


def _suite_cases(source: str) -> frozenset[str]:
    tree = ast.parse(source)
    constants = {
        node.targets[0].id: node.value
        for node in tree.body
        if isinstance(node, ast.Assign)
        and len(node.targets) == 1
        and isinstance(node.targets[0], ast.Name)
    }
    cases: list[str] = []
    for node in ast.walk(tree):
        if not isinstance(
            node, (ast.FunctionDef, ast.AsyncFunctionDef)
        ) or not node.name.startswith("test_"):
            continue
        require(
            node in tree.body and isinstance(node, ast.FunctionDef),
            "unsupported distribution test layout",
        )
        if node.decorator_list:
            axes = [
                _params(decorator, constants)
                for decorator in reversed(node.decorator_list)
            ]
            cases.extend(
                f"{node.name}[{'-'.join(ids)}]" for ids in itertools.product(*axes)
            )
        else:
            cases.append(node.name)
    require(
        bool(cases) and len(cases) == len(set(cases)),
        "zero or duplicate authored distribution test IDs",
    )
    return frozenset(cases)


@dataclass(frozen=True)
class Contract:
    subject: dict[str, Any]
    matrix: tuple[tuple[str, str], ...]
    uv: str
    validator: str
    package_version: str
    cases: dict[str, frozenset[str]]


def _pytest_args(suite: str) -> list[str]:
    return [
        "uv",
        "run",
        "--locked",
        "python",
        "-m",
        "pytest",
        SUITES[suite],
        "-q",
        "-s",
        "--no-cov",
    ]


def _contract(root: Path) -> Contract:
    sources: dict[str, bytes] = {}
    subject = _subject(root, source_bytes=sources)
    pyproject = tomllib.loads(sources["pyproject.toml"].decode())
    pin = re.fullmatch(
        r"==(\d+\.\d+\.\d+)", pyproject["tool"]["uv"]["required-version"]
    )
    if pin is None:
        raise EvidenceError("the project must pin an exact uv version")
    validator = sources[".python-version"].decode().strip()
    workflow = sources[WORKFLOW].decode()
    job = re.search(r"(?ms)^  distribution:\n(.*?)(?=^  \S|\Z)", workflow)
    if job is None:
        raise EvidenceError("CI distribution job is missing")
    lines = job[1].splitlines()
    matrix = _matrix(sources[RELEASE_CHECK].decode())
    platforms = ", ".join(dict.fromkeys(label for label, _ in matrix))
    minors = ", ".join(
        f'"{minor}"' for minor in dict.fromkeys(minor for _, minor in matrix)
    )
    require(
        f'          version: "{pin[1]}"' in lines
        and f"        os: [{platforms}]" in lines
        and f"        python: [{minors}]" in lines
        and f"      - run: uv sync --locked --extra dev --python {validator}" in lines
        and lines.count("          FEP_DISTRIBUTION_PYTHON: ${{ matrix.python }}")
        == len(SUITES)
        and [line.strip() for line in lines if line.strip().startswith("run: uv run")]
        == [f"run: {' '.join(_pytest_args(suite))}" for suite in SUITES],
        "CI distribution toolchain, matrix or test selection differs",
    )
    return Contract(
        subject,
        matrix,
        pin[1],
        validator,
        pyproject["project"]["version"],
        {suite: _suite_cases(sources[path].decode()) for suite, path in SUITES.items()},
    )


def _setup_commands(validator: str, target: str) -> dict[str, list[str]]:
    return {
        "uv-version": ["uv", "--version"],
        "python-install": ["uv", "python", "install", f"cpython@{target}"],
        "sync": ["uv", "sync", "--locked", "--extra", "dev", "--python", validator],
        "validator": ["uv", "run", "--locked", "python", "-c", PROBE],
    }


def _suite_headers(
    collection_id: str, subject: dict[str, Any], probe: dict[str, Any], target: str
) -> dict[str, bytes]:
    context = {
        "collection_id": collection_id,
        "commit": subject["commit"],
        "tree": subject["tree"],
        "runner": probe,
        "target_python": target,
    }
    return {
        suite: b"local-evidence-context: "
        + json.dumps({**context, "suite": suite}, sort_keys=True).encode("ascii")
        + b"\n"
        for suite in SUITES
    }


def _junit_prefix(header: bytes) -> str:
    return f"local_{sha(header)}"


def _suite_command(suite: str, output: PurePath, header: bytes) -> list[str]:
    return [
        *_pytest_args(suite),
        "-c",
        "pyproject.toml",
        "-p",
        "no:cacheprovider",
        "--color=no",
        "-o",
        "junit_family=xunit1",
        "--junit-prefix",
        _junit_prefix(header),
        "--junitxml",
        str(output / f"{suite}.xml"),
    ]


def _host(probe: dict[str, Any]) -> str:
    fields = {
        "system",
        "platform",
        "machine",
        "kernel",
        "distribution",
        "implementation",
        "python",
    }
    if set(probe) != fields or not all(
        isinstance(value, str) for value in probe.values()
    ):
        raise EvidenceError("invalid validator runtime record")
    if probe["system"] not in SYSTEMS:
        raise EvidenceError(f"unsupported runner OS: {probe['system']}")
    label, platform = SYSTEMS[probe["system"]]
    require(
        probe["platform"] == platform
        and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", probe["machine"]) is not None
        and bool(probe["kernel"].strip())
        and probe["kernel"].isprintable()
        and probe["distribution"] == ("ubuntu" if platform == "linux" else ""),
        "runner is not macOS, Windows or Ubuntu as recorded",
    )
    return label


def _matches_minor(version: str, minor: str) -> bool:
    return re.fullmatch(re.escape(minor) + r"\.(?:0|[1-9][0-9]*)", version) is not None


def _validator(log: bytes, minor: str) -> tuple[dict[str, Any], str]:
    probe = _object(log)
    os_label = _host(probe)
    require(
        probe["implementation"] == "cpython" and _matches_minor(probe["python"], minor),
        "wrong CPython validator runtime",
    )
    return probe, os_label


def _junit(raw: bytes, suite: str, expected: frozenset[str], prefix: str) -> list[str]:
    # Accept pytest's UTF-8 xunit1 reports only, with no DTD/entity processing.
    text = raw.decode("utf-8")
    require(
        "\0" not in text
        and re.search(r"<!\s*(?:DOCTYPE|ENTITY)\b", text, re.IGNORECASE) is None,
        "unexpected JUnit encoding or DTD",
    )
    xml = ElementTree.fromstring(text)
    require(
        xml.tag == "testsuites" and len(xml) == 1 and xml[0].tag == "testsuite",
        "invalid pytest JUnit root",
    )
    report = xml[0]
    require(
        bool(expected)
        and report.get("tests") == str(len(expected))
        and all(report.get(name) == "0" for name in ("errors", "failures", "skipped")),
        f"{suite}: JUnit must report all authored cases passing without skips",
    )
    cases = []
    path = SUITES[suite]
    classname = f"{prefix}.{path.removesuffix('.py').replace('/', '.')}"
    for case in report:
        name = case.get("name", "")
        require(
            case.tag == "testcase"
            and not len(case)
            and name in expected
            and case.get("file", "").replace("\\", "/") == path,
            f"{suite}: failing, skipped, extra, or wrong-source JUnit case {name!r}",
        )
        require(
            case.get("classname") == classname,
            f"{suite}: JUnit context differs from the cell",
        )
        cases.append(name)
    require(
        len(cases) == len(expected) and set(cases) == expected,
        f"{suite}: duplicate or missing JUnit cases",
    )
    return sorted(cases)


def _marker(log: str, prefix: str) -> str:
    start = log.find(prefix)
    payload = start + len(prefix)
    require(
        start != -1
        and (start == 0 or log[start - 1] == "\n")
        and log.find(prefix, payload) == -1,
        f"missing, malformed, or ambiguous installed-wheel marker: {prefix.strip()}",
    )
    end = log.find("\n", payload)
    return log[payload : len(log) if end == -1 else end].removesuffix("\r")


def _installed_runtime(
    value: object, suite: str, target: str, runner: dict[str, Any]
) -> dict[str, Any]:
    if (
        not isinstance(value, dict)
        or value.keys() != {"python", "implementation", "platform", "machine", "build"}
        or not all(isinstance(field, str) for field in value.values())
    ):
        raise EvidenceError(f"{suite}: invalid installed CPython identity")
    require(
        value["implementation"] == "cpython",
        f"{suite}: installed interpreter is not CPython",
    )
    require(
        value["platform"] == runner["platform"]
        and value["machine"] == runner["machine"],
        f"{suite}: installed platform or machine differs from the runner",
    )
    require(
        _matches_minor(value["python"], target),
        f"{suite}: installed Python differs from target {target}",
    )
    build = value["build"]
    error = f"{suite}: invalid installed CPython build"
    require(len(build) <= 512, error)
    version, _, details = build.partition(" ")
    # Some builds put the compiler banner on a new line, and CPython can
    # truncate the banner before its closing bracket.
    parts = re.fullmatch(
        r"(?:(?:experimental )?free-threading build )?\((\S.*)\)[ \t\r\n]+"
        r"\[([^]]+)\]?",
        details,
    )
    require(
        version == value["python"]
        and parts is not None
        and parts[1].isprintable()
        and parts[2].isprintable()
        and bool(parts[2].strip()),
        error,
    )
    return value


def _result(
    blobs: dict[str, bytes],
    suite: str,
    contract: Contract,
    target: str,
    runner: dict[str, Any],
    header: bytes,
) -> dict[str, Any]:
    raw_log = blobs[f"{suite}.log"]
    require(
        raw_log.startswith(header), f"{suite}: transcript context differs from the cell"
    )
    cases = _junit(
        blobs[f"{suite}.xml"], suite, contract.cases[suite], _junit_prefix(header)
    )
    log = raw_log[len(header) :].decode()
    payload: object
    if suite == "distribution":
        payload = _object(_marker(log, "installed wheel runtime: "))
    else:
        methods = _object(_marker(log, "portable methods installed wheel: "))
        require(
            methods.get("origin") == "installed_package"
            and methods.get("version") == contract.package_version,
            "methods: marker does not describe the installed package at this source",
        )
        payload = methods.get("runtime")
    runtime = _installed_runtime(payload, suite, target, runner)
    return {
        "source": SUITES[suite],
        "installed_python": runtime["python"],
        "installed_runtime": runtime,
        "cases": cases,
    }


def _uv_version(log: bytes, version: str) -> None:
    require(
        re.fullmatch(
            r"uv " + re.escape(version) + r"(?: \([^\r\n]+\))?", log.decode().strip()
        )
        is not None,
        f"expected pinned uv {version}",
    )


def _interpret(
    blobs: dict[str, bytes], record: dict[str, Any], contract: Contract
) -> dict[str, Any]:
    for snapshot in ("source_before", "source_after"):
        require(
            record.get(snapshot) == contract.subject,
            f"{snapshot} differs from the reviewed source",
        )
    _uv_version(blobs["uv-version.log"], contract.uv)
    probe, os_label = _validator(blobs["validator.log"], contract.validator)
    target = record.get("target_python")
    if not isinstance(target, str) or (os_label, target) not in contract.matrix:
        raise EvidenceError("unsupported cell operating system or Python minor")
    path_type = PureWindowsPath if probe["platform"] == "win32" else PurePosixPath
    output = path_type(record["output"])
    require(
        output.is_absolute() and ".." not in output.parts,
        "invalid recorded output path",
    )
    collection_id = record.get("collection_id")
    if (
        not isinstance(collection_id, str)
        or re.fullmatch(r"[0-9a-f]{32}", collection_id) is None
    ):
        raise EvidenceError("invalid collection ID")
    headers = _suite_headers(collection_id, contract.subject, probe, target)
    commands = _setup_commands(contract.validator, target)
    commands.update(
        (suite, _suite_command(suite, output, header))
        for suite, header in headers.items()
    )
    expected_steps = [
        {"name": name, "argv": argv, "exit_code": 0} for name, argv in commands.items()
    ]
    require(
        encode(record.get("commands")) == encode(expected_steps),
        "unexpected commands or nonzero exit code",
    )
    suites = {
        suite: _result(blobs, suite, contract, target, probe, header)
        for suite, header in headers.items()
    }
    require(
        suites["distribution"]["installed_runtime"]
        == suites["methods"]["installed_runtime"],
        "the suites used different installed Python builds",
    )
    return {"os": os_label, "target_python": target, "runner": probe, "suites": suites}


def _process_environment(scratch: Path, target: str) -> dict[str, str]:
    prefixes = ("PYTHON", "PYTEST_", "UV_", "PIP_", "COVERAGE_", "MYPY", "GIT_", "FEP_")
    env = {
        k: v
        for k, v in os.environ.items()
        if not k.upper().startswith(prefixes)
        and k.upper() not in {"VIRTUAL_ENV", "CONDA_PREFIX", "__PYVENV_LAUNCHER__"}
    }
    env.update(
        FEP_DISTRIBUTION_PYTHON=target,
        FEP_FORMAL_LIVE_TESTS="0",
        PYTHONUTF8="1",
        PYTHONDONTWRITEBYTECODE="1",
        UV_PROJECT_ENVIRONMENT=str(scratch / "venv"),
        UV_PYTHON_PREFERENCE="only-managed",
        UV_NO_PROGRESS="1",
        NO_COLOR="1",
        TMPDIR=str(scratch),
        TEMP=str(scratch),
        TMP=str(scratch),
    )
    return env


def _suite_digests(digests: dict[str, str]) -> dict[str, str]:
    return {
        name: digests[name]
        for suite in SUITES
        for name in (f"{suite}.log", f"{suite}.xml")
    }


def _cell(directory: Path, contract: Contract) -> dict[str, Any]:
    require(
        _plain(directory.lstat(), stat.S_IFDIR),
        "cell directory must not be a symlink or reparse point",
    )
    require(
        {path.name for path in directory.iterdir()} == {*FILES, SEAL},
        "unexpected cell file inventory",
    )
    seal = _object(_read(directory / SEAL))
    blobs = {name: _read(directory / name) for name in FILES}
    require(
        seal == {name: sha(data) for name, data in blobs.items()},
        "cell SHA-256 seal does not match retained bytes",
    )
    record = _object(blobs[RECORD])
    require(
        type(record.get("schema")) is int
        and record["schema"] == 2
        and set(record)
        == {
            "schema",
            "collection_id",
            "source_before",
            "source_after",
            "target_python",
            "output",
            "commands",
            "suite_sha256",
            "result",
        },
        "unsupported cell schema or incomplete record",
    )
    result = _interpret(blobs, record, contract)
    require(
        encode(record.get("result")) == encode(result),
        "cell result disagrees with retained evidence",
    )
    require(
        record["suite_sha256"] == _suite_digests(seal),
        "cell suite digests disagree with retained evidence",
    )
    return result


def collect(root: Path, target: str, output: Path) -> dict[str, Any]:
    contract = _contract(root)
    require(
        any(python == target for _, python in contract.matrix),
        f"unsupported Python minor: {target}",
    )
    parent = _resolve_path(output.parent, "--output")
    output = parent / output.name
    require(not os.path.lexists(output), "--output must be a new directory")
    _require_outside_checkout(parent, root, "--output must be outside the checkout")
    output.mkdir()
    collection_id = uuid4().hex
    commands = _setup_commands(contract.validator, target)
    headers: dict[str, bytes] = {}
    steps = []
    with tempfile.TemporaryDirectory(prefix=".scratch-", dir=output) as scratch:
        env = _process_environment(Path(scratch), target)
        for name in (*commands, *SUITES):
            header = headers.get(name)
            argv = (
                commands[name]
                if header is None
                else _suite_command(name, output, header)
            )
            with (output / f"{name}.log").open("wb") as log:
                if header is not None:
                    log.write(header)
                    log.flush()
                proc = subprocess.run(
                    argv,
                    cwd=root,
                    env=env,
                    stdout=log,
                    stderr=subprocess.STDOUT,
                    timeout=1800,
                    check=False,
                )
            steps.append({"name": name, "argv": argv, "exit_code": proc.returncode})
            if name not in SUITES:
                require(
                    proc.returncode == 0,
                    f"{name} failed; see {output / (name + '.log')}",
                )
            if name == "uv-version":
                _uv_version(_read(output / "uv-version.log"), contract.uv)
            if name == "validator":
                probe, os_label = _validator(
                    _read(output / "validator.log"), contract.validator
                )
                require((os_label, target) in contract.matrix, "unsupported cell")
                headers = _suite_headers(collection_id, contract.subject, probe, target)
            if name in {"validator", "distribution"}:
                require(
                    _subject(root, after_build=True) == contract.subject,
                    f"source changed after {name}",
                )
    require(
        _subject(root, after_build=True) == contract.subject,
        "source changed during distribution tests",
    )
    _remove_build_metadata(root)
    record = {
        "schema": 2,
        "collection_id": collection_id,
        "source_before": contract.subject,
        "source_after": _subject(root),
        "target_python": target,
        "output": str(output),
        "commands": steps,
    }
    blobs = {
        name: _read(output / name)
        for name in FILES
        if name != RECORD and (output / name).exists()
    }
    digests = {name: sha(data) for name, data in blobs.items()}
    try:
        record["result"] = result = _interpret(blobs, record, contract)
        record["suite_sha256"] = _suite_digests(digests)
    finally:
        # Keep the original diagnostics and their seals even for failed suites.
        record_bytes = encode(record)
        (output / RECORD).write_bytes(record_bytes)
        digests[RECORD] = sha(record_bytes)
        (output / SEAL).write_bytes(encode(digests))
    return {
        "status": "collected",
        "source": contract.subject,
        "output": str(output),
        **result,
    }


INPUT_ERRORS = (
    ValueError,
    OSError,
    KeyError,
    TypeError,
    SyntaxError,
    RecursionError,
    ElementTree.ParseError,
    subprocess.SubprocessError,
)


def _label(os_label: str, target: str) -> str:
    return f"distribution ({os_label}, {target})"


def review(root: Path, cells: Path) -> dict[str, Any]:
    contract = _contract(root)
    reason = "--cells must be a real directory outside the checkout"
    require(_plain(cells.lstat(), stat.S_IFDIR), reason)
    cells = _resolve_path(cells, "--cells")
    _require_outside_checkout(cells, root, reason)
    records = []
    errors = []
    for child in sorted(cells.iterdir()):
        try:
            if not _plain(child.lstat(), stat.S_IFREG):
                records.append(_cell(child, contract))
        except INPUT_ERRORS as exc:
            errors.append(f"{child.name}: {exc}")
    inventory = Counter((item["os"], item["target_python"]) for item in records)
    errors.extend(
        f"duplicate cell: {_label(*key)}"
        for key, count in sorted(inventory.items())
        if count != 1
    )
    missing = [_label(*key) for key in contract.matrix if inventory[key] != 1]
    require(_subject(root) == contract.subject, "source changed during review")
    return {
        "status": "invalid"
        if errors
        else "partial"
        if missing
        else "complete_local_matrix",
        "source": contract.subject,
        "errors": errors,
        "missing": missing,
        "cells": [
            item
            for item in records
            if inventory[item["os"], item["target_python"]] == 1
        ],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    collector = commands.add_parser("collect")
    collector.add_argument("--root", type=Path, required=True)
    collector.add_argument("--python", required=True)
    collector.add_argument("--output", type=Path, required=True)
    reviewer = commands.add_parser("review")
    reviewer.add_argument("--root", type=Path, required=True)
    reviewer.add_argument("--cells", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        root = _resolve_path(args.root, "--root")
        if args.command == "collect":
            result = collect(root, args.python, args.output)
        else:
            result = review(root, args.cells)
    except INPUT_ERRORS as exc:
        result = {"status": "invalid", "errors": [str(exc)]}
    print(json.dumps({"scope": SCOPE, **result}, sort_keys=True, allow_nan=False))
    return int(result["status"] not in {"collected", "complete_local_matrix"})


if __name__ == "__main__":
    raise SystemExit(main())
