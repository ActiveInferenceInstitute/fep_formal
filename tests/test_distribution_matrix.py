"""Refuse incomplete, mismatched and damaged local distribution records."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path, PurePosixPath, PureWindowsPath
from typing import Any
from xml.etree import ElementTree

import pytest

PROJECT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "distribution_matrix", PROJECT / "docs/distribution_matrix.py"
)
assert SPEC is not None and SPEC.loader is not None
matrix = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = matrix
SPEC.loader.exec_module(matrix)


@pytest.fixture
def checkout(tmp_path: Path, request: pytest.FixtureRequest) -> tuple[Path, Path]:
    root = tmp_path / "source"
    root.mkdir()
    for name in (
        "docs/release_check.py",
        ".github/workflows/ci.yml",
        "pyproject.toml",
        ".python-version",
        "uv.lock",
    ):
        destination = root / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes((PROJECT / name).read_bytes().replace(b"\r\n", b"\n"))
    sources = {
        "README.md": "Original README\n",
        ".gitattributes": "README.md text filter=fixture\n",
        "tests/conftest.py": "",
        "tests/test_distribution.py": (
            "import pytest\n"
            '@pytest.mark.parametrize("profile", ["left", "right"])\n'
            "def test_wheel(profile): pass\n"
        ),
        "specs/openai-math-methods/test_distribution_methods.py": "def test_methods(): pass\n",
        ".gitignore": "/build/\n",
    }
    for name, source in sources.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(source.encode())
    object_format = getattr(request, "param", "sha1")
    for args in (
        ("init", "--template=", "-q", f"--object-format={object_format}"),
        ("config", "core.autocrlf", "false"),
        ("add", "."),
        (
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            "test evidence source",
        ),
    ):
        subprocess.run(
            ["git", "-c", "core.fsmonitor=false", *args],
            cwd=root,
            check=True,
            capture_output=True,
        )
    cells = tmp_path / "cells"
    cells.mkdir()
    return root.resolve(), cells


def _json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value), encoding="utf-8")


def _seal(cell: Path) -> None:
    _json(
        cell / "sha256.json",
        {
            path.name: hashlib.sha256(path.read_bytes()).hexdigest()
            for path in cell.iterdir()
            if path.name != "sha256.json"
        },
    )


def _suite_sha256(cell: Path) -> dict[str, str]:
    return {
        f"{suite}.{extension}": hashlib.sha256(
            (cell / f"{suite}.{extension}").read_bytes()
        ).hexdigest()
        for suite in ("distribution", "methods")
        for extension in ("log", "xml")
    }


def _junit(path: Path, source: str, names: tuple[str, ...], prefix: str) -> None:
    document = ElementTree.Element("testsuites")
    suite = ElementTree.SubElement(
        document,
        "testsuite",
        tests=str(len(names)),
        errors="0",
        failures="0",
        skipped="0",
    )
    classname = f"{prefix}.{source.removesuffix('.py').replace('/', '.')}"
    for name in names:
        ElementTree.SubElement(
            suite, "testcase", name=name, file=source, classname=classname
        )
    ElementTree.ElementTree(document).write(
        path, encoding="utf-8", xml_declaration=True
    )


def _runtime_marker(suite: str, runtime: object, package_version: str) -> bytes:
    if suite == "distribution":
        return b"installed wheel runtime: " + json.dumps(runtime).encode()
    payload = {
        "runtime": runtime,
        "origin": "installed_package",
        "version": package_version,
    }
    return b"portable methods installed wheel: " + json.dumps(payload).encode()


def _cell(
    contract: Any,
    cell: Path,
    system: str = "Darwin",
    minor: str = "3.14",
    collection_id: str | None = None,
) -> dict[str, Any]:
    """Write receipt-format fixture bytes, not a collector invocation or a real run."""
    cell.mkdir()
    os_label, platform, distro, machine, compiler = {
        "Darwin": ("macos-latest", "darwin", "", "arm64", "Clang 17.0.0"),
        "Linux": ("ubuntu-24.04", "linux", "ubuntu", "x86_64", "GCC 13.3.0"),
        "Windows": (
            "windows-latest",
            "win32",
            "",
            "AMD64",
            "MSC v.1944 64 bit (AMD64)",
        ),
    }[system]
    remote_path = (
        PureWindowsPath(r"C:\captures\cell")
        if system == "Windows"
        else PurePosixPath("/captures/cell")
    )
    version = f"{minor}.10"
    runner = {
        "system": system,
        "platform": platform,
        "machine": machine,
        "kernel": "fixture-kernel",
        "distribution": distro,
        "implementation": "cpython",
        "python": f"{contract.validator}.3",
    }
    build_tag = " experimental free-threading build" if minor == "3.13" else ""
    separator = " \n" if system == "Linux" else " "
    build_details = f"(main, Nov 30 2026, 14:22:42){separator}[{compiler}]"
    runtime = {
        "python": version,
        "implementation": "cpython",
        "platform": platform,
        "machine": machine,
        "build": f"{version}{build_tag} {build_details}",
    }
    if collection_id is None:
        collection_id = hashlib.sha256(cell.name.encode()).hexdigest()[:32]
    headers = matrix._suite_headers(collection_id, contract.subject, runner, minor)
    commands = matrix._setup_commands(contract.validator, minor)
    _json(cell / "validator.log", runner)
    for filename in ("python-install.log", "sync.log"):
        (cell / filename).write_text("fixture setup transcript\n", encoding="utf-8")
    (cell / "uv-version.log").write_text(f"uv {contract.uv}\n", encoding="utf-8")
    newline = b"\r\n" if system == "Windows" else b"\n"
    suites = {}
    for name, source, cases in (
        (
            "distribution",
            "tests/test_distribution.py",
            ("test_wheel[left]", "test_wheel[right]"),
        ),
        (
            "methods",
            "specs/openai-math-methods/test_distribution_methods.py",
            ("test_methods",),
        ),
    ):
        (cell / f"{name}.log").write_bytes(
            headers[name]
            + b"."
            + newline
            + _runtime_marker(name, runtime, contract.package_version)
            + newline
        )
        argv = commands[name] = matrix._suite_command(name, remote_path, headers[name])
        _junit(
            cell / f"{name}.xml", source, cases, argv[argv.index("--junit-prefix") + 1]
        )
        suites[name] = {
            "source": source,
            "installed_python": version,
            "installed_runtime": runtime,
            "cases": list(cases),
        }
    record = {
        "schema": 2,
        "collection_id": collection_id,
        "source_before": contract.subject,
        "source_after": contract.subject,
        "target_python": minor,
        "output": str(remote_path),
        "commands": [
            {"name": name, "argv": argv, "exit_code": 0}
            for name, argv in commands.items()
        ],
        "suite_sha256": _suite_sha256(cell),
        "result": {
            "os": os_label,
            "target_python": minor,
            "runner": runner,
            "suites": suites,
        },
    }
    _json(cell / "cell.json", record)
    _seal(cell)
    return record


@pytest.mark.parametrize("checkout", ["sha1", "sha256"], indirect=True)
def test_review_partial_claims_only_the_observed_cell(
    checkout: tuple[Path, Path], capsys: pytest.CaptureFixture[str]
) -> None:
    root, cells = checkout
    _cell(matrix._contract(root), cells / "receipt")
    exit_code = matrix.main(["review", "--root", str(root), "--cells", str(cells)])
    report = json.loads(capsys.readouterr().out)
    assert exit_code == 1
    assert report["status"] == "partial"
    assert report["errors"] == []
    assert len(report["missing"]) == 14
    assert "distribution (macos-latest, 3.14)" not in report["missing"]
    assert "distribution (windows-latest, 3.14)" in report["missing"]
    cell = report["cells"][0]
    distribution = cell["suites"]["distribution"]
    assert distribution["cases"] == ["test_wheel[left]", "test_wheel[right]"]
    assert distribution["installed_python"] == "3.14.10"
    assert distribution["installed_python"] != cell["runner"]["python"]
    runtime = distribution["installed_runtime"]
    assert runtime == cell["suites"]["methods"]["installed_runtime"]
    assert runtime == {
        "python": "3.14.10",
        "implementation": "cpython",
        "platform": "darwin",
        "machine": "arm64",
        "build": "3.14.10 (main, Nov 30 2026, 14:22:42) [Clang 17.0.0]",
    }
    assert "no runner authentication or release authorization" in report["scope"]


def test_review_full_matrix_is_local_only(
    checkout: tuple[Path, Path],
    capsys: pytest.CaptureFixture[str],
) -> None:
    root, cells = checkout
    contract = matrix._contract(root)
    for system in ("Linux", "Darwin", "Windows"):
        for minor in ("3.11", "3.12", "3.13", "3.14", "3.15"):
            _cell(contract, cells / f"{system}-{minor}", system=system, minor=minor)
    assert matrix.main(["review", "--root", str(root), "--cells", str(cells)]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["status"] == "complete_local_matrix"
    assert report["missing"] == report["errors"] == []
    assert {item["os"] for item in report["cells"]} == {
        "ubuntu-24.04",
        "macos-latest",
        "windows-latest",
    }
    assert "no runner authentication or release authorization" in report["scope"]


def test_review_does_not_count_duplicate_cells(checkout: tuple[Path, Path]) -> None:
    root, cells = checkout
    _cell(matrix._contract(root), cells / "first")
    shutil.copytree(cells / "first", cells / "duplicate")
    report = matrix.review(root, cells)
    assert report["status"] == "invalid"
    assert report["cells"] == []
    assert report["errors"] == ["duplicate cell: distribution (macos-latest, 3.14)"]
    assert "distribution (macos-latest, 3.14)" in report["missing"]


@pytest.mark.parametrize(
    ("fault", "reason"),
    [
        ("log_tamper", "SHA-256 seal"),
        ("mixed_shas", "source_after differs"),
        ("debian", "runner is not macOS, Windows or Ubuntu"),
        ("malformed_machine", "runner is not macOS, Windows or Ubuntu"),
        ("hidden_selection", "unexpected commands"),
        ("skipped", "JUnit must report all authored cases passing"),
        ("zero", "JUnit must report all authored cases passing"),
        ("duplicate_case", "duplicate or missing JUnit cases"),
        ("wrong_test_source", "wrong-source JUnit case"),
        ("wrong_report_build", "cell result disagrees with retained evidence"),
        ("wrong_suite_digest", "cell suite digests disagree"),
    ],
)
def test_resealed_but_inconsistent_evidence_is_not_a_cell(
    checkout: tuple[Path, Path],
    fault: str,
    reason: str,
) -> None:
    root, cells = checkout
    cell = cells / "inconsistent"
    record = _cell(matrix._contract(root), cell, system="Linux", minor="3.13")
    if fault == "log_tamper":
        (cell / "sync.log").write_bytes(b"corrupted after sealing")
    elif fault == "mixed_shas":
        record["source_after"] = {**record["source_after"], "commit": "a" * 40}
        _json(cell / "cell.json", record)
    elif fault in {"debian", "malformed_machine"}:
        changes = {"distribution": "debian"} if fault == "debian" else {"machine": " "}
        _json(cell / "validator.log", {**record["result"]["runner"], **changes})
    elif fault == "hidden_selection":
        record["commands"][-2]["argv"].extend(["-k", "left"])
        _json(cell / "cell.json", record)
    elif fault == "skipped":
        path = cell / "distribution.xml"
        path.write_bytes(path.read_bytes().replace(b'skipped="0"', b'skipped="1"'))
    elif fault == "zero":
        path = cell / "distribution.xml"
        path.write_bytes(path.read_bytes().replace(b'tests="2"', b'tests="0"'))
    elif fault == "duplicate_case":
        path = cell / "distribution.xml"
        path.write_bytes(
            path.read_bytes().replace(b"test_wheel[right]", b"test_wheel[left]")
        )
    elif fault == "wrong_test_source":
        path = cell / "distribution.xml"
        path.write_bytes(
            path.read_bytes().replace(
                b"tests/test_distribution.py", b"tests/test_other.py"
            )
        )
    elif fault == "wrong_report_build":
        result = record["result"]["suites"]["methods"]
        runtime = result["installed_runtime"]
        result["installed_runtime"] = {
            **runtime,
            "build": runtime["build"].replace("GCC 13.3.0", "GCC 14.2.0"),
        }
        _json(cell / "cell.json", record)
    else:
        record["suite_sha256"]["methods.xml"] = "0" * 64
        _json(cell / "cell.json", record)
    if fault != "log_tamper":
        _seal(cell)
    report = matrix.review(root, cells)
    assert report["status"] == "invalid"
    assert report["cells"] == []
    assert any(reason in error for error in report["errors"])


@pytest.mark.parametrize("suite", ["distribution", "methods"])
def test_resealed_installed_runtime_contradictions_are_not_cells(
    checkout: tuple[Path, Path], suite: str
) -> None:
    root, cells = checkout
    contract = matrix._contract(root)
    control = _cell(contract, cells / "control", system="Linux", minor="3.13")
    runtime = control["result"]["suites"][suite]["installed_runtime"]
    marker = _runtime_marker(suite, runtime, contract.package_version)
    expected: dict[str, str] = {}

    def stage(
        name: str,
        transcript: bytes,
        reason: str,
        reported: dict[str, Any] | None = None,
    ) -> None:
        cell = cells / name
        record = _cell(contract, cell, system="Linux", minor="3.13")
        path = cell / f"{suite}.log"
        header, _, _ = path.read_bytes().partition(b"\n")
        path.write_bytes(header + b"\n" + transcript + b"\n")
        if reported is not None:
            result = record["result"]["suites"][suite]
            result["installed_python"] = reported["python"]
            result["installed_runtime"] = reported
        record["suite_sha256"] = _suite_sha256(cell)
        _json(cell / "cell.json", record)
        _seal(cell)
        expected[name] = reason

    marker_error = "missing, malformed, or ambiguous installed-wheel marker"
    stage("missing", b"", marker_error)
    stage("embedded", b"runner output: " + marker, marker_error)
    stage("duplicate", marker + b"\n" + marker, marker_error)
    stage("malformed-json", marker[:-1], "Expecting")
    stage(
        "duplicate-key",
        marker.replace(b'"python": ', b'"python": "", "python": ', 1),
        "duplicate JSON key",
    )
    stage(
        "version-only",
        _runtime_marker(suite, runtime["python"], contract.package_version),
        "expected a JSON object"
        if suite == "distribution"
        else "methods: invalid installed CPython identity",
    )

    version = runtime["python"]
    build = runtime["build"]
    identity_error = f"{suite}: invalid installed CPython identity"
    runner_error = f"{suite}: installed platform or machine differs from the runner"
    build_error = f"{suite}: invalid installed CPython build"
    different = "the suites used different installed Python builds"
    runner = control["result"]["runner"]
    stage(
        "runner-payload",
        _runtime_marker(suite, runner, contract.package_version),
        identity_error,
        runner,
    )
    missing_build = {key: value for key, value in runtime.items() if key != "build"}
    stage(
        "missing-build",
        _runtime_marker(suite, missing_build, contract.package_version),
        identity_error,
        missing_build,
    )
    build_details = build.removeprefix(version)
    for name, changes, reason in (
        ("mistyped-build", {"build": None}, identity_error),
        (
            "non-cpython",
            {"implementation": "pypy"},
            f"{suite}: installed interpreter is not CPython",
        ),
        ("other-platform", {"platform": "win32"}, runner_error),
        ("other-machine", {"machine": "aarch64"}, runner_error),
        (
            "wrong-minor",
            {"python": "3.14.10", "build": "3.14.10" + build_details},
            f"{suite}: installed Python differs from target 3.13",
        ),
        (
            "other-patch",
            {"python": "3.13.11", "build": "3.13.11" + build_details},
            different,
        ),
        ("patch-only-build", {"build": version}, build_error),
        (
            "inconsistent-build-version",
            {"build": "3.13.11" + build_details},
            build_error,
        ),
        (
            "same-patch-other-build",
            {"build": build.replace("GCC 13.3.0", "GCC 14.2.0")},
            different,
        ),
    ):
        reported = {**runtime, **changes}
        stage(
            name,
            _runtime_marker(suite, reported, contract.package_version),
            reason,
            reported,
        )

    report = matrix.review(root, cells)
    assert report["status"] == "invalid"
    assert report["cells"] == [control["result"]]
    assert len(report["errors"]) == len(expected)
    for error in report["errors"]:
        cell_name, _, diagnostic = error.partition(": ")
        assert expected.pop(cell_name) in diagnostic
    assert not expected


@pytest.mark.parametrize(
    "donor_system", ["Darwin", "Linux"], ids=["other-attempt", "other-os"]
)
@pytest.mark.parametrize(
    ("suffixes", "reason"),
    [
        (("log", "xml"), "transcript context differs"),
        (("xml",), "JUnit context differs"),
    ],
    ids=["both-suite-files", "report-only"],
)
def test_resealed_methods_splice_cannot_supply_a_cell(
    checkout: tuple[Path, Path],
    donor_system: str,
    suffixes: tuple[str, ...],
    reason: str,
) -> None:
    root, cells = checkout
    contract = matrix._contract(root)
    recipient = cells / "receipt"
    recipient_id = "1" * 32
    record = _cell(contract, recipient, collection_id=recipient_id)
    donor = cells.parent / "donor"
    _cell(
        contract,
        donor,
        system=donor_system,
        # Isolate the host binding by even reusing the ID for the other OS.
        collection_id="2" * 32 if donor_system == "Darwin" else recipient_id,
    )
    for suffix in suffixes:
        shutil.copyfile(donor / f"methods.{suffix}", recipient / f"methods.{suffix}")
    record["suite_sha256"] = _suite_sha256(recipient)
    _json(recipient / "cell.json", record)
    _seal(recipient)

    report = matrix.review(root, cells)
    assert report["status"] == "invalid"
    assert report["cells"] == []
    assert len(report["errors"]) == 1
    assert f"methods: {reason}" in report["errors"][0]


@pytest.mark.parametrize(
    "actual",
    [b"Changed packaging input\n", b"Original README\r\n"],
    ids=["clean-filter", "crlf"],
)
def test_filter_hidden_tracked_readme_refuses_collection(
    checkout: tuple[Path, Path], actual: bytes
) -> None:
    root, cells = checkout
    if not actual.endswith(b"\r\n"):
        subprocess.run(
            [
                "git",
                "config",
                "filter.fixture.clean",
                "cat >/dev/null && printf 'Original README\\n'",
            ],
            cwd=root,
            check=True,
            capture_output=True,
        )
    readme = root / "README.md"
    readme.write_bytes(actual)
    # Refresh the index stat cache using the normalized content, not the raw bytes.
    subprocess.run(
        ["git", "add", "--renormalize", "--", "README.md"],
        cwd=root,
        check=True,
        capture_output=True,
    )
    subprocess.run(
        ["git", "diff", "--cached", "--quiet", "HEAD", "--", "README.md"],
        cwd=root,
        check=True,
        capture_output=True,
    )
    committed = subprocess.check_output(["git", "show", "HEAD:README.md"], cwd=root)
    assert readme.read_bytes() != committed
    status = subprocess.run(
        ["git", "status", "--porcelain=v1"], cwd=root, check=True, capture_output=True
    )
    assert status.stdout == b""

    output = cells / "new-cell"
    with pytest.raises(
        matrix.EvidenceError,
        match="checkout tracked file differs from commit: README.md",
    ):
        matrix.collect(root, "3.14", output)
    assert not output.exists()


@pytest.mark.parametrize(
    ("tracked", "renamed", "input_name"),
    [
        ("README.md", "readme.md", "README.md"),
        ("docs", "Docs", "docs/release_check.py"),
    ],
    ids=["filename", "parent"],
)
def test_case_only_tracked_rename_refuses_collection(
    checkout: tuple[Path, Path], tracked: str, renamed: str, input_name: str
) -> None:
    root, cells = checkout
    original = root / tracked
    intermediate = root / "case-change"
    original.rename(intermediate)
    intermediate.rename(root / renamed)
    names = {entry.name for entry in root.iterdir()}
    assert renamed in names and tracked not in names
    assert not matrix._git(root, "diff", "--cached", "--name-only")

    # Exercise exact spelling even when Git detects the rename before this check.
    reason = f"checkout tracked path spelling differs from commit: {input_name}"
    tree = matrix._git(root, "rev-parse", "HEAD^{tree}").decode().strip()
    with pytest.raises(matrix.EvidenceError) as error:
        matrix._tree_inputs(root, tree, None)
    assert str(error.value) == reason

    if matrix._git(
        root,
        "status",
        "--porcelain=v1",
        "--untracked-files=all",
        "--ignore-submodules=none",
    ):
        reason = "checkout is not clean"
    output = cells / "new-cell"
    with pytest.raises(matrix.EvidenceError) as error:
        matrix.collect(root, "3.14", output)
    assert str(error.value) == reason
    assert not output.exists()


def test_matrix_does_not_traverse_tracked_directory_link(
    checkout: tuple[Path, Path],
) -> None:
    root, cells = checkout
    directory = root / "docs"
    target = cells / "relocated-docs"
    directory.rename(target)
    _directory_link(directory, target)

    tree = matrix._git(root, "rev-parse", "HEAD^{tree}").decode().strip()
    with pytest.raises(matrix.EvidenceError) as error:
        matrix._tree_inputs(root, tree, None)
    assert str(error.value) == (
        "tracked path traverses a non-directory or link: docs/release_check.py"
    )


def test_ignored_source_inputs_refuse_collection_before_output_creation(
    checkout: tuple[Path, Path],
) -> None:
    root, cells = checkout
    stale = root / "build/lib/fep_formal"
    stale.mkdir(parents=True)
    (stale / "unexpected.py").write_text(
        "# ignored file carried by an unsound build\n", encoding="utf-8"
    )
    output = cells / "new-cell"
    with pytest.raises(matrix.EvidenceError, match="checkout contains extra files"):
        matrix.collect(root, "3.14", output)
    assert not output.exists()


def _directory_link(link: Path, target: Path) -> None:
    try:
        link.symlink_to(target, target_is_directory=True)
    except (NotImplementedError, OSError) as exc:
        pytest.skip(f"directory symlinks unavailable: {exc}")


def _invalid_cli(command: str, root: Path, destination: Path, cwd: Path) -> str:
    options = ["--python", "3.11", "--output"] if command == "collect" else ["--cells"]
    call = subprocess.run(
        [
            sys.executable,
            "-I",
            str(PROJECT / "docs/distribution_matrix.py"),
            command,
            "--root",
            str(root),
            *options,
            str(destination),
        ],
        cwd=cwd,
        capture_output=True,
        text=True,
        check=False,
        timeout=10,
    )
    assert call.returncode == 1, call.stderr or call.stdout
    assert call.stderr == ""
    report = json.loads(call.stdout)
    assert report["status"] == "invalid"
    assert len(report["errors"]) == 1
    return report["errors"][0]


@pytest.mark.parametrize("command", ["collect", "review"])
def test_cli_refuses_git_configured_different_worktree(
    checkout: tuple[Path, Path], command: str
) -> None:
    root, cells = checkout
    other = root.with_name("SOURCE")
    if other.exists():
        other = root.with_name("other-source")
    other.mkdir()
    matrix._git(root, "config", "core.worktree", str(other))
    top_level = matrix._git(root, "rev-parse", "--show-toplevel").decode().strip()
    assert other.samefile(top_level)

    destination = cells / "unused" if command == "collect" else cells
    assert _invalid_cli(command, root, destination, cells) == (
        "--root must be the checkout's top level"
    )
    if command == "collect":
        assert not destination.exists()


@pytest.mark.skipif(os.name == "nt", reason="Win32 paths cannot contain newlines")
def test_review_preserves_newlines_in_reported_root(
    checkout: tuple[Path, Path],
) -> None:
    root, cells = checkout
    moved = root.with_name(root.name + "\r\n")
    root.rename(moved)

    report = matrix.review(moved, cells)
    assert report["status"] == "partial"
    assert report["errors"] == []


@pytest.mark.parametrize("command", ["collect", "review"])
@pytest.mark.parametrize("spelling", ["direct", "symlink", "case"])
def test_cli_refuses_checkout_directory_alias(
    checkout: tuple[Path, Path], command: str, spelling: str
) -> None:
    root, cells = checkout
    alias = root
    if spelling == "symlink":
        alias = cells / "checkout-alias"
        _directory_link(alias, root)
    elif spelling == "case":
        alias = root.with_name(root.name.upper())
        if not alias.exists() or not alias.samefile(root):
            pytest.skip("the checkout filesystem distinguishes case")
    destination = alias / "docs"
    if command == "collect":
        destination /= "new-cell"
        expected = "--output must be outside the checkout"
    else:
        expected = "--cells must be a real directory outside the checkout"

    assert _invalid_cli(command, root, destination, cells) == expected
    if command == "collect":
        assert not (root / "docs" / "new-cell").exists()


def test_review_accepts_external_cells_through_an_ancestor_link(
    checkout: tuple[Path, Path],
) -> None:
    root, cells = checkout
    ancestor = cells.parent
    evidence_parent = ancestor / "evidence"
    evidence_parent.mkdir()
    actual = evidence_parent / "cells"
    actual.mkdir()
    alias = ancestor / "external-alias"
    _directory_link(alias, evidence_parent)
    cell = _cell(matrix._contract(root), actual / "receipt")

    report = matrix.review(root, alias / actual.name)
    assert report["status"] == "partial"
    assert report["cells"] == [cell["result"]]


@pytest.mark.parametrize("command", ["collect", "review"])
def test_cli_reports_root_symlink_loop_as_invalid(tmp_path: Path, command: str) -> None:
    root = tmp_path / "loop-root"
    destination = tmp_path / "unused"
    _directory_link(root, Path(root.name))

    # The same real loop exercises pathlib's RuntimeError on 3.11 and 3.12.
    assert root.name in _invalid_cli(command, root, destination, tmp_path)
    assert not destination.exists()


@pytest.mark.parametrize("command", ["collect", "review"])
def test_cli_reports_evidence_parent_symlink_loop_as_invalid(
    checkout: tuple[Path, Path], command: str
) -> None:
    root, cells = checkout
    loop = cells / "loop-parent"
    _directory_link(loop, Path(loop.name))
    assert loop.name in _invalid_cli(command, root, loop / "new-cell", cells)
    assert list(cells.iterdir()) == [loop]


def test_review_does_not_follow_child_symlinks(checkout: tuple[Path, Path]) -> None:
    root, cells = checkout
    original = cells.parent / "elsewhere"
    _cell(matrix._contract(root), original, system="Windows")
    _directory_link(cells / "borrowed", original)
    report = matrix.review(root, cells)
    assert report["status"] == "invalid"
    assert report["errors"] == [
        "borrowed: cell directory must not be a symlink or reparse point"
    ]
    assert report["cells"] == []
