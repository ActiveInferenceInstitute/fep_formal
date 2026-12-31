"""Release gate: version/date agreement, changelog section and hosted CI."""

from __future__ import annotations

import importlib.util
import json
import os
import shutil
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path
from types import ModuleType

import pytest
import yaml

PROJECT_ROOT = Path(__file__).resolve().parent.parent
_REAL_RUN = subprocess.run
_SOURCES = (
    "pyproject.toml",
    "compat/fep-lean/pyproject.toml",
    "src/fep_formal/__init__.py",
    "src/fep_formal/output/release_bundle/_constants.py",
    "CITATION.cff",
    "docs/manuscript/config.yaml",
    "docs/manuscript/preamble.md",
    "config/settings.yaml",
    ".aii/config.yaml",
    "uv.lock",
    "CHANGELOG.md",
)


def _module() -> ModuleType:
    spec = importlib.util.spec_from_file_location(
        "release_check", PROJECT_ROOT / "docs" / "release_check.py"
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def _copy_sources(root: Path) -> Path:
    for relative in _SOURCES:
        target = root / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(PROJECT_ROOT / relative, target)
    return root


def _source_git(root: Path, *args: str, input: bytes | None = None) -> str:
    result = _REAL_RUN(
        ["git", "-c", "core.fsmonitor=false", *args],
        cwd=root,
        check=True,
        capture_output=True,
        env={
            key: value
            for key, value in os.environ.items()
            if not key.upper().startswith("GIT_")
        },
        input=input,
    )
    return result.stdout.decode("utf-8").strip()


def _commit_index(root: Path) -> str:
    _source_git(
        root,
        "-c",
        "user.name=Fixture",
        "-c",
        "user.email=fixture@example.invalid",
        "-c",
        "commit.gpgsign=false",
        "commit",
        "-qm",
        "Release inputs",
    )
    return _source_git(root, "rev-parse", "HEAD")


def _commit_release_source(root: Path) -> str:
    _source_git(root, "add", "--all")
    return _commit_index(root)


def _init_release_history(root: Path) -> str:
    _source_git(root, "init", "--template=", "-q", "--object-format=sha1")
    _source_git(root, "config", "core.autocrlf", "false")
    return _commit_release_source(root)


@pytest.fixture(scope="module")
def hosted_source(tmp_path_factory: pytest.TempPathFactory) -> tuple[Path, str]:
    root = _copy_sources(tmp_path_factory.mktemp("hosted-source"))
    return root, _init_release_history(root)


def test_repository_metadata_agrees_on_one_release() -> None:
    check = _module()
    release = check.read_release(PROJECT_ROOT)
    assert check.metadata_errors(PROJECT_ROOT) == ()
    assert release.version == check.read_versions(PROJECT_ROOT)["pyproject.toml"]
    assert release.date == check.read_dates(PROJECT_ROOT)["CITATION.cff"]


@pytest.mark.parametrize(
    ("relative", "old", "new", "message"),
    [
        (
            "pyproject.toml",
            '\nversion = "',
            '\nversion = "9.9.9" #',
            "pyproject.toml",
        ),
        (
            "src/fep_formal/__init__.py",
            '__version__ = "',
            '__version__ = "0.',
            "__init__",
        ),
        (
            "compat/fep-lean/pyproject.toml",
            '\nversion = "',
            '\nversion = "9.9.9" #',
            "compat/fep-lean",
        ),
        (
            "compat/fep-lean/pyproject.toml",
            "fep-formal==2.6.0",
            "fep-formal==9.9.9",
            "dependency",
        ),
        (
            "pyproject.toml",
            "requires = [",
            'requires = ["setuptools>=77.0.3"] # ',
            "pyproject.toml build system must require setuptools>=84.1.0",
        ),
        (
            "compat/fep-lean/pyproject.toml",
            "requires = [",
            'requires = ["setuptools>=77.0.3"] # ',
            "compat/fep-lean/pyproject.toml build system must require setuptools>=84.1.0",
        ),
        (
            "pyproject.toml",
            "requires = [",
            'requires = "setuptools>=84.1.0" # ',
            "pyproject.toml build system must require setuptools>=84.1.0",
        ),
        (
            "src/fep_formal/output/release_bundle/_constants.py",
            "_MINIMUM_SPDX_SETUPTOOLS_REQUIREMENT = ",
            "_UNRELATED = ",
            "release bundle lacks the setuptools build requirement",
        ),
        ("CITATION.cff", "date-released: ", "date-released: 1999-01-01 #", "CITATION"),
        (
            "docs/manuscript/config.yaml",
            "  version: ",
            "  version: 0.0.1 #",
            "manuscript",
        ),
        ("config/settings.yaml", "  version: ", "  version: 0.0.1 #", "settings"),
        (
            "CITATION.cff",
            "This implementation",
            "The 0.0.1 implementation",
            "abstract names a stale implementation",
        ),
        (
            ".aii/config.yaml",
            "current_release: v",
            "current_release: ",
            "current_release",
        ),
        (".aii/config.yaml", "Release v", "Release v0.0.", ".aii"),
        (".aii/config.yaml", "updated: '", "updated: '1999-01-01' #", ".aii"),
    ],
)
def test_any_metadata_drift_is_reported(
    tmp_path: Path, relative: str, old: str, new: str, message: str
) -> None:
    check = _module()
    root = _copy_sources(tmp_path)
    path = root / relative
    text = path.read_text(encoding="utf-8")
    assert old in text
    path.write_text(text.replace(old, new, 1), encoding="utf-8")
    errors = check.metadata_errors(root)
    assert errors and any(message in error for error in errors)


def test_published_tag_is_checked_separately_from_preparation(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    check = _module()
    root = _copy_sources(tmp_path)
    sidecar = root / ".aii/config.yaml"
    published = yaml.safe_load(sidecar.read_text())["provenance"]["current_release"]
    args = ["--root", str(root), "--published-tag", published]
    assert check.main(args) == 0
    original = sidecar.read_text()
    sidecar.write_text(
        original.replace(f"current_release: {published}", "current_release: v0.0.1")
    )
    assert check.main(args) == 1
    assert "provenance.current_release" in capsys.readouterr().err
    sidecar.write_text(original)
    check.bump(root, "9.8.7", "2031-02-03")
    assert (
        yaml.safe_load(sidecar.read_text())["provenance"]["current_release"]
        == published
    )


def test_missing_changelog_section_is_reported(tmp_path: Path) -> None:
    check = _module()
    root = _copy_sources(tmp_path)
    release = check.read_release(root)
    changelog = root / "CHANGELOG.md"
    changelog.write_text(
        changelog.read_text(encoding="utf-8").replace(
            f"## {release.version} — {release.date}", "## Unreleased", 1
        ),
        encoding="utf-8",
    )
    assert any("CHANGELOG" in error for error in check.metadata_errors(root))


_SHA = "a" * 40
_RUN_ID = 23456789012
_ATTEMPT = 2


def _workflow_run(sha: str, **overrides: object) -> dict[str, object]:
    return {
        "id": _RUN_ID,
        "run_number": 312,
        "run_attempt": _ATTEMPT,
        "head_sha": sha,
        "head_branch": "main",
        "event": "push",
        "path": ".github/workflows/ci.yml",
        "status": "completed",
        "conclusion": "success",
        **overrides,
    }


def _jobs(sha: str = _SHA, **overrides: str) -> list[dict[str, object]]:
    check = _module()
    names = ["changes", "python", "static", "lean", "render-deps", "render"] + [
        f"distribution ({os}, 3.{minor})"
        for os in ("ubuntu-24.04", "macos-latest", "windows-latest")
        for minor in range(11, 16)
    ]
    jobs: list[dict[str, object]] = []
    for index, name in enumerate([*names, "documentation"], start=1):
        required = (
            check._DISTRIBUTION_STEPS
            if name.startswith("distribution (")
            else check._REQUIRED_JOB_STEPS.get(name, ())
        )
        steps = [
            {
                "name": step,
                "number": number,
                "status": "completed",
                "conclusion": "success",
            }
            for number, step in enumerate(required, start=1)
        ]
        if name == "lean":
            steps.append(
                {
                    "name": "Fresh native API and ordinary CLI supplement v1",
                    "number": len(steps) + 1,
                    "status": "completed",
                    "conclusion": "skipped",
                }
            )
        jobs.append(
            {
                "id": _RUN_ID + index,
                "name": name,
                "status": "completed",
                "conclusion": overrides.get(
                    name, "skipped" if name == "documentation" else "success"
                ),
                "run_id": _RUN_ID,
                "run_attempt": _ATTEMPT,
                "head_sha": sha,
                "steps": steps,
            }
        )
    return jobs


def test_required_hosted_inventory_matches_main_push_workflow() -> None:
    check = _module()
    workflow = yaml.safe_load(
        (PROJECT_ROOT / ".github" / "workflows" / check.WORKFLOW).read_text(
            encoding="utf-8"
        )
    )
    jobs = workflow["jobs"]
    matrix = jobs["distribution"]["strategy"]["matrix"]
    assert (
        tuple(
            f"distribution ({os}, {python})"
            for os in matrix["os"]
            for python in matrix["python"]
        )
        == check.DISTRIBUTION_CELLS
    )
    assert (
        tuple(step["name"] for step in jobs["distribution"]["steps"] if "name" in step)
        == check._DISTRIBUTION_STEPS
    )
    assert check._REQUIRED_JOB_STEPS.keys() == set(check.REQUIRED_JOBS)
    # These guards run on a successful main push, unlike debug/supplement steps.
    main_push_conditions = {
        None,
        "always()",
        (
            "(github.event_name != 'workflow_dispatch' || "
            "inputs.native_supplement_profile != 'native-api-cli-supplement-v1')"
        ),
        "${{ !cancelled() && steps.python_remainder.outcome != 'skipped' }}",
        (
            "${{ !cancelled() && steps.python_remainder.outcome != 'skipped' "
            "&& steps.live_chrome.outcome != 'skipped' }}"
        ),
    }
    for job_id, required in {
        **check._REQUIRED_JOB_STEPS,
        "distribution": check._DISTRIBUTION_STEPS,
    }.items():
        assert jobs[job_id].get("name", job_id) == job_id
        assert required and len(set(required)) == len(required), job_id
        for name in required:
            steps = [s for s in jobs[job_id]["steps"] if s.get("name") == name]
            assert len(steps) == 1, (job_id, name)
            assert steps[0].get("if") in main_push_conditions, (job_id, name)
            assert steps[0].get("continue-on-error", False) is False, (job_id, name)


def _stub_hosted_commands(
    monkeypatch: pytest.MonkeyPatch,
    sha: str,
    *,
    runs: object,
    jobs: object = None,
    canonical_sha: str | None = None,
    runs_after_jobs: object = None,
    source_after_run_recheck: dict[str, str] | None = None,
    after_head_read: Callable[[bool], None] | None = None,
    after_run_recheck: Callable[[], None] | None = None,
) -> ModuleType:
    repo = "repos/ActiveInferenceInstitute/fep_formal"
    source = {
        "origin": sha,
        "canonical": sha if canonical_sha is None else canonical_sha,
    }
    git_commands = {
        "cat-file",
        "ls-files",
        "ls-remote",
        "ls-tree",
        "rev-parse",
        "status",
    }
    head_query = ("rev-parse", "HEAD")
    origin_query = ("ls-remote", "--exit-code", "origin", "refs/heads/main")
    run_query = (
        f"{repo}/actions/workflows/ci.yml/runs"
        f"?branch=main&event=push&head_sha={sha}&per_page=100"
    )
    job_query = f"{repo}/actions/runs/{_RUN_ID}/attempts/{_ATTEMPT}/jobs?per_page=100"
    jobs_read = False

    def run(
        args: tuple[str, ...], **kwargs: object
    ) -> subprocess.CompletedProcess[bytes]:
        nonlocal jobs_read
        if args[0] == "git":
            git_args = next(
                (args[i:] for i, arg in enumerate(args) if arg in git_commands), ()
            )
            if git_args == origin_query:
                return subprocess.CompletedProcess(
                    args, 0, stdout=f"{source['origin']}\trefs/heads/main\n".encode()
                )
            if git_args and git_args[0] != "ls-remote":
                key = "head" if git_args == head_query else git_args[0]
                result = (
                    subprocess.CompletedProcess(args, 0, stdout=source[key].encode())
                    if key in source
                    else _REAL_RUN(args, **kwargs)
                )
                if git_args == head_query and after_head_read is not None:
                    after_head_read(jobs_read)
                return result
        if args[:-1] != ("gh", "api", "--hostname", "github.com"):
            pytest.fail(f"unexpected command: {args}")
        endpoint = args[-1]
        if endpoint == f"{repo}/git/ref/heads/main":
            payload: object = {
                "ref": "refs/heads/main",
                "object": {"type": "commit", "sha": source["canonical"]},
            }
        elif endpoint == run_query:
            payload = (
                runs_after_jobs if jobs_read and runs_after_jobs is not None else runs
            )
            if jobs_read:
                if source_after_run_recheck is not None:
                    source.update(source_after_run_recheck)
                if after_run_recheck is not None:
                    after_run_recheck()
        elif endpoint == job_query:
            jobs_read = True
            payload = jobs
        else:
            pytest.fail(f"unexpected endpoint: {endpoint}")
        if isinstance(payload, Exception):
            raise payload
        body = (
            payload
            if isinstance(payload, str)
            else json.dumps(payload, ensure_ascii=False)
        )
        return subprocess.CompletedProcess(args, 0, stdout=body.encode("utf-8"))

    check = _module()
    monkeypatch.setattr(check.subprocess, "run", run)
    return check


def _stub_qualifying_hosted_commands(
    monkeypatch: pytest.MonkeyPatch,
    sha: str,
    *,
    after_run_recheck: Callable[[], None] | None = None,
) -> ModuleType:
    jobs = _jobs(sha)
    return _stub_hosted_commands(
        monkeypatch,
        sha,
        runs={"total_count": 1, "workflow_runs": [_workflow_run(sha)]},
        jobs={"total_count": len(jobs), "jobs": jobs},
        after_run_recheck=after_run_recheck,
    )


def _hosted_refusal(
    check: ModuleType,
    capsys: pytest.CaptureFixture[str],
    *,
    root: Path,
    notes: Path | None = None,
) -> list[str]:
    args = ["--root", str(root), "--hosted", "--json"]
    if notes is not None:
        args += ["--notes", str(notes)]
    assert check.main(args) == 1
    report = json.loads(capsys.readouterr().out)
    assert "hosted" not in report
    if notes is not None:
        assert not notes.exists()
    return report["errors"]


def test_hosted_ci_accepts_complete_matrix_from_newest_push_attempt(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    hosted_source: tuple[Path, str],
) -> None:
    root, sha = hosted_source
    older = _workflow_run(sha, id=_RUN_ID - 1, run_number=311, conclusion="failure")
    # UTF-8 for Á includes a byte that CP1252 cannot decode.
    newest = _workflow_run(sha, display_title="Ámbito de validación")
    runs = {"total_count": 2, "workflow_runs": [older, newest]}
    jobs = _jobs(sha)
    job_inventory = {"total_count": len(jobs), "jobs": jobs}

    check = _stub_hosted_commands(monkeypatch, sha, runs=runs, jobs=job_inventory)
    assert check.main(["--root", str(root), "--hosted", "--json"]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["errors"] == []
    assert report["hosted"] == {"sha": sha, "run_id": _RUN_ID, "run_attempt": _ATTEMPT}

    # A mirror or fork can agree with HEAD when canonical main does not.
    check = _stub_hosted_commands(
        monkeypatch, sha, runs=runs, jobs=job_inventory, canonical_sha="b" * 40
    )
    assert _hosted_refusal(check, capsys, root=root) == [
        "HEAD is not canonical refs/heads/main"
    ]

    for changed_runs, message in (
        (
            [older, newest, _workflow_run(sha, id=_RUN_ID + 1, run_number=313)],
            "latest run or attempt changed",
        ),
        (
            [older, _workflow_run(sha, run_attempt=_ATTEMPT + 1)],
            "latest run or attempt changed",
        ),
        (
            [older, _workflow_run(sha, status="in_progress", conclusion=None)],
            "not completed ('in_progress')",
        ),
    ):
        check = _stub_hosted_commands(
            monkeypatch,
            sha,
            runs=runs,
            jobs=job_inventory,
            runs_after_jobs={
                "total_count": len(changed_runs),
                "workflow_runs": changed_runs,
            },
        )
        errors = _hosted_refusal(check, capsys, root=root)
        assert any(message in error for error in errors), errors


@pytest.mark.parametrize(
    ("preamble_eol", "heading_eol", "body_eol"),
    [("\n", "\n", "\n"), ("\r", "\r", "\r"), ("\r", "\r\n", "\n")],
    ids=["lf", "cr", "mixed"],
)
def test_hosted_ci_checks_and_extracts_notes_across_changelog_line_endings(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    preamble_eol: str,
    heading_eol: str,
    body_eol: str,
) -> None:
    root = _copy_sources(tmp_path / "source")
    release = _module().read_release(root)
    heading = f"## {release.version} — {release.date} — Current release"
    changelog = (
        f"## Unreleased{preamble_eol}{preamble_eol}"
        f"- Future change{preamble_eol}{preamble_eol}"
        f"{heading}{heading_eol}{heading_eol}"
        f"- First note{body_eol}{body_eol}"
        f"- Second note{body_eol}{body_eol}"
        f"## Previous release{body_eol}{body_eol}- Previous change{body_eol}"
    )
    (root / "CHANGELOG.md").write_bytes(changelog.encode("utf-8"))
    sha = _init_release_history(root)

    check = _stub_qualifying_hosted_commands(monkeypatch, sha)
    destination = tmp_path / "notes.md"
    args = ["--root", str(root), "--hosted", "--json", "--notes", str(destination)]
    assert check.main(args) == 0
    assert json.loads(capsys.readouterr().out) == {
        "version": release.version,
        "date": release.date,
        "errors": [],
        "hosted": {"sha": sha, "run_id": _RUN_ID, "run_attempt": _ATTEMPT},
    }
    assert destination.read_text(encoding="utf-8") == (
        f"{heading}\n\n- First note\n\n- Second note\n"
    )


@pytest.mark.parametrize(
    "change_after_final_head", [False, True], ids=["stable", "changed-after-check"]
)
def test_hosted_ci_prints_accepted_identity_and_writes_buffered_notes(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    change_after_final_head: bool,
) -> None:
    root = _copy_sources(tmp_path / "source")
    changelog = root / "CHANGELOG.md"
    destination = tmp_path / "notes.md"

    release = _module().read_release(root)
    heading = f"## {release.version} — {release.date}"
    pinned_notes = f"{heading}\n\nNotes from the qualified checkout.\n"
    later_notes = f"{heading}\n\nNotes from a later checkout.\n"
    changelog.write_text(pinned_notes, encoding="utf-8")
    sha = _init_release_history(root)

    def after_head_read(after_jobs: bool) -> None:
        if after_jobs and change_after_final_head:
            changelog.write_text(later_notes, encoding="utf-8")

    jobs = _jobs(sha)
    check = _stub_hosted_commands(
        monkeypatch,
        sha,
        runs={"total_count": 1, "workflow_runs": [_workflow_run(sha)]},
        jobs={"total_count": len(jobs), "jobs": jobs},
        after_head_read=after_head_read,
    )
    args = ["--root", str(root), "--hosted", "--notes", str(destination)]
    assert check.main(args) == 0
    out = capsys.readouterr().out
    assert f"canonical main SHA {sha}" in out
    assert f"GitHub run ID {_RUN_ID}, attempt {_ATTEMPT}" in out
    if change_after_final_head:
        assert changelog.read_text(encoding="utf-8") == later_notes
    assert destination.read_text(encoding="utf-8") == pinned_notes


@pytest.mark.parametrize(
    "foreign_input", ["version", "changelog", "missing-changelog", "replace-ref"]
)
def test_hosted_ci_uses_pinned_inputs_with_a_foreign_checkout_or_replacement(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    foreign_input: str,
) -> None:
    root = _copy_sources(tmp_path / "source")
    check = _module()
    release = check.read_release(root)
    changelog = root / "CHANGELOG.md"
    pinned_notes = f"## {release.version} — {release.date}\n\nNotes from main.\n"
    if foreign_input == "missing-changelog":
        changelog.unlink()
    else:
        changelog.write_text(pinned_notes, encoding="utf-8")
    sha = _init_release_history(root)

    if foreign_input in {"version", "replace-ref"}:
        check.bump(root, "9.8.7", "2031-02-03")
        lock = root / "uv.lock"
        lock.write_text(
            lock.read_text(encoding="utf-8").replace(
                f'version = "{release.version}"', 'version = "9.8.7"', 1
            ),
            encoding="utf-8",
        )
    foreign = check.read_release(root)
    foreign_notes = f"## {foreign.version} — {foreign.date}\n\nNotes from B.\n"
    changelog.write_text(foreign_notes, encoding="utf-8")
    assert check.metadata_errors(root) == ()
    foreign_sha = _commit_release_source(root)
    _source_git(root, "switch", "--detach", "--quiet", sha)

    def change_checkout(after_jobs: bool) -> None:
        if not after_jobs:
            _source_git(root, "switch", "--detach", "--quiet", foreign_sha)

    def restore_checkout() -> None:
        _source_git(root, "switch", "--detach", "--quiet", sha)

    use_replacement = foreign_input == "replace-ref"
    if use_replacement:
        _source_git(root, "replace", sha, foreign_sha)

    # Keep B checked out during input reads, then restore A before the last
    # cleanliness and HEAD observations. Both hosted ref responses still name A.
    jobs = _jobs(sha)
    check = _stub_hosted_commands(
        monkeypatch,
        sha,
        runs={"total_count": 1, "workflow_runs": [_workflow_run(sha)]},
        jobs={"total_count": len(jobs), "jobs": jobs},
        after_head_read=None if use_replacement else change_checkout,
        after_run_recheck=None if use_replacement else restore_checkout,
    )
    destination = tmp_path / "notes.md"
    if foreign_input == "missing-changelog":
        errors = _hosted_refusal(check, capsys, root=root, notes=destination)
        assert any("CHANGELOG.md" in error for error in errors)
        assert changelog.read_text(encoding="utf-8") == foreign_notes
    else:
        args = ["--root", str(root), "--hosted", "--json", "--notes", str(destination)]
        assert check.main(args) == 0
        assert json.loads(capsys.readouterr().out) == {
            "version": release.version,
            "date": release.date,
            "errors": [],
            "hosted": {"sha": sha, "run_id": _RUN_ID, "run_attempt": _ATTEMPT},
        }
        assert destination.read_text(encoding="utf-8") == pinned_notes


@pytest.mark.parametrize("json_output", [False, True])
@pytest.mark.parametrize(
    "change_at_pin", [False, True], ids=["invalid-metadata", "changed-at-pin"]
)
def test_hosted_ci_does_not_report_approval_when_local_metadata_fails(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    json_output: bool,
    change_at_pin: bool,
) -> None:
    root = _copy_sources(tmp_path / "source")
    destination = tmp_path / "notes.md"

    def invalidate_metadata(after_jobs: bool) -> None:
        if not after_jobs:
            (root / "CITATION.cff").write_text("version: 0\n", encoding="utf-8")

    if not change_at_pin:
        invalidate_metadata(False)
    sha = _init_release_history(root)
    jobs = _jobs(sha)
    check = _stub_hosted_commands(
        monkeypatch,
        sha,
        runs={"total_count": 1, "workflow_runs": [_workflow_run(sha)]},
        jobs={"total_count": len(jobs), "jobs": jobs},
        after_head_read=invalidate_metadata if change_at_pin else None,
    )
    message = "working tree is not clean" if change_at_pin else "CITATION.cff"
    if json_output:
        errors = _hosted_refusal(check, capsys, root=root, notes=destination)
        assert any(message in error for error in errors)
    else:
        args = ["--root", str(root), "--hosted", "--notes", str(destination)]
        assert check.main(args) == 1
        captured = capsys.readouterr()
        assert not captured.out
        assert f"FAIL: {message}" in captured.err
        assert not destination.exists()


@pytest.mark.parametrize(
    ("moved", "message"),
    [
        ({"canonical": "b" * 40}, "HEAD is not canonical refs/heads/main"),
        ({"origin": "b" * 40}, "HEAD is not origin/main"),
        ({"head": "b" * 40}, "local HEAD changed"),
        ({"status": " M CHANGELOG.md"}, "working tree is not clean"),
        (dict.fromkeys(("canonical", "origin", "head"), "b" * 40), "origin/main"),
    ],
)
def test_hosted_ci_rejects_source_drift_even_when_run_is_unchanged(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    hosted_source: tuple[Path, str],
    moved: dict[str, str],
    message: str,
) -> None:
    root, sha = hosted_source
    jobs = _jobs(sha)
    check = _stub_hosted_commands(
        monkeypatch,
        sha,
        runs={"total_count": 1, "workflow_runs": [_workflow_run(sha)]},
        jobs={"total_count": len(jobs), "jobs": jobs},
        source_after_run_recheck=moved,
    )
    errors = _hosted_refusal(check, capsys, root=root, notes=tmp_path / "notes.md")
    assert any(message in error for error in errors)


@pytest.mark.parametrize("root_kind", ["nested", "foreign-environment"])
def test_hosted_ci_requires_the_requested_checkout(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    hosted_source: tuple[Path, str],
    root_kind: str,
) -> None:
    qualified, sha = hosted_source
    if root_kind == "nested":
        root = qualified / "docs"
        message = "--root must be the checkout's top level"
    else:
        root = _copy_sources(tmp_path / "requested")
        with (root / "CHANGELOG.md").open("a", encoding="utf-8") as changelog:
            changelog.write("\nNotes only in the requested checkout.\n")
        assert _init_release_history(root) != sha
        monkeypatch.setenv("GIT_DIR", str(qualified / ".git"))
        monkeypatch.setenv("GIT_WORK_TREE", str(qualified))
        message = "HEAD is not origin/main"

    check = _stub_qualifying_hosted_commands(monkeypatch, sha)
    assert _hosted_refusal(check, capsys, root=root, notes=tmp_path / "notes.md") == [
        message
    ]


def test_clean_head_rejects_git_configured_different_worktree(tmp_path: Path) -> None:
    root = _copy_sources(tmp_path / "source")
    _init_release_history(root)
    other = root.with_name("SOURCE")
    if other.exists():
        other = root.with_name("other-source")
    other.mkdir()
    _source_git(root, "config", "core.worktree", str(other))
    assert other.samefile(_source_git(root, "rev-parse", "--show-toplevel"))

    check = _module()
    with pytest.raises(check._HostedEvidenceError) as error:
        check._clean_head(root)
    assert str(error.value) == "--root must be the checkout's top level"


@pytest.mark.skipif(os.name == "nt", reason="Win32 paths cannot contain newlines")
def test_clean_head_preserves_newlines_in_reported_root(tmp_path: Path) -> None:
    root = _copy_sources(tmp_path / "source\r\n")
    sha = _init_release_history(root)

    assert _module()._clean_head(root) == sha


@pytest.mark.parametrize(
    ("tracked", "spelling"),
    [("examples/data.txt", "Data.txt"), ("examples", "Examples")],
    ids=["filename", "parent"],
)
def test_clean_head_rejects_unstaged_tracked_path_spelling(
    tmp_path: Path, tracked: str, spelling: str
) -> None:
    root = _copy_sources(tmp_path / "source")
    input_name = "examples/data.txt"
    source = root / input_name
    source.parent.mkdir()
    source.write_bytes(b"Tracked outside the release metadata\n")
    sha = _init_release_history(root)
    check = _module()
    assert check._clean_head(root) == sha

    original = root / tracked
    intermediate = original.with_name("case-change")
    original.rename(intermediate)
    intermediate.rename(original.with_name(spelling))
    names = {entry.name for entry in original.parent.iterdir()}
    assert spelling in names and original.name not in names
    assert _source_git(root, "diff", "--cached", "--name-only") == ""

    # A new snapshot must reject this spelling whether or not Git sees dirtiness.
    with pytest.raises(check._HostedEvidenceError) as error:
        check._clean_head(root)
    assert str(error.value) == (
        f"working tree is not clean: checkout tracked path spelling differs from index: {input_name}"
    )


def test_clean_head_does_not_traverse_tracked_directory_link(tmp_path: Path) -> None:
    root = _copy_sources(tmp_path / "source")
    _init_release_history(root)
    directory = root / "docs"
    target = tmp_path / "relocated-docs"
    directory.rename(target)
    try:
        directory.symlink_to(target, target_is_directory=True)
    except (NotImplementedError, OSError) as exc:
        pytest.skip(f"directory symlinks unavailable: {exc}")

    check = _module()
    with pytest.raises(check._HostedEvidenceError) as error:
        check._clean_head(root)
    assert str(error.value) == (
        "working tree is not clean: "
        "tracked path traverses a non-directory or link: docs/manuscript/config.yaml"
    )


@pytest.mark.parametrize(
    ("variable", "message"),
    [
        ("GIT_WORK_TREE", "working tree is not clean"),
        ("GIT_INDEX_FILE", "working tree is not clean"),
        ("GIT_OBJECT_DIRECTORY", "unavailable:"),
        ("GIT_ALTERNATE_OBJECT_DIRECTORIES", "unavailable:"),
    ],
)
def test_hosted_ci_ignores_inherited_git_checkout_state(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    variable: str,
    message: str,
) -> None:
    root = _copy_sources(tmp_path / "requested")
    sha = _init_release_history(root)
    if variable == "GIT_WORK_TREE":
        replacement = _copy_sources(tmp_path / "clean")
        (root / "CHANGELOG.md").unlink()
    elif variable == "GIT_INDEX_FILE":
        replacement = tmp_path / "clean-index"
        shutil.copyfile(root / ".git/index", replacement)
        _source_git(root, "rm", "--cached", "--quiet", "--", "CHANGELOG.md")
    else:
        replacement = tmp_path / "objects"
        objects = root / ".git/objects"
        objects.rename(replacement)
        objects.mkdir()
    monkeypatch.setenv(variable, str(replacement))

    check = _stub_qualifying_hosted_commands(monkeypatch, sha)
    errors = _hosted_refusal(check, capsys, root=root, notes=tmp_path / "notes.md")
    assert any(message in error for error in errors)


@pytest.mark.parametrize(
    "index_state", ["--assume-unchanged", "--skip-worktree", "unmerged"]
)
@pytest.mark.parametrize("during_ci", [False, True], ids=["before-ci", "during-ci"])
def test_hosted_ci_rejects_unsafe_index_at_both_checks(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    index_state: str,
    during_ci: bool,
) -> None:
    root = _copy_sources(tmp_path / "source")
    sha = _init_release_history(root)

    def change_index() -> None:
        if index_state == "unmerged":
            blob = _source_git(root, "rev-parse", "HEAD:CHANGELOG.md")
            _source_git(
                root,
                "update-index",
                "--index-info",
                input=(
                    f"0 {'0' * 40}\tCHANGELOG.md\n"
                    f"100644 {blob} 2\tCHANGELOG.md\n"
                    f"100644 {blob} 3\tCHANGELOG.md\n"
                ).encode("ascii"),
            )
        else:
            _source_git(root, "update-index", index_state, "--", "CHANGELOG.md")
            assert _source_git(root, "status", "--porcelain") == ""

    if not during_ci:
        change_index()
    check = _stub_qualifying_hosted_commands(
        monkeypatch, sha, after_run_recheck=change_index if during_ci else None
    )
    assert _hosted_refusal(check, capsys, root=root, notes=tmp_path / "notes.md") == [
        "checkout has hidden index flags or unresolved files"
    ]


@pytest.mark.parametrize(
    ("kind", "message"),
    [
        ("indented-heading", "CHANGELOG.md lacks"),
        ("unicode-line-separator", "CHANGELOG.md lacks"),
        ("symlink", "CHANGELOG.md: expected a regular file"),
        ("symlink-before-parsing", "CHANGELOG.md: expected a regular file"),
    ],
)
def test_hosted_ci_validates_the_pinned_changelog(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    kind: str,
    message: str,
) -> None:
    root = _copy_sources(tmp_path / "source")
    release = _module().read_release(root)
    heading = f"## {release.version} — {release.date}"
    changelog = {
        "indented-heading": f"  {heading}",
        "unicode-line-separator": f"## Unreleased\r- Not a heading:\u2028{heading}\r",
    }.get(kind, heading)
    (root / "CHANGELOG.md").write_bytes(changelog.encode("utf-8"))
    if kind == "symlink-before-parsing":
        (root / "pyproject.toml").write_text("[", encoding="utf-8")
    sha = _init_release_history(root)
    if kind.startswith("symlink"):
        # Commit a real symlink without requiring OS symlink privileges.
        # With core.symlinks=false its link text is a plain file at checkout.
        _source_git(root, "config", "core.symlinks", "false")
        blob = _source_git(root, "rev-parse", "HEAD:CHANGELOG.md")
        _source_git(root, "update-index", "--cacheinfo", f"120000,{blob},CHANGELOG.md")
        sha = _commit_index(root)
    assert _source_git(root, "status", "--porcelain") == ""

    check = _stub_qualifying_hosted_commands(monkeypatch, sha)
    errors = _hosted_refusal(check, capsys, root=root, notes=tmp_path / "notes.md")
    assert any(message in error for error in errors)


@pytest.mark.parametrize(
    ("overrides", "message"),
    [
        ({"event": "workflow_dispatch"}, "unexpected workflow run identity"),
        ({"event": "pull_request"}, "unexpected workflow run identity"),
        ({"head_branch": "release-preview"}, "unexpected workflow run identity"),
        ({"head_sha": "b" * 40}, "unexpected workflow run identity"),
        (
            {"path": ".github/workflows/source-pair-qualification.yml"},
            "unexpected workflow run identity",
        ),
        ({"status": "in_progress", "conclusion": None}, "not completed"),
        ({"conclusion": "failure"}, "conclusion 'failure'"),
        ({"run_attempt": True}, "invalid run ID, number or attempt"),
        ({"run_attempt": None}, "invalid run ID, number or attempt"),
    ],
)
def test_hosted_ci_refuses_nonqualifying_newer_run_without_using_older_success(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    hosted_source: tuple[Path, str],
    overrides: dict[str, object],
    message: str,
) -> None:
    root, sha = hosted_source
    older = _workflow_run(sha, id=_RUN_ID - 1, run_number=311)
    check = _stub_hosted_commands(
        monkeypatch,
        sha,
        runs={
            "total_count": 2,
            "workflow_runs": [older, _workflow_run(sha, **overrides)],
        },
    )
    assert any(message in error for error in _hosted_refusal(check, capsys, root=root))


@pytest.mark.parametrize(
    ("runs", "message"),
    [
        ({"total_count": 0, "workflow_runs": []}, "no hosted ci.yml main push"),
        ({"total_count": 1, "workflow_runs": [None]}, "array of objects"),
        ({"total_count": 1, "workflow_runs": []}, "incomplete workflow_runs count"),
        ("not JSON", "invalid JSON"),
        (FileNotFoundError("gh not found"), "workflow runs unavailable: gh not found"),
        (
            subprocess.CalledProcessError(1, ["gh"], stderr=b"HTTP 403"),
            "workflow runs unavailable: HTTP 403",
        ),
    ],
)
def test_hosted_ci_reports_unavailable_or_malformed_run_evidence(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    hosted_source: tuple[Path, str],
    runs: object,
    message: str,
) -> None:
    root, sha = hosted_source
    check = _stub_hosted_commands(monkeypatch, sha, runs=runs)
    assert any(message in error for error in _hosted_refusal(check, capsys, root=root))


@pytest.mark.parametrize(
    ("override", "message"),
    [
        ({"run_id": _RUN_ID - 1}, "wrong run, attempt or head SHA"),
        ({"run_attempt": _ATTEMPT - 1}, "wrong run, attempt or head SHA"),
        ({"head_sha": "b" * 40}, "wrong run, attempt or head SHA"),
        ({"name": None}, "no valid name"),
        ({"status": "in_progress"}, "not completed"),
        ({"steps": None}, "expected a steps array of objects"),
        ({"steps": [None]}, "expected a steps array of objects"),
    ],
)
def test_hosted_ci_rejects_unbound_or_nonterminal_job_rows(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    hosted_source: tuple[Path, str],
    override: dict[str, object],
    message: str,
) -> None:
    root, sha = hosted_source
    jobs = [
        {**job, **override} if job["name"] == "render" else job for job in _jobs(sha)
    ]
    check = _stub_hosted_commands(
        monkeypatch,
        sha,
        runs={"total_count": 1, "workflow_runs": [_workflow_run(sha)]},
        jobs={"total_count": len(jobs), "jobs": jobs},
    )
    assert any(message in error for error in _hosted_refusal(check, capsys, root=root))


@pytest.mark.parametrize("scope", ["job ID", "step number"])
@pytest.mark.parametrize(
    "defect",
    ["missing", "null", "boolean", "zero", "negative", "string", "float", "duplicate"],
)
def test_hosted_ci_rejects_invalid_or_repeated_record_identifiers(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    hosted_source: tuple[Path, str],
    scope: str,
    defect: str,
) -> None:
    root, sha = hosted_source
    jobs = _jobs(sha)
    if scope == "job ID":
        # An extra job's row must have its own ID, distinct from required jobs.
        row = next(job for job in jobs if job["name"] == "documentation")
        field = "id"
        repeated = next(job for job in jobs if job["name"] == "render")[field]
    else:
        steps = next(job for job in jobs if job["name"] == "lean")["steps"]
        assert isinstance(steps, list)
        # A skipped supplement step cannot reuse a required step's number.
        row = steps[-1]
        field = "number"
        repeated = steps[0][field]

    if defect == "missing":
        del row[field]
    else:
        row[field] = {
            "null": None,
            "boolean": True,
            "zero": 0,
            "negative": -1,
            "string": str(repeated),
            "float": 1.0,
            "duplicate": repeated,
        }[defect]

    check = _stub_hosted_commands(
        monkeypatch,
        sha,
        runs={"total_count": 1, "workflow_runs": [_workflow_run(sha)]},
        jobs={"total_count": len(jobs), "jobs": jobs},
    )
    message = f"{'duplicate' if defect == 'duplicate' else 'invalid'} {scope}"
    assert any(message in error for error in _hosted_refusal(check, capsys, root=root))


@pytest.mark.parametrize(
    ("name", "step_name"),
    [
        (
            "distribution (ubuntu-24.04, 3.11)",
            "Exercise the installed wheel outside the checkout",
        ),
        (
            "distribution (macos-latest, 3.15)",
            "Exercise the installed wheel outside the checkout",
        ),
        (
            "distribution (windows-latest, 3.14)",
            "Exercise portable mathematical methods in the installed wheel",
        ),
        ("python", "Run the isolated live Chrome acceptance component"),
        ("static", "Run the static gate arm"),
        ("lean", "Run the serial_lean acceptance lane"),
        ("render-deps", "Verify the manuscript asset roster before upload"),
        ("render", "Validate the fresh render receipts against the same sources"),
    ],
)
@pytest.mark.parametrize(
    ("defect", "message"),
    [
        ("absent", "missing"),
        ("duplicate", "duplicate (2 rows)"),
        ("skipped", "'skipped'"),
        ("failed", "'failure'"),
        ("in progress", "not completed ('in_progress')"),
    ],
)
def test_hosted_ci_rejects_bad_required_steps_in_successful_jobs(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    hosted_source: tuple[Path, str],
    name: str,
    step_name: str,
    defect: str,
    message: str,
) -> None:
    root, sha = hosted_source
    jobs = _jobs(sha)
    job = next(job for job in jobs if job["name"] == name)
    steps = job["steps"]
    assert isinstance(steps, list)
    step = next(step for step in steps if step["name"] == step_name)
    if defect == "absent":
        steps.remove(step)
    elif defect == "duplicate":
        steps.append({**step, "number": len(steps) + 1})
    elif defect == "skipped":
        step["conclusion"] = "skipped"
    elif defect == "failed":
        step["conclusion"] = "failure"
    else:
        step.update(status="in_progress", conclusion=None)

    check = _stub_hosted_commands(
        monkeypatch,
        sha,
        runs={"total_count": 1, "workflow_runs": [_workflow_run(sha)]},
        jobs={"total_count": len(jobs), "jobs": jobs},
    )
    assert any(
        f"job {name!r} step {step_name!r}: {message}" in error
        for error in _hosted_refusal(check, capsys, root=root)
    )


def test_hosted_ci_rejects_truncated_job_inventory(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    hosted_source: tuple[Path, str],
) -> None:
    root, sha = hosted_source
    jobs = _jobs(sha)
    check = _stub_hosted_commands(
        monkeypatch,
        sha,
        runs={"total_count": 1, "workflow_runs": [_workflow_run(sha)]},
        jobs={"total_count": len(jobs) + 1, "jobs": jobs},
    )
    errors = _hosted_refusal(check, capsys, root=root)
    assert any("incomplete jobs count" in error for error in errors)


@pytest.mark.parametrize("name", ["lean", "distribution (windows-latest, 3.11)"])
@pytest.mark.parametrize("first_conclusion", ["failure", "success"])
def test_hosted_jobs_reject_duplicate_required_names(
    name: str, first_conclusion: str
) -> None:
    check = _module()
    jobs = _jobs(**{name: first_conclusion})
    jobs.append(
        {
            **next(job for job in jobs if job["name"] == name),
            "id": _RUN_ID + 1000,
            "conclusion": "success",
        }
    )
    errors = check.job_errors(jobs, sha=_SHA, run_id=_RUN_ID, attempt=_ATTEMPT)
    assert len(errors) == 1
    assert f"job {name!r}: duplicate (2 rows)" in errors[0]


def test_hosted_jobs_require_every_promised_lane_to_succeed() -> None:
    check = _module()
    cell = "distribution (windows-latest, 3.11)"
    jobs = _jobs(lean="skipped", render="skipped", **{cell: "failure"})
    # The ordinary run conclusion is insufficient if jobs were skipped.
    errors = check.job_errors(jobs, sha=_SHA, run_id=_RUN_ID, attempt=_ATTEMPT)
    assert any("'lean': 'skipped'" in e for e in errors)
    assert any("'render': 'skipped'" in e for e in errors)
    assert any(f"{cell!r}: 'failure'" in e for e in errors)
    # A reduced matrix is not release evidence.
    reduced = [
        job for job in _jobs() if not str(job["name"]).endswith((", 3.11)", ", 3.13)"))
    ]
    missing = check.job_errors(reduced, sha=_SHA, run_id=_RUN_ID, attempt=_ATTEMPT)
    assert any("'distribution (macos-latest, 3.11)': missing" in e for e in missing)
    assert len(missing) == 6


def test_release_notes_extract_only_the_version_section(tmp_path: Path) -> None:
    check = _module()
    root = _copy_sources(tmp_path)
    release = check.read_release(root)
    notes = check.release_notes(root, release)
    assert notes.startswith(f"## {release.version} — {release.date}")
    assert "\n## " not in notes[3:]


def test_cli_reports_json_and_exit_status(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    check = _module()
    assert check.main(["--root", str(PROJECT_ROOT), "--json"]) == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["errors"] == [] and payload["version"]
    assert "hosted" not in payload
    assert check.main(["--root", str(PROJECT_ROOT)]) == 0
    assert "metadata gate passes" in capsys.readouterr().out
    root = _copy_sources(tmp_path)
    (root / "CITATION.cff").write_text("version: 0\n", encoding="utf-8")
    assert check.main(["--root", str(root)]) == 1


def test_bump_rewrites_every_gated_file_and_leaves_only_expected_gaps(
    tmp_path: Path,
) -> None:
    check = _module()
    root = _copy_sources(tmp_path)
    changed = check.bump(root, "9.8.7", "2031-02-03")
    assert ".aii/config.yaml" in changed and "pyproject.toml" in changed
    versions, dates = check.read_versions(root), check.read_dates(root)
    assert {k: v for k, v in versions.items() if k != "uv.lock"} == {
        k: "9.8.7" for k in versions if k != "uv.lock"
    }
    assert set(dates.values()) == {"2031-02-03"}
    for name in ("config.yaml", "preamble.md"):
        assert "Preview 9.8.7 — " in (root / "docs/manuscript" / name).read_text()
    config = yaml.safe_load((root / "docs/manuscript/config.yaml").read_text())
    assert config["publication"]["status"] == "preview"
    assert "doi" not in config["publication"]
    citation = yaml.safe_load((root / "CITATION.cff").read_text(encoding="utf-8"))
    preferred = citation["preferred-citation"]
    assert preferred["version"] == "2.2.0"
    assert preferred["doi"] == "10.5281/zenodo.25614386"
    errors = check.metadata_errors(root)
    # Only the maintainer-owned steps remain: uv.lock and the changelog section.
    assert len(errors) == 2
    assert any(e.startswith("uv.lock version") for e in errors)
    assert any("CHANGELOG.md lacks" in e and "9.8.7" in e for e in errors)


def test_bump_is_idempotent_and_closes_the_gate_given_lock_and_changelog(
    tmp_path: Path,
) -> None:
    check = _module()
    root = _copy_sources(tmp_path)
    old = check.read_release(root)
    check.bump(root, "9.8.7", "2031-02-03")
    first = {r: (root / r).read_text(encoding="utf-8") for r in _SOURCES}
    check.bump(root, "9.8.7", "2031-02-03")
    assert first == {r: (root / r).read_text(encoding="utf-8") for r in _SOURCES}
    lock = root / "uv.lock"
    lock.write_text(
        lock.read_text(encoding="utf-8").replace(
            f'version = "{old.version}"', 'version = "9.8.7"', 1
        ),
        encoding="utf-8",
    )
    changelog = root / "CHANGELOG.md"
    changelog.write_text(
        "## 9.8.7 — 2031-02-03 — test\n\n" + changelog.read_text(encoding="utf-8"),
        encoding="utf-8",
    )
    assert check.metadata_errors(root) == ()


@pytest.mark.parametrize(
    ("version", "date"), [("1.7", "2031-02-03"), ("1.7.0", "03/02/2031")]
)
def test_bump_rejects_malformed_arguments_without_touching_files(
    tmp_path: Path, version: str, date: str
) -> None:
    check = _module()
    root = _copy_sources(tmp_path)
    before = {r: (root / r).read_text(encoding="utf-8") for r in _SOURCES}
    with pytest.raises(ValueError):
        check.bump(root, version, date)
    assert before == {r: (root / r).read_text(encoding="utf-8") for r in _SOURCES}


def test_cli_bump_prints_uv_lock_and_requires_both_flags(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    check = _module()
    root = _copy_sources(tmp_path)
    assert (
        check.main(["--root", str(root), "--bump", "9.8.7", "--date", "2031-02-03"])
        == 0
    )
    assert "uv lock" in capsys.readouterr().out
    assert check.read_release(root).version == "9.8.7"
    with pytest.raises(SystemExit):
        check.main(["--root", str(root), "--bump", "9.8.8"])
