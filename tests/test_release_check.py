"""Release gate: version/date agreement, changelog section and hosted CI."""

from __future__ import annotations

import importlib.util
import json
import shutil
import subprocess
import sys
from pathlib import Path
from types import ModuleType

import pytest
import yaml

PROJECT_ROOT = Path(__file__).resolve().parent.parent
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
            "fep-formal==2.2.0",
            "fep-formal==9.9.9",
            "dependency",
        ),
        ("CITATION.cff", "date-released: ", "date-released: 1999-01-01 #", "CITATION"),
        (
            "docs/manuscript/config.yaml",
            "  version: ",
            "  version: 0.0.1 #",
            "manuscript",
        ),
        ("config/settings.yaml", "  version: ", "  version: 0.0.1 #", "settings"),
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


def _workflow_run(**overrides: object) -> dict[str, object]:
    return {
        "id": _RUN_ID,
        "run_number": 312,
        "run_attempt": _ATTEMPT,
        "head_sha": _SHA,
        "head_branch": "main",
        "event": "push",
        "path": ".github/workflows/ci.yml",
        "status": "completed",
        "conclusion": "success",
        **overrides,
    }


def _jobs(**overrides: str) -> list[dict[str, object]]:
    check = _module()
    names = ["changes", "python", "static", "lean", "render-deps", "render"] + [
        f"distribution ({os}, 3.{minor})"
        for os in ("ubuntu-latest", "macos-latest", "windows-latest")
        for minor in range(11, 15)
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
                "head_sha": _SHA,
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
    *,
    runs: object,
    jobs: object = None,
    canonical_sha: str = _SHA,
    runs_after_jobs: object = None,
    source_after_run_recheck: dict[str, str] | None = None,
) -> ModuleType:
    repo = "repos/ActiveInferenceInstitute/fep_formal"
    source = {"status": "", "head": _SHA, "origin": _SHA, "canonical": canonical_sha}
    status_query = ("git", "status", "--porcelain")
    head_query = ("git", "rev-parse", "HEAD")
    origin_query = ("git", "ls-remote", "--exit-code", "origin", "refs/heads/main")
    run_query = (
        f"{repo}/actions/workflows/ci.yml/runs"
        f"?branch=main&event=push&head_sha={_SHA}&per_page=100"
    )
    job_query = f"{repo}/actions/runs/{_RUN_ID}/attempts/{_ATTEMPT}/jobs?per_page=100"
    jobs_read = False

    def run(
        args: tuple[str, ...], *, encoding: str | None = None, **_kwargs: object
    ) -> subprocess.CompletedProcess[str]:
        nonlocal jobs_read
        if args == status_query:
            return subprocess.CompletedProcess(args, 0, stdout=source["status"])
        if args == head_query:
            return subprocess.CompletedProcess(args, 0, stdout=source["head"])
        if args == origin_query:
            return subprocess.CompletedProcess(
                args, 0, stdout=f"{source['origin']}\trefs/heads/main\n"
            )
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
            if jobs_read and source_after_run_recheck is not None:
                source.update(source_after_run_recheck)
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
        # The API emits UTF-8; a Windows subprocess can default to CP1252.
        stdout = body.encode("utf-8").decode(encoding or "cp1252")
        return subprocess.CompletedProcess(args, 0, stdout=stdout)

    check = _module()
    monkeypatch.setattr(check.subprocess, "run", run)
    return check


def _hosted_refusal(
    check: ModuleType, capsys: pytest.CaptureFixture[str], *, root: Path = PROJECT_ROOT
) -> list[str]:
    assert check.main(["--root", str(root), "--hosted", "--json"]) == 1
    report = json.loads(capsys.readouterr().out)
    assert "hosted" not in report
    return report["errors"]


def test_hosted_ci_accepts_complete_matrix_from_newest_push_attempt(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    older = _workflow_run(id=_RUN_ID - 1, run_number=311, conclusion="failure")
    # UTF-8 for Á includes a byte that CP1252 cannot decode.
    newest = _workflow_run(display_title="Ámbito de validación")
    runs = {"total_count": 2, "workflow_runs": [older, newest]}
    jobs = _jobs()
    job_inventory = {"total_count": len(jobs), "jobs": jobs}

    check = _stub_hosted_commands(monkeypatch, runs=runs, jobs=job_inventory)
    assert check.main(["--hosted", "--json"]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["errors"] == []
    assert report["hosted"] == {"sha": _SHA, "run_id": _RUN_ID, "run_attempt": _ATTEMPT}

    # A mirror or fork can agree with HEAD when canonical main does not.
    check = _stub_hosted_commands(
        monkeypatch, runs=runs, jobs=job_inventory, canonical_sha="b" * 40
    )
    assert _hosted_refusal(check, capsys) == ["HEAD is not canonical refs/heads/main"]

    for changed_runs, message in (
        (
            [older, newest, _workflow_run(id=_RUN_ID + 1, run_number=313)],
            "latest run or attempt changed",
        ),
        (
            [older, _workflow_run(run_attempt=_ATTEMPT + 1)],
            "latest run or attempt changed",
        ),
        (
            [older, _workflow_run(status="in_progress", conclusion=None)],
            "not completed ('in_progress')",
        ),
    ):
        check = _stub_hosted_commands(
            monkeypatch,
            runs=runs,
            jobs=job_inventory,
            runs_after_jobs={
                "total_count": len(changed_runs),
                "workflow_runs": changed_runs,
            },
        )
        errors = _hosted_refusal(check, capsys)
        assert any(message in error for error in errors), errors


def test_hosted_ci_prints_accepted_identity(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    jobs = _jobs()
    check = _stub_hosted_commands(
        monkeypatch,
        runs={"total_count": 1, "workflow_runs": [_workflow_run()]},
        jobs={"total_count": len(jobs), "jobs": jobs},
    )
    assert check.main(["--hosted"]) == 0
    out = capsys.readouterr().out
    assert f"canonical main SHA {_SHA}" in out
    assert f"GitHub run ID {_RUN_ID}, attempt {_ATTEMPT}" in out


@pytest.mark.parametrize("json_output", [False, True])
def test_hosted_ci_does_not_report_approval_when_local_metadata_fails(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    json_output: bool,
) -> None:
    jobs = _jobs()
    check = _stub_hosted_commands(
        monkeypatch,
        runs={"total_count": 1, "workflow_runs": [_workflow_run()]},
        jobs={"total_count": len(jobs), "jobs": jobs},
    )
    root = _copy_sources(tmp_path)
    (root / "CITATION.cff").write_text("version: 0\n", encoding="utf-8")
    if json_output:
        errors = _hosted_refusal(check, capsys, root=root)
        assert any("CITATION.cff" in error for error in errors)
    else:
        assert check.main(["--root", str(root), "--hosted"]) == 1
        captured = capsys.readouterr()
        assert not captured.out
        assert "FAIL: CITATION.cff" in captured.err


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
    moved: dict[str, str],
    message: str,
) -> None:
    jobs = _jobs()
    check = _stub_hosted_commands(
        monkeypatch,
        runs={"total_count": 1, "workflow_runs": [_workflow_run()]},
        jobs={"total_count": len(jobs), "jobs": jobs},
        source_after_run_recheck=moved,
    )
    assert any(message in error for error in _hosted_refusal(check, capsys))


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
    overrides: dict[str, object],
    message: str,
) -> None:
    older = _workflow_run(id=_RUN_ID - 1, run_number=311)
    check = _stub_hosted_commands(
        monkeypatch,
        runs={"total_count": 2, "workflow_runs": [older, _workflow_run(**overrides)]},
    )
    assert any(message in error for error in _hosted_refusal(check, capsys))


@pytest.mark.parametrize(
    ("runs", "message"),
    [
        ({"total_count": 0, "workflow_runs": []}, "no hosted ci.yml main push"),
        ({"total_count": 1, "workflow_runs": [None]}, "array of objects"),
        ({"total_count": 1, "workflow_runs": []}, "incomplete workflow_runs count"),
        ("not JSON", "invalid JSON"),
        (FileNotFoundError("gh not found"), "workflow runs unavailable: gh not found"),
        (
            subprocess.CalledProcessError(1, ["gh"], stderr="HTTP 403"),
            "workflow runs unavailable: HTTP 403",
        ),
    ],
)
def test_hosted_ci_reports_unavailable_or_malformed_run_evidence(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    runs: object,
    message: str,
) -> None:
    check = _stub_hosted_commands(monkeypatch, runs=runs)
    assert any(message in error for error in _hosted_refusal(check, capsys))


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
    override: dict[str, object],
    message: str,
) -> None:
    jobs = [{**job, **override} if job["name"] == "render" else job for job in _jobs()]
    check = _stub_hosted_commands(
        monkeypatch,
        runs={"total_count": 1, "workflow_runs": [_workflow_run()]},
        jobs={"total_count": len(jobs), "jobs": jobs},
    )
    assert any(message in error for error in _hosted_refusal(check, capsys))


@pytest.mark.parametrize("scope", ["job ID", "step number"])
@pytest.mark.parametrize(
    "defect",
    ["missing", "null", "boolean", "zero", "negative", "string", "float", "duplicate"],
)
def test_hosted_ci_rejects_invalid_or_repeated_record_identifiers(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    scope: str,
    defect: str,
) -> None:
    jobs = _jobs()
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
        runs={"total_count": 1, "workflow_runs": [_workflow_run()]},
        jobs={"total_count": len(jobs), "jobs": jobs},
    )
    message = f"{'duplicate' if defect == 'duplicate' else 'invalid'} {scope}"
    assert any(message in error for error in _hosted_refusal(check, capsys))


@pytest.mark.parametrize(
    ("name", "step_name"),
    [
        (
            "distribution (ubuntu-latest, 3.11)",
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
    name: str,
    step_name: str,
    defect: str,
    message: str,
) -> None:
    jobs = _jobs()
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
        runs={"total_count": 1, "workflow_runs": [_workflow_run()]},
        jobs={"total_count": len(jobs), "jobs": jobs},
    )
    assert any(
        f"job {name!r} step {step_name!r}: {message}" in error
        for error in _hosted_refusal(check, capsys)
    )


def test_hosted_ci_rejects_truncated_job_inventory(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    jobs = _jobs()
    check = _stub_hosted_commands(
        monkeypatch,
        runs={"total_count": 1, "workflow_runs": [_workflow_run()]},
        jobs={"total_count": len(jobs) + 1, "jobs": jobs},
    )
    errors = _hosted_refusal(check, capsys)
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
    preferred = check._yaml(root, "CITATION.cff")["preferred-citation"]
    assert preferred["version"] == "2.1.0"
    assert preferred["doi"] == "10.5281/zenodo.23607007"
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
