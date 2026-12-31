#!/usr/bin/env python3
"""Check the release gate: one version/date, a changelog section, green hosted CI.

The gate is deliberately short (see release.md). Hosted acceptance includes
every required installed-wheel matrix cell. Research and evidence lanes
(H3 study, capture custody, optional provider runs) retain their own acceptance
probes and are reported in release notes.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import stat
import subprocess
import sys
import tomllib
from collections.abc import Callable
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Any, TypedDict, TypeGuard

import yaml

PROJECT_ROOT = Path(__file__).resolve().parent.parent
WORKFLOW = "ci.yml"
_REPO_API = "repos/ActiveInferenceInstitute/fep_formal"
_ACTIONS_API = f"{_REPO_API}/actions"
#: Jobs whose success the release table in release.md promises.
REQUIRED_JOBS = ("python", "static", "lean", "render-deps", "render")
DISTRIBUTION_PREFIX = "distribution ("
# Keep the release inventory aligned with the installed-wheel matrix in ci.yml.
DISTRIBUTION_CELLS = tuple(
    f"distribution ({os}, {python})"
    for os in ("ubuntu-24.04", "macos-latest", "windows-latest")
    for python in ("3.11", "3.12", "3.13", "3.14", "3.15")
)

# Actions reports these workflow labels verbatim. Require the main-push
# acceptance and evidence steps, not setup, cache, or dispatch-only work.
_DISTRIBUTION_STEPS = (
    "Exercise the installed wheel outside the checkout",
    "Exercise portable mathematical methods in the installed wheel",
)
_REQUIRED_JOB_STEPS = {
    "python": (
        "Check generated projections and publication evidence",
        "Rasterize the manuscript figures and check them",
        "Require the shipped render to have passed the acceptance",
        "Check Python acceptance membership controls",
        "Record the complete non-serial Python test selection",
        "Run the parallel Python acceptance component",
        "Run the isolated live Chrome acceptance component",
        "Require measured package line coverage floors",
        "Require complete Python membership and all live Chrome controls",
        "Verify sealed Python package metadata before upload",
        "Retain actual Python acceptance results and coverage",
        "Check mathematical context and numerical visualization boundaries",
        "Check Cascadia experiment proof-impact boundaries",
        "Require the newest stable Lean-Mathlib release pair",
    ),
    "static": ("Run the static gate arm",),
    "lean": (
        "Compile warning-free aggregate",
        "Compile orphaned formal modules",
        "Require current-attempt publication figure producer",
        "Download the publication figure assets the render-deps job produced",
        "Verify Cascadia diagnostic score bounds and false controls",
        "Verify finite product laws and false controls",
        "Run the serial_lean acceptance lane",
        "Validate the strict serial producer and optionally compare the CLI",
        "Verify the publication render path against the pinned Mathlib",
        "Audit formal declarations and axioms",
    ),
    "render-deps": (
        "Generate the catalogue publication inputs",
        "Generate the publication figure assets",
        "Verify the manuscript asset roster before upload",
        "Upload the publication figure assets",
    ),
    "render": (
        "Download the native receipt the lean job produced",
        "Download the publication figure assets the render-deps job produced",
        "Require a clean source checkout before catalogue projection",
        "Render the publication and accept it fail-closed",
        "Validate the fresh render receipts against the same sources",
        "Stage accepted render evidence with exact source and tool provenance",
        "Retain the accepted render and its source-bound evidence",
    ),
}
#: InstituteOS sidecar: ``repo.description`` names ``Release vX.Y.Z`` and the
#: date. ``meta.updated`` carries the release date. The published tag advances
#: only after release readback, independently of the prepared version.
SIDECAR = ".aii/config.yaml"
_CONSTANTS = "src/fep_formal/output/release_bundle/_constants.py"
_RELEASE_INPUTS = (
    "pyproject.toml",
    "compat/fep-lean/pyproject.toml",
    "src/fep_formal/__init__.py",
    _CONSTANTS,
    "CITATION.cff",
    "docs/manuscript/config.yaml",
    "config/settings.yaml",
    SIDECAR,
    "uv.lock",
    "CHANGELOG.md",
)


@dataclass(frozen=True)
class Release:
    version: str
    date: str

    @property
    def tag(self) -> str:
        return f"v{self.version}"


def _text(root: Path, relative: str) -> str:
    return (root / relative).read_text(encoding="utf-8")


def _assignment(text: str, name: str) -> str | None:
    match = re.search(rf'(?m)^{name}\s*=\s*"([^"]+)"\s*$', text)
    return match.group(1) if match else None


def _yaml(text: str) -> dict[str, Any]:
    data = yaml.safe_load(text)
    return data if isinstance(data, dict) else {}


def _nested(data: dict[str, Any], *keys: str) -> str | None:
    value: Any = data
    for key in keys:
        value = value.get(key) if isinstance(value, dict) else None
    return None if value is None else str(value)


def _lock_version(text: str) -> str | None:
    packages = tomllib.loads(text).get("package", [])
    versions = [p.get("version") for p in packages if p.get("name") == "fep-formal"]
    return versions[0] if len(versions) == 1 else None


def _sidecar_release(text: str) -> str | None:
    """The release version the InstituteOS sidecar description names."""
    repo = _yaml(text).get("repo")
    description = str(repo.get("description", "")) if isinstance(repo, dict) else ""
    match = re.search(r"Release v(\d+\.\d+\.\d+\S*)", description)
    return match.group(1) if match else None


def _read_versions(read: Callable[[str], str]) -> dict[str, str | None]:
    pyproject = tomllib.loads(read("pyproject.toml"))
    compatibility = tomllib.loads(read("compat/fep-lean/pyproject.toml"))
    return {
        "pyproject.toml": pyproject.get("project", {}).get("version"),
        "compat/fep-lean/pyproject.toml": compatibility.get("project", {}).get(
            "version"
        ),
        "src/fep_formal/__init__.py": _assignment(
            read("src/fep_formal/__init__.py"), "__version__"
        ),
        "release_bundle/_constants.py": _assignment(
            read(_CONSTANTS), "_CANONICAL_RELEASE_VERSION"
        ),
        "CITATION.cff": _nested(_yaml(read("CITATION.cff")), "version"),
        "docs/manuscript/config.yaml": _nested(
            _yaml(read("docs/manuscript/config.yaml")), "paper", "version"
        ),
        "config/settings.yaml": _nested(
            _yaml(read("config/settings.yaml")), "project", "version"
        ),
        SIDECAR: _sidecar_release(read(SIDECAR)),
        "uv.lock": _lock_version(read("uv.lock")),
    }


def read_versions(root: Path) -> dict[str, str | None]:
    """Every version-bearing source, keyed by the file a maintainer edits."""
    return _read_versions(_text_reader(root))


def _read_dates(read: Callable[[str], str]) -> dict[str, str | None]:
    return {
        "CITATION.cff": _nested(_yaml(read("CITATION.cff")), "date-released"),
        "docs/manuscript/config.yaml": _nested(
            _yaml(read("docs/manuscript/config.yaml")), "paper", "date"
        ),
        "release_bundle/_constants.py": _assignment(
            read(_CONSTANTS), "_CANONICAL_RELEASE_DATE"
        ),
        SIDECAR: _nested(_yaml(read(SIDECAR)), "meta", "updated"),
    }


def read_dates(root: Path) -> dict[str, str | None]:
    return _read_dates(_text_reader(root))


def _release(versions: dict[str, str | None], dates: dict[str, str | None]) -> Release:
    return Release(
        version=versions["pyproject.toml"] or "", date=dates["CITATION.cff"] or ""
    )


def read_release(root: Path) -> Release:
    read = _text_reader(root)
    return _release(_read_versions(read), _read_dates(read))


_VERSION_RE = re.compile(r"\d+\.\d+\.\d+")
_DATE_RE = re.compile(r"\d{4}-\d{2}-\d{2}")


_PREVIEW_LABEL = r"(?:Preview \d+\.\d+\.\d+ — )?"


def _sub_once(text: str, pattern: str, replacement: str) -> str:
    new, count = re.subn(pattern, replacement, text, count=1, flags=re.MULTILINE)
    if count != 1:
        raise ValueError(f"pattern not found: {pattern}")
    return new


def bump(root: Path, version: str, date: str) -> tuple[str, ...]:
    """Rewrite the version and date in every file the gate reads.

    Edits are line-local regex substitutions so quoting and comments survive.
    ``uv.lock`` and ``CHANGELOG.md`` are deliberately left to the maintainer
    (``uv lock``; a dated section); returns the files rewritten.
    """
    if not _VERSION_RE.fullmatch(version):
        raise ValueError(f"version must look like X.Y.Z, got {version!r}")
    if not _DATE_RE.fullmatch(date):
        raise ValueError(f"date must look like YYYY-MM-DD, got {date!r}")
    qv, qd = f'"{version}"', f'"{date}"'
    edits: dict[str, list[tuple[str, str]]] = {
        "pyproject.toml": [(r'^version\s*=\s*"[^"]+"', f"version = {qv}")],
        "compat/fep-lean/pyproject.toml": [
            (r'^version\s*=\s*"[^"]+"', f"version = {qv}"),
            (r"fep-formal==[0-9.]+", f"fep-formal=={version}"),
            (r"fep-formal\[dev\]==[0-9.]+", f"fep-formal[dev]=={version}"),
        ],
        "src/fep_formal/__init__.py": [
            (r'^__version__\s*=\s*"[^"]+"', f"__version__ = {qv}")
        ],
        _CONSTANTS: [
            (
                r'^_CANONICAL_RELEASE_VERSION\s*=\s*"[^"]+"',
                f"_CANONICAL_RELEASE_VERSION = {qv}",
            ),
            (
                r'^_CANONICAL_RELEASE_DATE\s*=\s*"[^"]+"',
                f"_CANONICAL_RELEASE_DATE = {qd}",
            ),
        ],
        "CITATION.cff": [
            (r"^version:.*$", f"version: {qv}"),
            (r"^date-released:.*$", f"date-released: {qd}"),
        ],
        "docs/manuscript/preamble.md": [
            (rf"^(  pdfsubject=\{{){_PREVIEW_LABEL}", rf"\g<1>Preview {version} — "),
        ],
        "docs/manuscript/config.yaml": [
            (rf'^(  subtitle: "){_PREVIEW_LABEL}', rf"\g<1>Preview {version} — "),
            # A new version is a preview until its own DOI is reserved.
            (
                r"^(?:  #.*\n)*  status: (?:final|preview)\n(?:  doi: .*\n)?",
                "  status: preview\n",
            ),
            (r"^(  version:\s*).*$", rf"\g<1>{qv}"),
            (r"^(  date:\s*).*$", rf"\g<1>{qd}"),
        ],
        "config/settings.yaml": [(r"^(  version:\s*).*$", rf"\g<1>{qv}")],
        SIDECAR: [
            (r"Release v\d+\.\d+\.\d+\S*", f"Release v{version}"),
            (r"(?<=\()\d{4}-\d{2}-\d{2}", date),
            (r"^(  updated:\s*).*$", rf"\g<1>'{date}'"),
        ],
    }
    # Compute everything first so a failed pattern leaves the tree untouched.
    rewritten: dict[str, str] = {}
    for relative, subs in edits.items():
        text = _text(root, relative)
        for pattern, replacement in subs:
            text = _sub_once(text, pattern, replacement)
        rewritten[relative] = text
    for relative, text in rewritten.items():
        (root / relative).write_text(text, encoding="utf-8")
    return tuple(rewritten)


def _heading(release: Release) -> str:
    return f"## {release.version} — {release.date}"


def _metadata(
    read: Callable[[str], str], *, published_tag: str | None = None
) -> tuple[Release, list[str], str]:
    versions, dates = _read_versions(read), _read_dates(read)
    release = _release(versions, dates)
    errors = [
        f"{source} version {value!r} != pyproject.toml {release.version!r}"
        for source, value in versions.items()
        if value != release.version
    ]
    errors += [
        f"{source} date {value!r} != CITATION.cff {release.date!r}"
        for source, value in dates.items()
        if value != release.date
    ]
    abstract = _nested(_yaml(read("CITATION.cff")), "abstract") or ""
    for version in re.findall(
        r"\bv?(\d+\.\d+\.\d+)\s+implementation\b", abstract, re.IGNORECASE
    ):
        if version != release.version:
            errors.append(
                f"CITATION.cff abstract names a stale implementation {version}"
            )
    tag = _nested(_yaml(read(SIDECAR)), "provenance", "current_release")
    if not tag or not re.fullmatch(r"v\d+\.\d+\.\d+", tag):
        errors.append(f"{SIDECAR} provenance.current_release must be a vX.Y.Z tag")
    elif published_tag is not None and tag != published_tag:
        errors.append(
            f"{SIDECAR} provenance.current_release {tag!r} != published tag {published_tag!r}"
        )
    manifests = {
        path: tomllib.loads(read(path))
        for path in ("pyproject.toml", "compat/fep-lean/pyproject.toml")
    }
    requirement = _assignment(read(_CONSTANTS), "_MINIMUM_SPDX_SETUPTOOLS_REQUIREMENT")
    if not requirement:
        errors.append("release bundle lacks the setuptools build requirement")
    else:
        for path, manifest in manifests.items():
            build = manifest.get("build-system")
            requires = build.get("requires") if isinstance(build, dict) else None
            if not isinstance(requires, list) or requirement not in requires:
                errors.append(f"{path} build system must require {requirement}")
    compatibility = manifests["compat/fep-lean/pyproject.toml"]["project"]
    if compatibility.get("dependencies") != [f"fep-formal=={release.version}"]:
        errors.append(
            "compat/fep-lean/pyproject.toml dependency must match the canonical version"
        )
    if compatibility.get("optional-dependencies", {}).get("dev") != [
        f"fep-formal[dev]=={release.version}"
    ]:
        errors.append(
            "compat/fep-lean/pyproject.toml dev extra must match the canonical version"
        )
    changelog = read("CHANGELOG.md")
    headings = re.findall(r"(?m)^## .*$", changelog)
    if not any(h.startswith(_heading(release)) for h in headings):
        errors.append(f"CHANGELOG.md lacks a '{_heading(release)}' section")
    return release, errors, changelog


def metadata_errors(root: Path) -> tuple[str, ...]:
    _, errors, _ = _metadata(_text_reader(root))
    return tuple(errors)


def _notes(changelog: str, release: Release) -> str:
    lines = changelog.splitlines()
    start = next(
        i for i, line in enumerate(lines) if line.startswith(_heading(release))
    )
    end = next(
        (i for i in range(start + 1, len(lines)) if lines[i].startswith("## ")),
        len(lines),
    )
    return "\n".join(lines[start:end]).strip() + "\n"


def release_notes(root: Path, release: Release) -> str:
    return _notes(_text(root, "CHANGELOG.md"), release)


class _HostedEvidenceError(Exception):
    """Unavailable or invalid release qualification evidence."""


class _HostedIdentity(TypedDict):
    sha: str
    run_id: int
    run_attempt: int


def _positive_int(value: object) -> TypeGuard[int]:
    return type(value) is int and value > 0


def _command(
    root: Path, source: str, *args: str, env: dict[str, str] | None = None
) -> bytes:
    try:
        return subprocess.run(
            args, cwd=root, check=True, capture_output=True, env=env, timeout=30
        ).stdout
    except subprocess.CalledProcessError as exc:
        stderr = (exc.stderr or b"").decode("utf-8", errors="replace").strip()
        detail = stderr or f"exit code {exc.returncode}"
        raise _HostedEvidenceError(f"{source} unavailable: {detail}") from exc
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise _HostedEvidenceError(f"{source} unavailable: {exc}") from exc


def _utf8(output: bytes, source: str) -> str:
    try:
        return output.decode("utf-8")
    except UnicodeError as exc:
        raise _HostedEvidenceError(f"{source} unavailable: {exc}") from exc


def _git(root: Path, *args: str) -> bytes:
    env = {
        key: value
        for key, value in os.environ.items()
        if not key.upper().startswith("GIT_")
    }
    return _command(
        root,
        f"git {args[0]}",
        "git",
        "--no-optional-locks",
        "--no-replace-objects",
        "-c",
        "core.fsmonitor=false",
        "-c",
        "core.untrackedCache=false",
        *args,
        env=env,
    )


def _text_reader(root: Path) -> Callable[[str], str]:
    @cache
    def read(relative: str) -> str:
        return _text(root, relative)

    return read


def _pinned_reader(root: Path, sha: str) -> Callable[[str], str]:
    # A clean HEAD at both checks does not rule out a transient checkout.
    # Validate the complete input inventory in the pinned tree before parsing.
    rows = _git(root, "ls-tree", "-rtz", "--full-tree", sha, "--", *_RELEASE_INPUTS)
    blobs: dict[str, str] = {}
    for row in rows.split(b"\0"):
        if not row:
            continue
        metadata, raw_path = row.split(b"\t", 1)
        path = os.fsdecode(raw_path)
        if path not in _RELEASE_INPUTS:
            continue
        mode, kind, oid = metadata.split(b" ")
        if kind != b"blob" or mode not in {b"100644", b"100755"}:
            raise _HostedEvidenceError(
                f"{path}: expected a regular file in pinned commit {sha}"
            )
        blobs[path] = oid.decode("ascii")
    for path in _RELEASE_INPUTS:
        if path not in blobs:
            raise _HostedEvidenceError(f"{path}: missing from pinned commit {sha}")

    @cache
    def read(relative: str) -> str:
        text = _utf8(_git(root, "cat-file", "blob", blobs[relative]), "git cat-file")
        # Match Path.read_text's universal newlines without changing Git's byte reads.
        return text.replace("\r\n", "\n").replace("\r", "\n")

    return read


def _gh_object(root: Path, endpoint: str, source: str) -> dict[str, Any]:
    output = _utf8(
        _command(root, source, "gh", "api", "--hostname", "github.com", endpoint),
        source,
    )
    try:
        payload: object = json.loads(output.strip())
    except json.JSONDecodeError as exc:
        raise _HostedEvidenceError(f"{source}: invalid JSON ({exc.msg})") from exc

    if not isinstance(payload, dict):
        raise _HostedEvidenceError(f"{source}: expected a JSON object")
    return payload


def _gh_records(
    root: Path, endpoint: str, key: str, source: str
) -> list[dict[str, Any]]:
    payload = _gh_object(root, endpoint, source)
    records = payload.get(key)
    if not isinstance(records, list) or not all(
        isinstance(record, dict) for record in records
    ):
        raise _HostedEvidenceError(f"{source}: expected a {key} array of objects")
    total = payload.get("total_count")
    # The queries request the largest page. Never accept a partial inventory:
    # the unobserved rows could include a newer run or a conflicting job.
    if type(total) is not int or total != len(records) or total > 100:
        raise _HostedEvidenceError(f"{source}: invalid or incomplete {key} count")
    return records


def _latest_push(root: Path, sha: str) -> tuple[int, int]:
    runs = _gh_records(
        root,
        f"{_ACTIONS_API}/workflows/{WORKFLOW}/runs"
        f"?branch=main&event=push&head_sha={sha}&per_page=100",
        "workflow_runs",
        f"hosted {WORKFLOW} workflow runs",
    )
    source = f"hosted {WORKFLOW} main push for {sha}"
    newest: dict[str, Any] | None = None
    run_ids: set[int] = set()
    run_numbers: set[int] = set()
    for run in runs:
        identity = (
            run.get("head_sha"),
            run.get("head_branch"),
            run.get("event"),
            run.get("path"),
        )
        if identity != (sha, "main", "push", f".github/workflows/{WORKFLOW}"):
            raise _HostedEvidenceError(f"{source}: unexpected workflow run identity")
        run_id = run.get("id")
        number = run.get("run_number")
        attempt = run.get("run_attempt")
        if not (
            _positive_int(run_id) and _positive_int(number) and _positive_int(attempt)
        ):
            raise _HostedEvidenceError(f"{source}: invalid run ID, number or attempt")
        if run_id in run_ids or number in run_numbers:
            raise _HostedEvidenceError(f"{source}: duplicate workflow run")
        run_ids.add(run_id)
        run_numbers.add(number)
        if newest is None or number > newest["run_number"]:
            newest = run
    if newest is None:
        raise _HostedEvidenceError(f"no {source}")
    run_id, attempt = newest["id"], newest["run_attempt"]
    source += f" (run {run_id}, attempt {attempt})"
    if newest.get("status") != "completed":
        raise _HostedEvidenceError(
            f"{source}: not completed ({newest.get('status')!r})"
        )
    if newest.get("conclusion") != "success":
        raise _HostedEvidenceError(f"{source}: conclusion {newest.get('conclusion')!r}")
    return run_id, attempt


def _step_errors(
    job_source: str, required: tuple[str, ...], steps: object
) -> list[str]:
    if not isinstance(steps, list) or not all(isinstance(step, dict) for step in steps):
        return [f"{job_source}: expected a steps array of objects"]

    matches: dict[str, list[dict[str, Any]]] = {name: [] for name in required}
    numbers: set[int] = set()
    errors = []
    for index, step in enumerate(steps, start=1):
        number = step.get("number")
        if not _positive_int(number):
            errors.append(f"{job_source}: invalid step number in row {index}")
        elif number in numbers:
            errors.append(
                f"{job_source}: duplicate step number {number} in row {index}"
            )
        else:
            numbers.add(number)
        name = step.get("name")
        if isinstance(name, str) and name in matches:
            matches[name].append(step)

    for name, rows in matches.items():
        step_source = f"{job_source} step {name!r}"
        if not rows:
            errors.append(f"{step_source}: missing")
        elif len(rows) != 1:
            errors.append(f"{step_source}: duplicate ({len(rows)} rows)")
        else:
            status = rows[0].get("status")
            conclusion = rows[0].get("conclusion")
            if status != "completed":
                errors.append(f"{step_source}: not completed ({status!r})")
            elif conclusion != "success":
                errors.append(f"{step_source}: {conclusion!r}")
    return errors


def job_errors(
    jobs: list[dict[str, Any]], *, sha: str, run_id: int, attempt: int
) -> tuple[str, ...]:
    """Require one successful job and each acceptance step per lane and cell."""
    source = f"hosted {WORKFLOW} run {run_id} attempt {attempt}"
    expected: dict[str, list[dict[str, Any]]] = {
        name: [] for name in (*REQUIRED_JOBS, *DISTRIBUTION_CELLS)
    }
    job_ids: set[int] = set()
    errors = []
    for index, job in enumerate(jobs, start=1):
        job_id = job.get("id")
        if not _positive_int(job_id):
            errors.append(f"{source}: invalid job ID in row {index}")
        elif job_id in job_ids:
            errors.append(f"{source}: duplicate job ID {job_id} in row {index}")
        else:
            job_ids.add(job_id)
        name = job.get("name")
        if not isinstance(name, str) or not name:
            errors.append(f"{source}: job row {index} has no valid name")
            continue
        job_source = f"{source} job {name!r}"
        if (
            not _positive_int(job.get("run_id"))
            or not _positive_int(job.get("run_attempt"))
            or (job.get("run_id"), job.get("run_attempt"), job.get("head_sha"))
            != (run_id, attempt, sha)
        ):
            errors.append(f"{job_source}: wrong run, attempt or head SHA")
        if name in expected:
            expected[name].append(job)
        elif name.startswith(DISTRIBUTION_PREFIX):
            errors.append(f"{job_source}: unexpected distribution cell")

    for name, rows in expected.items():
        job_source = f"{source} job {name!r}"
        if not rows:
            errors.append(f"{job_source}: missing")
        elif len(rows) != 1:
            errors.append(f"{job_source}: duplicate ({len(rows)} rows)")
        else:
            job = rows[0]
            status = job.get("status")
            conclusion = job.get("conclusion")
            if status != "completed":
                errors.append(f"{job_source}: not completed ({status!r})")
            elif conclusion != "success":
                errors.append(f"{job_source}: {conclusion!r}")
            else:
                required = (
                    _DISTRIBUTION_STEPS
                    if name.startswith(DISTRIBUTION_PREFIX)
                    else _REQUIRED_JOB_STEPS[name]
                )
                errors.extend(_step_errors(job_source, required, job.get("steps")))
    return tuple(errors)


def _require_tracked_spelling(root: Path, tracked: list[bytes]) -> None:
    # Git can report a clean tree even when a filesystem lookup uses an alias.
    # Cache exact directory-entry names only for this checkout snapshot.
    directory_entries: dict[str, set[str]] = {}
    for entry in tracked:
        if not entry:
            continue
        name = os.fsdecode(entry[2:])
        parts = name.split("/")
        directory = os.fspath(root)
        try:
            for index, part in enumerate(parts):
                entries = directory_entries.get(directory)
                if entries is None:
                    info = os.lstat(directory)
                    if (
                        not stat.S_ISDIR(info.st_mode)
                        or getattr(info, "st_file_attributes", 0)
                        & stat.FILE_ATTRIBUTE_REPARSE_POINT
                    ):
                        raise _HostedEvidenceError(
                            "working tree is not clean: "
                            f"tracked path traverses a non-directory or link: {name}"
                        )
                    entries = directory_entries[directory] = set(os.listdir(directory))
                if part not in entries:
                    raise _HostedEvidenceError(
                        "working tree is not clean: "
                        f"checkout tracked path spelling differs from index: {name}"
                    )
                if index + 1 < len(parts):
                    directory = os.path.join(directory, part)
        except OSError as exc:
            raise _HostedEvidenceError(
                f"cannot inspect checkout tracked path {name!r}: {exc}"
            ) from exc


def _clean_head(root: Path) -> str:
    top_level = _git(root, "rev-parse", "--show-toplevel").removesuffix(b"\n")
    if os.name == "nt":
        top_level = top_level.removesuffix(b"\r")
    reason = "--root must be the checkout's top level"
    try:
        same_root = root.samefile(os.fsdecode(top_level))
    except (OSError, ValueError) as exc:
        raise _HostedEvidenceError(f"{reason}: {exc}") from exc
    if not same_root:
        raise _HostedEvidenceError(reason)
    tracked = _git(root, "ls-files", "-v", "-z").split(b"\0")
    if any(entry and not entry.startswith(b"H ") for entry in tracked):
        raise _HostedEvidenceError(
            "checkout has hidden index flags or unresolved files"
        )
    _require_tracked_spelling(root, tracked)
    if _git(
        root,
        "status",
        "--porcelain=v1",
        "--untracked-files=all",
        "--ignore-submodules=none",
    ):
        raise _HostedEvidenceError("working tree is not clean")
    sha = _git(root, "rev-parse", "HEAD").strip()
    if not re.fullmatch(rb"[0-9a-f]{40}", sha):
        raise _HostedEvidenceError("git rev-parse returned an invalid HEAD SHA")
    return sha.decode("ascii")


def _require_main_refs(root: Path, sha: str) -> None:
    remote = _git(root, "ls-remote", "--exit-code", "origin", "refs/heads/main").strip()
    if remote != f"{sha}\trefs/heads/main".encode("ascii"):
        raise _HostedEvidenceError("HEAD is not origin/main")
    main_ref = _gh_object(
        root, f"{_REPO_API}/git/ref/heads/main", "canonical refs/heads/main"
    )
    target = main_ref.get("object")
    if (
        main_ref.get("ref") != "refs/heads/main"
        or not isinstance(target, dict)
        or target.get("type") != "commit"
    ):
        raise _HostedEvidenceError("canonical refs/heads/main: invalid ref object")
    if target.get("sha") != sha:
        raise _HostedEvidenceError("HEAD is not canonical refs/heads/main")


def _hosted_gate(
    root: Path, sha: str
) -> tuple[_HostedIdentity | None, tuple[str, ...]]:
    try:
        _require_main_refs(root, sha)
        run_id, attempt = _latest_push(root, sha)
        jobs = _gh_records(
            root,
            f"{_ACTIONS_API}/runs/{run_id}/attempts/{attempt}/jobs?per_page=100",
            "jobs",
            f"hosted {WORKFLOW} run {run_id} attempt {attempt} jobs",
        )
        errors = job_errors(jobs, sha=sha, run_id=run_id, attempt=attempt)
        if errors:
            return None, errors
        if _latest_push(root, sha) != (run_id, attempt):
            raise _HostedEvidenceError(
                f"hosted {WORKFLOW} main push for {sha}: "
                "latest run or attempt changed while reading jobs"
            )
        # The repeated run query is still pinned to the original SHA. Recheck
        # its live refs and the local checkout after all Actions reads.
        _require_main_refs(root, sha)
        if _clean_head(root) != sha:
            raise _HostedEvidenceError("local HEAD changed while reading hosted CI")
    except _HostedEvidenceError as exc:
        return None, (str(exc),)
    return {"sha": sha, "run_id": run_id, "run_attempt": attempt}, ()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=PROJECT_ROOT)
    parser.add_argument(
        "--hosted",
        action="store_true",
        help=(
            "also require a clean HEAD at origin/main and canonical main"
            " with green hosted CI"
        ),
    )
    parser.add_argument(
        "--bump",
        metavar="X.Y.Z",
        help="rewrite the version in every gated file (requires --date), then exit",
    )
    parser.add_argument("--date", metavar="YYYY-MM-DD", help="release date for --bump")
    parser.add_argument(
        "--published-tag",
        metavar="vX.Y.Z",
        help="compare the sidecar with the independently verified latest published tag",
    )
    parser.add_argument("--notes", type=Path, help="write the release notes here")
    parser.add_argument("--json", action="store_true", help="print a JSON report")
    args = parser.parse_args(argv)
    root = args.root.resolve()
    if args.bump or args.date:
        if args.published_tag is not None:
            parser.error("--published-tag checks publication separately from --bump")
        if not (args.bump and args.date):
            parser.error("--bump and --date must be given together")
        try:
            changed = bump(root, args.bump, args.date)
        except ValueError as exc:
            print(f"FAIL: {exc}", file=sys.stderr)
            return 1
        print(f"Bumped {len(changed)} files to {args.bump} ({args.date}):")
        for relative in changed:
            print(f"  {relative}")
        print("Remaining manual steps:")
        print(
            f"  1. add a '## {args.bump} — {args.date} — title' section to CHANGELOG.md"
        )
        print("  2. uv lock   # refreshes the fep-formal entry in uv.lock")
        print("  3. uv run python docs/release_check.py")
        return 0
    release = Release(version="", date="")
    hosted = None
    notes = None
    try:
        sha = _clean_head(root) if args.hosted else None
        read = _pinned_reader(root, sha) if sha is not None else _text_reader(root)
        release, errors, changelog = _metadata(read, published_tag=args.published_tag)
    except _HostedEvidenceError as exc:
        errors = [str(exc)]
    except (OSError, UnicodeError, tomllib.TOMLDecodeError, yaml.YAMLError) as exc:
        errors = [f"release metadata: {exc}"]
    else:
        if not errors:
            if args.notes is not None:
                notes = _notes(changelog, release)
            if sha is not None:
                hosted, hosted_errors = _hosted_gate(root, sha)
                errors.extend(hosted_errors)
    if not errors and notes is not None:
        args.notes.write_text(notes, encoding="utf-8")
    if args.json:
        report: dict[str, object] = {
            "version": release.version,
            "date": release.date,
            "errors": errors,
        }
        if not errors and hosted is not None:
            report["hosted"] = hosted
        print(json.dumps(report, indent=2))
    else:
        for error in errors:
            print(f"FAIL: {error}", file=sys.stderr)
        if not errors:
            release_label = f"OK: release {release.tag} ({release.date})"
            if hosted is None:
                print(f"{release_label} metadata gate passes")
            else:
                print(
                    f"{release_label} gate passes: canonical main SHA {hosted['sha']}, "
                    f"GitHub run ID {hosted['run_id']}, attempt {hosted['run_attempt']}"
                )
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
