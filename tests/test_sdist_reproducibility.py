"""Deterministic source-distribution metadata and reproducible build controls."""

from __future__ import annotations

import importlib.util
import io
import os
import shutil
import struct
import subprocess
import tarfile
import tomllib
from pathlib import Path
from types import ModuleType

import pytest

PROJECT_ROOT = Path(__file__).resolve().parents[1]
BACKEND = PROJECT_ROOT / "compat/fep-lean/build_backend/fep_build_backend.py"


def _load_backend() -> ModuleType:
    spec = importlib.util.spec_from_file_location(
        "fep_build_backend_under_test", BACKEND
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _write_tar(
    path: Path,
    entries: list[tuple[str, str, bytes]],
    *,
    mode: int = 0o644,
) -> None:
    with tarfile.open(path, "w:gz") as archive:
        for name, kind, payload in entries:
            info = tarfile.TarInfo(name)
            info.mtime = 1234567890
            info.uid = 501
            info.gid = 20
            info.uname = "builder"
            info.gname = "staff"
            info.mode = mode
            if kind == "dir":
                info.type = tarfile.DIRTYPE
                info.mode = 0o755
                info.size = 0
                archive.addfile(info)
            elif kind == "file":
                info.type = tarfile.REGTYPE
                info.size = len(payload)
                archive.addfile(info, io.BytesIO(payload))
            elif kind == "exec":
                info.type = tarfile.REGTYPE
                info.mode = 0o751
                info.size = len(payload)
                archive.addfile(info, io.BytesIO(payload))
            else:
                info.type = {
                    "symlink": tarfile.SYMTYPE,
                    "hardlink": tarfile.LNKTYPE,
                    "fifo": tarfile.FIFOTYPE,
                    "char": tarfile.CHRTYPE,
                    "block": tarfile.BLKTYPE,
                }[kind]
                info.linkname = "target" if kind in {"symlink", "hardlink"} else ""
                archive.addfile(info)


def test_normalize_sdist_fixes_metadata_and_preserves_payloads(tmp_path: Path) -> None:
    backend = _load_backend()
    source = tmp_path / "input.tar.gz"
    _write_tar(
        source,
        [
            ("pkg-1.0/", "dir", b""),
            ("pkg-1.0/README.md", "file", b"readme bytes\n"),
            ("pkg-1.0/run.sh", "exec", b"#!/bin/sh\nexit 0\n"),
        ],
    )
    first = backend.normalize_sdist(source, tmp_path / "one.tar.gz", 1797352909)
    second = backend.normalize_sdist(source, tmp_path / "two.tar.gz", 1797352909)
    assert first.read_bytes() == second.read_bytes()
    raw = first.read_bytes()
    assert raw[3] & 0x08 == 0  # gzip filename flag is clear
    assert struct.unpack("<I", raw[4:8])[0] == 1797352909
    with tarfile.open(first, "r:gz") as archive:
        members = {member.name: member for member in archive.getmembers()}
        assert list(members) == sorted(members)
        assert all(member.mtime == 1797352909 for member in members.values())
        assert all(
            (member.uid, member.gid, member.uname, member.gname) == (0, 0, "", "")
            for member in members.values()
        )
        assert members["pkg-1.0"].mode == 0o755
        assert members["pkg-1.0/README.md"].mode == 0o644
        assert members["pkg-1.0/run.sh"].mode == 0o755
        assert archive.extractfile("pkg-1.0/README.md").read() == b"readme bytes\n"  # type: ignore[union-attr]
        assert archive.extractfile("pkg-1.0/run.sh").read() == b"#!/bin/sh\nexit 0\n"  # type: ignore[union-attr]


@pytest.mark.parametrize("kind", ["symlink", "hardlink", "fifo", "char", "block"])
def test_normalize_sdist_rejects_special_entries(tmp_path: Path, kind: str) -> None:
    backend = _load_backend()
    source = tmp_path / f"{kind}.tar.gz"
    _write_tar(source, [("pkg-1.0/", "dir", b""), ("pkg-1.0/entry", kind, b"")])
    with pytest.raises(ValueError, match="unsupported tar member type"):
        backend.normalize_sdist(source, tmp_path / f"{kind}-out.tar.gz", 1)


@pytest.mark.parametrize(
    "bad_name", ["../escape", "/absolute", "pkg/../escape", "a//b"]
)
def test_normalize_sdist_rejects_unsafe_member_names(
    tmp_path: Path, bad_name: str
) -> None:
    backend = _load_backend()
    source = tmp_path / "unsafe.tar.gz"
    _write_tar(source, [(bad_name, "file", b"x")])
    with pytest.raises(ValueError, match="unsafe tar member name"):
        backend.normalize_sdist(source, tmp_path / "out.tar.gz", 1)


def test_normalize_sdist_rejects_duplicate_members(tmp_path: Path) -> None:
    backend = _load_backend()
    source = tmp_path / "duplicate.tar.gz"
    _write_tar(source, [("pkg/a", "file", b"a"), ("pkg/a", "file", b"b")])
    with pytest.raises(ValueError, match="duplicate tar member"):
        backend.normalize_sdist(source, tmp_path / "out.tar.gz", 1)


def test_build_backend_rejects_invalid_source_date_epoch(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    backend = _load_backend()
    monkeypatch.setenv("SOURCE_DATE_EPOCH", "not-a-number")
    with pytest.raises(ValueError, match="SOURCE_DATE_EPOCH"):
        backend.build_sdist(str(tmp_path))
    monkeypatch.setenv("SOURCE_DATE_EPOCH", "123")
    assert backend._source_date_epoch() == 123
    monkeypatch.delenv("SOURCE_DATE_EPOCH")
    assert backend._source_date_epoch() == 0


def test_build_sdist_defaults_to_epoch_zero_when_source_date_epoch_unset(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    backend = _load_backend()
    raw_archive = tmp_path / "raw.tar.gz"
    _write_tar(
        raw_archive,
        [
            ("pkg-1.0/", "dir", b""),
            ("pkg-1.0/README.md", "file", b"readme bytes\n"),
        ],
    )
    raw_bytes = raw_archive.read_bytes()
    filename = "pkg-1.0.tar.gz"
    fake_meta = ModuleType("fake_setuptools_build_meta")

    def build_sdist(
        sdist_directory: str, config_settings: dict[str, object] | None = None
    ) -> str:
        (Path(sdist_directory) / filename).write_bytes(raw_bytes)
        return filename

    fake_meta.build_sdist = build_sdist  # type: ignore[attr-defined]
    monkeypatch.setattr(backend, "_build_meta", lambda: fake_meta)
    monkeypatch.delenv("SOURCE_DATE_EPOCH", raising=False)
    destination = tmp_path / "out"
    destination.mkdir()
    assert backend.build_sdist(str(destination)) == filename
    output = destination / filename
    raw = output.read_bytes()
    assert raw[3] & 0x08 == 0  # gzip filename flag is clear
    assert struct.unpack("<I", raw[4:8])[0] == 0
    with tarfile.open(output, "r:gz") as archive:
        members = archive.getmembers()
        assert [member.name for member in members] == [
            "pkg-1.0",
            "pkg-1.0/README.md",
        ]
        assert all(member.mtime == 0 for member in members)
        assert all(
            (member.uid, member.gid, member.uname, member.gname) == (0, 0, "", "")
            for member in members
        )
        assert archive.extractfile("pkg-1.0/README.md").read() == b"readme bytes\n"  # type: ignore[union-attr]


@pytest.mark.parametrize(
    ("manifest_path", "backend_path"),
    [
        ("pyproject.toml", "compat/fep-lean/build_backend"),
        ("compat/fep-lean/pyproject.toml", "build_backend"),
    ],
    ids=["canonical", "compatibility"],
)
def test_distribution_manifests_select_packaged_deterministic_backend(
    manifest_path: str, backend_path: str
) -> None:
    manifest = tomllib.loads((PROJECT_ROOT / manifest_path).read_text(encoding="utf-8"))
    build_system = manifest["build-system"]
    assert build_system["build-backend"] == "fep_build_backend"
    assert build_system["backend-path"] == [backend_path]
    manifest_dir = (PROJECT_ROOT / manifest_path).parent
    assert (manifest_dir / backend_path / "fep_build_backend.py").resolve() == BACKEND


@pytest.mark.parametrize(
    ("manifest", "project_dir", "backend_directory"),
    [
        ("MANIFEST.in", PROJECT_ROOT, "compat/fep-lean/build_backend"),
        (
            "compat/fep-lean/MANIFEST.in",
            PROJECT_ROOT / "compat/fep-lean",
            "build_backend",
        ),
    ],
    ids=["canonical", "compatibility"],
)
def test_sdist_manifests_include_deterministic_backend_sources(
    manifest: str, project_dir: Path, backend_directory: str
) -> None:
    directives = [
        parts
        for line in (PROJECT_ROOT / manifest).read_text(encoding="utf-8").splitlines()
        if (parts := line.split("#", 1)[0].split())
    ]
    assert ["recursive-include", backend_directory, "*.py"] in directives
    assert (project_dir / backend_directory / BACKEND.name).resolve() == BACKEND


def _copy_export(destination: Path, *, compatibility: bool) -> Path:
    if compatibility:
        root = destination / "compat"
        root.mkdir(parents=True)
        for name in ("pyproject.toml", "README.md", "MANIFEST.in"):
            shutil.copy2(PROJECT_ROOT / "compat/fep-lean" / name, root / name)
        shutil.copytree(
            PROJECT_ROOT / "compat/fep-lean/build_backend",
            root / "build_backend",
            ignore=shutil.ignore_patterns("__pycache__"),
        )
        return root
    root = destination / "canonical"
    root.mkdir(parents=True)
    for name in (
        "pyproject.toml",
        "README.md",
        "LICENSE",
        ".python-version",
        "MANIFEST.in",
    ):
        shutil.copy2(PROJECT_ROOT / name, root / name)
    shutil.copytree(
        PROJECT_ROOT / "compat/fep-lean/build_backend",
        root / "compat/fep-lean/build_backend",
        ignore=shutil.ignore_patterns("__pycache__"),
    )
    for package in ("fep_formal", "fep_lean"):
        shutil.copytree(
            PROJECT_ROOT / "src" / package,
            root / "src" / package,
            ignore=shutil.ignore_patterns("__pycache__"),
        )
    return root


def _build(source: Path, out: Path, epoch: int) -> dict[str, bytes]:
    uv = shutil.which("uv")
    assert uv is not None
    env = dict(os.environ)
    env["SOURCE_DATE_EPOCH"] = str(epoch)
    subprocess.run(
        [uv, "build", "--out-dir", str(out), str(source)],
        cwd=source,
        env=env,
        check=True,
        capture_output=True,
        text=True,
        timeout=300,
    )
    return {
        path.name: path.read_bytes()
        for path in sorted(out.iterdir())
        if path.name != ".gitignore"
    }


@pytest.mark.parametrize(
    "compatibility", [False, True], ids=["canonical", "compatibility"]
)
def test_independent_clean_exports_reproduce_raw_distributions(
    tmp_path: Path, compatibility: bool
) -> None:
    epoch = 1797352909
    builds = [
        _build(
            _copy_export(tmp_path / "first", compatibility=compatibility),
            tmp_path / "out-first",
            epoch,
        ),
        _build(
            _copy_export(tmp_path / "second", compatibility=compatibility),
            tmp_path / "out-second",
            epoch,
        ),
    ]
    assert builds[0] == builds[1]
    assert sorted(builds[0]) == sorted(
        [
            "fep_lean-2.2.0-py3-none-any.whl",
            "fep_lean-2.2.0.tar.gz",
        ]
        if compatibility
        else [
            "fep_formal-2.2.0-py3-none-any.whl",
            "fep_formal-2.2.0.tar.gz",
        ]
    )
    archive_name = next(name for name in builds[0] if name.endswith(".tar.gz"))
    archive_path = tmp_path / "out-first" / archive_name
    with tarfile.open(archive_path, "r:gz") as archive:
        members = archive.getmembers()
        assert all(member.mtime == epoch for member in members)
        assert all(
            (member.uid, member.gid, member.uname, member.gname) == (0, 0, "", "")
            for member in members
        )
        assert all(member.mode in {0o644, 0o755} for member in members)
        assert all(member.isfile() or member.isdir() for member in members)
