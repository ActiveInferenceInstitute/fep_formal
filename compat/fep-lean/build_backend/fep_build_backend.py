"""Deterministic PEP 517 wrapper around ``setuptools.build_meta``.

Wheel and editable hooks delegate unchanged. ``build_sdist`` delegates to
setuptools and then rewrites the ``.tar.gz`` with stable tar and gzip
metadata: a fixed mtime from ``SOURCE_DATE_EPOCH`` (zero when unset), no gzip
filename, uid/gid zero with empty owner names, a 0644 regular-file and 0755
directory/executable mode policy, deterministic member order, and rejection
of special entries. File payload bytes are preserved.
"""

from __future__ import annotations

import gzip
import io
import os
import tarfile
import tempfile
from pathlib import Path
from types import ModuleType
from typing import Any

_FILE_MODE = 0o644
_EXECUTABLE_MODE = 0o755
_DIRECTORY_MODE = 0o755


def _build_meta() -> ModuleType:
    from setuptools import build_meta

    return build_meta


def _source_date_epoch() -> int:
    raw = os.environ.get("SOURCE_DATE_EPOCH")
    if raw is None:
        return 0
    value = raw.strip()
    if not value or not value.isascii() or not value.isdigit():
        raise ValueError("SOURCE_DATE_EPOCH must be a non-negative integer")
    return int(value)


def _normalized_member_name(member: tarfile.TarInfo) -> str:
    raw = member.name
    if not raw or "\x00" in raw or raw.startswith(("/", "\\")) or "\\" in raw:
        raise ValueError(f"unsafe tar member name: {raw!r}")
    if member.isdir():
        name = raw.rstrip("/")
    else:
        if raw.endswith("/"):
            raise ValueError(f"file tar member has a directory name: {raw!r}")
        name = raw
    if not name or any(part in {"", ".", ".."} for part in name.split("/")):
        raise ValueError(f"unsafe tar member name: {raw!r}")
    return name + "/" if member.isdir() else name


def normalize_sdist(source: Path, destination: Path, epoch: int) -> Path:
    """Rewrite one gzip-compressed setuptools sdist with stable metadata."""
    if epoch < 0:
        raise ValueError("epoch must be a non-negative integer")
    entries: list[tuple[str, tarfile.TarInfo, bytes]] = []
    seen: set[str] = set()
    with tarfile.open(source, "r:gz") as archive:
        for member in archive:
            name = _normalized_member_name(member)
            if name in seen:
                raise ValueError(f"duplicate tar member: {name!r}")
            seen.add(name)
            if member.isdir():
                entries.append((name, member, b""))
            elif member.isfile():
                extracted = archive.extractfile(member)
                if extracted is None:
                    raise ValueError(f"unreadable tar member: {name!r}")
                entries.append((name, member, extracted.read()))
            else:
                raise ValueError(f"unsupported tar member type: {name!r}")
    entries.sort(key=lambda item: item[0])
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        dir=destination.parent, prefix=".fep-sdist-", suffix=".tmp", delete=False
    ) as handle:
        temporary = Path(handle.name)
    try:
        with (
            temporary.open("wb") as raw_file,
            gzip.GzipFile(
                filename="",
                mode="wb",
                fileobj=raw_file,
                mtime=epoch,
                compresslevel=9,
            ) as compressed,
            tarfile.open(
                fileobj=compressed, mode="w", format=tarfile.USTAR_FORMAT
            ) as tar,
        ):
            for name, member, payload in entries:
                info = tarfile.TarInfo(name)
                info.mtime = epoch
                info.uid = 0
                info.gid = 0
                info.uname = ""
                info.gname = ""
                if member.isdir():
                    info.type = tarfile.DIRTYPE
                    info.mode = _DIRECTORY_MODE
                    info.size = 0
                    tar.addfile(info)
                else:
                    info.type = tarfile.REGTYPE
                    info.mode = _EXECUTABLE_MODE if member.mode & 0o111 else _FILE_MODE
                    info.size = len(payload)
                    tar.addfile(info, io.BytesIO(payload))
        os.chmod(temporary, 0o644)
        os.replace(temporary, destination)
    except BaseException:
        temporary.unlink(missing_ok=True)
        raise
    return destination


def get_requires_for_build_wheel(
    config_settings: dict[str, Any] | None = None,
) -> list[str]:
    return _build_meta().get_requires_for_build_wheel(config_settings)


def get_requires_for_build_sdist(
    config_settings: dict[str, Any] | None = None,
) -> list[str]:
    return _build_meta().get_requires_for_build_sdist(config_settings)


def get_requires_for_build_editable(
    config_settings: dict[str, Any] | None = None,
) -> list[str]:
    return _build_meta().get_requires_for_build_editable(config_settings)


def prepare_metadata_for_build_wheel(
    metadata_directory: str, config_settings: dict[str, Any] | None = None
) -> str:
    return _build_meta().prepare_metadata_for_build_wheel(
        metadata_directory, config_settings
    )


def prepare_metadata_for_build_editable(
    metadata_directory: str, config_settings: dict[str, Any] | None = None
) -> str:
    return _build_meta().prepare_metadata_for_build_editable(
        metadata_directory, config_settings
    )


def build_wheel(
    wheel_directory: str,
    config_settings: dict[str, Any] | None = None,
    metadata_directory: str | None = None,
) -> str:
    return _build_meta().build_wheel(
        wheel_directory, config_settings, metadata_directory
    )


def build_editable(
    wheel_directory: str,
    config_settings: dict[str, Any] | None = None,
    metadata_directory: str | None = None,
) -> str:
    return _build_meta().build_editable(
        wheel_directory, config_settings, metadata_directory
    )


def build_sdist(
    sdist_directory: str,
    config_settings: dict[str, Any] | None = None,
) -> str:
    epoch = _source_date_epoch()
    with tempfile.TemporaryDirectory(prefix="fep-sdist-build-") as staging_name:
        filename = _build_meta().build_sdist(staging_name, config_settings)
        if Path(filename).name != filename or not filename.endswith(".tar.gz"):
            raise ValueError(f"unexpected sdist filename: {filename!r}")
        source = Path(staging_name) / filename
        if not source.is_file():
            raise ValueError(f"setuptools did not create {filename!r}")
        normalize_sdist(source, Path(sdist_directory) / filename, epoch)
    return filename
