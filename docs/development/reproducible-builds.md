# Reproducible builds

The distributions use a deterministic PEP 517 build backend wrapper so two
independent clean exports can produce the same wheel and sdist pair when the
source, toolchain, and `SOURCE_DATE_EPOCH` match. This page documents the
metadata policy, local verification commands, the relation to the release
procedure and release packet, and the limits of that evidence.

[Development guide](development.md)

## Deterministic backend

Both distribution manifests select `fep_build_backend` from
[`compat/fep-lean/build_backend/fep_build_backend.py`](../../compat/fep-lean/build_backend/fep_build_backend.py):

| Manifest | `backend-path` | Packaged backend sources |
| --- | --- | --- |
| [`pyproject.toml`](../../pyproject.toml) | `compat/fep-lean/build_backend` | [`MANIFEST.in`](../../MANIFEST.in) recursive-includes `compat/fep-lean/build_backend/*.py` |
| [`compat/fep-lean/pyproject.toml`](../../compat/fep-lean/pyproject.toml) | `build_backend` | [`compat/fep-lean/MANIFEST.in`](../../compat/fep-lean/MANIFEST.in) recursive-includes `build_backend/*.py` |

The wheel, editable, metadata, and build-requirement hooks delegate unchanged
to `setuptools.build_meta`. `build_sdist` delegates the initial archive to
setuptools, validates that the returned name is a bare `.tar.gz` filename, and
then rewrites the archive with the metadata policy below. The manifest
includes keep the backend source inside each generated sdist so the archive can
rebuild itself.

### Epoch and archive metadata

`SOURCE_DATE_EPOCH` selects the normalized epoch. When it is unset, the
backend uses `0`; an explicit value must be a non-negative ASCII decimal
integer (surrounding whitespace is stripped), and an empty, negative, or
non-digit value raises `ValueError` before the build proceeds.

`build_sdist` rewrites the gzip-compressed tar archive as USTAR with:

- gzip header `mtime` equal to the epoch and no gzip filename (`FNAME` clear),
  written at compression level 9;
- tar member `mtime` equal to the epoch;
- numeric owner and group IDs `0`, with empty `uname` and `gname`;
- directory mode `0755`, regular-file mode `0755` when any execute bit was
  set and `0644` otherwise;
- members ordered by normalized archive name (directories use a trailing
  `/`);
- exact preservation of regular-file and directory payload bytes.

Unsafe or ambiguous entries fail closed with `ValueError`: absolute names,
NUL bytes, backslashes, empty/`.`/`..` path components, file names ending in
`/`, duplicate normalized member names, and every member type other than a
regular file or directory (including symlinks, hardlinks, FIFOs, and device
nodes). The normalized archive is written to a temporary file in the output
directory, chmodded `0644`, and atomically moved into place.

Wheel bytes are not rewritten by this backend: `build_wheel` and
`build_editable` delegate to setuptools. Setuptools uses `SOURCE_DATE_EPOCH`
for wheel member timestamps when it is exported; verify the whole wheel/sdist
pair with an explicit epoch as shown below rather than relying only on the
sdist default.

## Local verification

Run the focused regression tests from the repository root after syncing the
locked environment:

```bash
uv sync --locked --extra dev
uv run --locked python -m pytest tests/test_sdist_reproducibility.py -q --no-cov
```

### Two clean exports and both wheel/sdist pairs

Use a full reviewed commit SHA, export the same source twice without build
state, and give both builds the same explicit epoch. This POSIX example builds
the canonical and compatibility distributions in each export, compares both
wheel/sdist pairs byte for byte, and checks the sdist metadata policy:

```bash
SOURCE_SHA="<full reviewed commit SHA>"
export SOURCE_DATE_EPOCH="$(git show -s --format=%ct "$SOURCE_SHA")"
work="$(mktemp -d)"
for name in a b default; do
  mkdir "$work/$name"
  git archive --format=tar --output "$work/$name.tar" "$SOURCE_SHA"
  tar -xf "$work/$name.tar" -C "$work/$name"
done
(cd "$work/a" && uv build --no-create-gitignore --out-dir "$work/dist-a")
(cd "$work/a/compat/fep-lean" && uv build --no-create-gitignore --out-dir "$work/compat-dist-a")
(cd "$work/b" && uv build --no-create-gitignore --out-dir "$work/dist-b")
(cd "$work/b/compat/fep-lean" && uv build --no-create-gitignore --out-dir "$work/compat-dist-b")
python3 - "$work" <<'PY'
import hashlib
import os
import struct
import sys
import tarfile
from pathlib import Path

work = Path(sys.argv[1])
epoch = int(os.environ["SOURCE_DATE_EPOCH"])
pairs = (("dist-a", "dist-b"), ("compat-dist-a", "compat-dist-b"))
for left, right in pairs:
    first = {path.name: path.read_bytes() for path in (work / left).iterdir()}
    second = {path.name: path.read_bytes() for path in (work / right).iterdir()}
    assert first == second, f"{left} and {right} differ"
    for name, raw in sorted(first.items()):
        print(f"{left}/{name} sha256={hashlib.sha256(raw).hexdigest()}")
        if not name.endswith(".tar.gz"):
            continue
        assert raw[3] & 0x08 == 0, "gzip filename flag is set"
        assert struct.unpack("<I", raw[4:8])[0] == epoch
        with tarfile.open(work / left / name, "r:gz") as archive:
            members = archive.getmembers()
        names = [
            member.name + "/"
            if member.isdir() and not member.name.endswith("/")
            else member.name
            for member in members
        ]
        assert names == sorted(names), "tar members are not sorted"
        assert all(member.mtime == epoch for member in members)
        assert all(
            (member.uid, member.gid, member.uname, member.gname) == (0, 0, "", "")
            for member in members
        )
        assert all(member.mode in {0o644, 0o755} for member in members)
        assert all(member.isfile() or member.isdir() for member in members)
PY
```

To check the unset default directly, using the same `$work` from above, build
one sdist from the clean `default` export with the variable removed and check
that the gzip header and every tar member have mtime `0`:

```bash
(cd "$work/default" && env -u SOURCE_DATE_EPOCH uv build --sdist --no-create-gitignore --out-dir "$work/default-dist")
python3 - "$work/default-dist"/*.tar.gz <<'PY'
import struct
import sys
import tarfile
from pathlib import Path

path = sys.argv[1]
raw = Path(path).read_bytes()
assert raw[3] & 0x08 == 0, "gzip filename flag is set"
assert struct.unpack("<I", raw[4:8])[0] == 0
with tarfile.open(path, "r:gz") as archive:
    assert all(member.mtime == 0 for member in archive.getmembers())
print(f"{path}: gzip and tar mtime 0")
PY
```

### Installed-distribution matrix

The reproducibility check above does not install anything. Verify the built
wheel through the installed-package contract with a fresh target interpreter:

```bash
uv sync --locked --extra dev
FEP_DISTRIBUTION_PYTHON=3.12 uv run --locked python -m pytest \
  tests/test_distribution.py tests/test_identity_distribution.py -q -s --no-cov
```

`tests/test_distribution.py` builds the canonical wheel with the default
fresh-sdist route, installs it into an isolated environment, and checks the
packaged namespace, resources, typing, API, and console scripts.
`tests/test_identity_distribution.py` builds and installs both the canonical
and compatibility distributions, checks canonical ownership and the deprecated
aliases, and exercises install/uninstall transitions. Hosted CI runs the
distribution contract for CPython 3.11--3.14 on Ubuntu, macOS, and Windows;
the [release procedure](../publication/release.md#independent-distribution-observations)
owns independent runner collection (`docs/distribution_matrix.py collect`) and
review (`review`) for every required cell. A local single-cell run does not
establish another platform's compatibility.

## Relation to release procedure and release packet

The [release procedure](../publication/release.md#steps) builds both
distributions in step 5 from a clean checkout of the saved hosted SHA into an
empty `dist/` directory and records the exact uploaded filename-to-SHA-256
inventory. The deterministic backend makes local and CI builds of the same
source metadata-stable; it does not determine that inventory or approve the
upload. Hash the actual bytes you upload and follow the owner approval and
reconfirmation steps.

The release evidence bundle (the release packet) built by
[`scripts/build_release_bundle.py`](../../scripts/README.md) is a separate
deterministic `.tar.gz` archive with its own manifest, checksum table, and
live-checkout validation. Its contract is in
[`src/fep_formal/output/release_bundle/README.md`](../../src/fep_formal/output/release_bundle/README.md).
It is not the wheel/sdist pair and retains its own fail-closed checks; building
reproducible distributions neither replaces it nor authorizes publication.

## Scope limits

The deterministic sdist policy and clean-export comparison are local
reproducibility checks for identical source, toolchain, and platform. They:

- do not rewrite wheel members, so wheel bytes still depend on setuptools,
  Python, zip timestamps, and other build-environment inputs;
- do not prove cross-platform compiler, interpreter, zlib, or runtime identity;
  builds on different operating systems, architectures, or toolchains may
  differ even with the same source and epoch;
- do not establish that an exported tree is the reviewed commit unless the
  export is taken from that full SHA, and do not validate payload content or
  installed-package compatibility;
- do not replace the hosted release gate (`release_check.py --hosted`), the
  required installed-wheel matrix, release-bundle validation, or repository
  owner approval, tagging, and publishing authority.

The backend normalizes archive metadata only; it is not a signature or
provenance mechanism.
