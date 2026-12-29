"""Compare frozen H3 bytes across enumerated Lean 4.35 and 4.36 migrations."""

from __future__ import annotations

import base64
import hashlib
import json
import re
import zlib
from collections.abc import Mapping, Sequence
from pathlib import Path

_CARRIER_IMPORT_ADDITIONS = {
    "src/fep_formal/formal/markov_semigroup.lean": (),
    "src/fep_formal/formal/gaussian_information_geometry.lean": (),
    "src/fep_formal/formal/smooth_information_geometry.lean": (),
    "src/fep_formal/formal/h3_reference_model.lean": (
        "Lean.Data.Json.Basic",
        "Lean.Data.Json.FromToJson.Basic",
    ),
    "src/fep_formal/formal/fin4_gaussian_semigroup.lean": (
        "Mathlib.Probability.Distributions.Gaussian.Fernique",
    ),
    "src/fep_formal/formal/gaussian_precision_conditioning.lean": (
        "Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic",
    ),
    "src/fep_formal/formal/scalar_gaussian_semigroup.lean": (),
    "src/fep_formal/formal/compositions/smooth_reference_kernel.lean": (),
    "src/fep_formal/formal/compositions/gaussian_filter.lean": (
        "Mathlib.Probability.Kernel.Composition.WithDensity",
    ),
    "src/fep_formal/formal/compositions/gaussian_control.lean": (),
}

_CARRIER_EXPORTED_SUPPORT = {
    "src/fep_formal/formal/scalar_gaussian_semigroup.lean": (
        "noncomputable def rateDenominator",
        "theorem stationaryVariance_pos",
    ),
    "src/fep_formal/formal/compositions/gaussian_control.lean": (
        "noncomputable instance actionKernelFamily_isMarkovKernel",
        "noncomputable def boolDynamics",
    ),
}


_HISTORICAL_SCALAR_REPLAY = "tests/fixtures/historical_scalar_gaussian_semigroup_Y.txt"
_HISTORICAL_SCALAR_BASELINE_SHA256 = (
    "69a25520efda55eac16f0785662b0d4ee830bae216ddda9e2845482738946a22"
)
_RECOGNIZED_SCALAR_PROOF_REFACTOR_SHA256 = (
    "b10823429b5a182b37303aa970162e8587c9d2bb6c20554c1f5ef20eeb005766"
)


def historical_scalar_static_replay_source(live: bytes, archived: bytes) -> bytes:
    """Authenticate the 4.35 successor and exact 4.36 tactic cleanup for history.

    This returns accepted-Y source bytes for the existing migration inverse.
    It does not certify current H3 execution, reseal receipts, or strip proofs.
    """
    # Undo only the Lean 4.36 unused-tactic cleanup, then authenticate the
    # entire exact predecessor; unrelated proof/statement drift still fails.
    live = live.replace(
        b"(hOne.sub (model.decay_tendsto_zero.pow 2)) using 1\n  norm_num\n",
        b"(hOne.sub (model.decay_tendsto_zero.pow 2)) using 1\n  all_goals norm_num\n",
        1,
    )
    if (
        hashlib.sha256(live).hexdigest()
        == "98248c0f588c3f7d9a0fa44368acb0e952d4c3e4739ea1c6b19fddc8357e4397"
    ):
        from tests._support.source_epoch import predecessor_source

        live = predecessor_source(
            Path(__file__).resolve().parents[2],
            "src/fep_lean/formal/scalar_gaussian_semigroup.lean",
            live,
        )
    assert hashlib.sha256(live).hexdigest() == (
        _RECOGNIZED_SCALAR_PROOF_REFACTOR_SHA256
    ), "unrecognized live scalar historical replay source"
    assert hashlib.sha256(archived).hexdigest() == (
        _HISTORICAL_SCALAR_BASELINE_SHA256
    ), "historical scalar replay archive identity changed"
    return archived


_HISTORICAL_GAUSSIAN_REPLAY = (
    "tests/fixtures/historical_gaussian_precision_conditioning_Y.txt"
)
_HISTORICAL_GAUSSIAN_BASELINE_SHA256 = (
    "8291230f5e0c116dfa5c3a3ad9ad2a3e2b05477f8338fe5091d3a1d9a5ffc225"
)
_RECOGNIZED_GAUSSIAN_EXTENSION_SHA256 = (
    "b77f3f9187f93d15a359df5c22d4b28ee5ccfc6290d8c4bb9d59a8fadb87b93a"
)


def historical_gaussian_static_replay_source(live: bytes, archived: bytes) -> bytes:
    """Authenticate one exact theorem-extension successor for static history.

    Replay accepted-Y bytes through the existing migration inverse only.
    This neither certifies current H3 execution nor changes frozen evidence.
    """
    assert hashlib.sha256(live).hexdigest() == (
        _RECOGNIZED_GAUSSIAN_EXTENSION_SHA256
    ), "unrecognized live Gaussian historical replay source"
    assert hashlib.sha256(archived).hexdigest() == (
        _HISTORICAL_GAUSSIAN_BASELINE_SHA256
    ), "historical Gaussian replay archive identity changed"
    return archived


def historical_carrier_bytes(relative: str, live: bytes) -> bytes:
    """Reverse only known carrier migration edits, never update frozen evidence.

    Callers must compare the returned bytes with the immutable historical
    digest. Any other statement, proof, carrier, or import change survives
    this reversal and therefore invalidates that comparison. Exact recognized
    scalar proof-refactor and Gaussian theorem-extension successors use pinned
    accepted-Y bytes
    for historical/static replay only; current execution acceptance is separate.
    """
    if (
        relative == "src/fep_formal/formal/scalar_gaussian_semigroup.lean"
        and hashlib.sha256(live).hexdigest() != _HISTORICAL_SCALAR_BASELINE_SHA256
    ):
        live = historical_scalar_static_replay_source(
            live,
            (
                Path(__file__).resolve().parents[2] / _HISTORICAL_SCALAR_REPLAY
            ).read_bytes(),
        )
    if (
        relative == "src/fep_formal/formal/gaussian_precision_conditioning.lean"
        and hashlib.sha256(live).hexdigest() != _HISTORICAL_GAUSSIAN_BASELINE_SHA256
    ):
        live = historical_gaussian_static_replay_source(
            live,
            (
                Path(__file__).resolve().parents[2] / _HISTORICAL_GAUSSIAN_REPLAY
            ).read_bytes(),
        )
    if (
        relative == "src/fep_formal/formal/markov_semigroup.lean"
        and hashlib.sha256(live).hexdigest()
        == "78553d0eff3e8588b62faeef9cf2c96cc1a9c8356e411cad76342ba35ae3730c"
    ):
        from tests._support.source_epoch import predecessor_source

        live = predecessor_source(
            Path(__file__).resolve().parents[2],
            "src/fep_lean/formal/markov_semigroup.lean",
            live,
        )
    additions = _CARRIER_IMPORT_ADDITIONS[relative]
    migrated = live.decode("utf-8")
    assert migrated.startswith("module\n"), relative
    assert migrated.count("\n@[expose] public section\n") == 1, relative
    historical = migrated.removeprefix("module\n").replace(
        "\n@[expose] public section\n", "", 1
    )
    for dependency in additions:
        extra_import = f"public import {dependency}\n"
        assert historical.count(extra_import) == 1, relative
        historical = historical.replace(extra_import, "", 1)
    historical = re.sub(r"(?m)^public import ", "import ", historical)
    for support in _CARRIER_EXPORTED_SUPPORT.get(relative, ()):
        # Declarations may continue on the next line; retain that exact suffix.
        pattern = rf"(?m)^{re.escape(support)}(?=\s)"
        assert len(re.findall(pattern, historical)) == 1, relative
        historical = re.sub(pattern, f"private {support}", historical, count=1)
    return historical.encode("utf-8")


def historical_toolchain_files(project_root: Path) -> dict[str, bytes]:
    """Read the existing sealed 4.34.1 inputs without changing any live pin.

    These are historical bytes, not a claim that the installed compiler uses
    them. They cannot make a changed historical test source pass custody.
    """
    resource = project_root / "tests/fixtures/custody_toolchain_4_34_1.json"
    raw = resource.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == (
        "9916471b29cec86a3a77b2983f854207be112b8b87d233c202bfbcd160f4158c"
    )
    fixture = json.loads(raw)
    assert fixture["kind"] == "historical-custody-unit-fixture"
    assert fixture["source_commit"] == "5e1cc9095b5f0590772c739d27558c2c711f9a44"
    assert set(fixture["files"]) == {
        "lean/lean-toolchain",
        "lean/lakefile.lean",
        "lean/lake-manifest.json",
    }
    return {
        relative: text.encode("utf-8") for relative, text in fixture["files"].items()
    }


def assert_historical_repair_bindings(
    project_root: Path,
    repair_path: Path,
    receipt_sha256: str,
    source_paths: Sequence[str],
    *,
    historical_tests: Mapping[str, str],
) -> None:
    """Keep an immutable repair bound to history and reject live substitution.

    Every unchanged resource still binds its exact live bytes. Only enumerated
    Lean migration edits are inverted, and the result must match the immutable
    recorded digest. Historical tests retain their recorded digests in the
    sealed receipt; updated tests are deliberately not execution evidence for
    that old epoch. No receipt or source file is rewritten by this check.
    """
    from tests._support.custody_fixture_knobs import _logical_source

    receipt_bytes = repair_path.read_bytes()
    assert hashlib.sha256(receipt_bytes).hexdigest() == receipt_sha256
    recorded = json.loads(receipt_bytes)["source_sha256"]
    logical_paths = {
        path.replace("src/fep_formal/", "src/fep_lean/", 1): path
        for path in source_paths
    }
    assert len(logical_paths) == len(source_paths)
    assert set(recorded) == set(logical_paths)
    logical_paths = {
        logical: _logical_source(project_root, path)
        .relative_to(project_root)
        .as_posix()
        for logical, path in logical_paths.items()
    }
    pins = historical_toolchain_files(project_root)
    migrated = set(pins) | set(historical_tests)
    for logical, relative in logical_paths.items():
        live = (project_root / relative).read_bytes()
        if relative in pins:
            historical = pins[relative]
        elif relative in historical_tests:
            assert recorded[logical] == historical_tests[relative]
            assert hashlib.sha256(live).hexdigest() != recorded[logical]
            continue
        elif relative.startswith("src/fep_formal/formal/"):
            historical = historical_carrier_bytes(relative, live)
            migrated.add(relative)
        else:
            historical = live
        assert hashlib.sha256(historical).hexdigest() == recorded[logical], relative
    # An exact mismatch roster prevents unrelated source drift from being
    # excused as a generic migration or promoted to current acceptance.
    assert {
        relative
        for logical, relative in logical_paths.items()
        if hashlib.sha256((project_root / relative).read_bytes()).hexdigest()
        != recorded[logical]
    } == migrated


HISTORICAL_CUSTODY_ARCHIVE = "tests/fixtures/historical_h3_custody_sources.json"
HISTORICAL_CUSTODY_ARCHIVE_SHA256 = (
    "2e279ffd13826b1eb2a07a5652d8e07e52ce5e0e3590b041418ab46d8a126eb1"
)
HISTORICAL_MANIFEST_ARCHIVE = "tests/fixtures/historical_h3_custody_manifest.json"
HISTORICAL_MANIFEST_ARCHIVE_SHA256 = (
    "5d44c38f15ae28b3bf7732ebe60edbcf2c6e27050dfb28fd6a466ebcdf890b18"
)
_HISTORICAL_MANIFEST_SHA256 = (
    "c1dff5c5753162d1cf91fb27c5cb08777d385db4c606bd65a136d2c93acf07ce"
)
_CATEGORY_MANIFEST_SHA256 = (
    "e99bc2bb55d88872d04a851430fae6ca9978bc9aea12de493e923c3d8b9f4157"
)
_CATEGORY_OWNER_BLOCK = (
    b"    FormalModule(\n"
    b'        resource="compositions/finite_kernel_category.lean",\n'
    b'        lean_module="FepSketches.compositions.finite_kernel_category",\n'
    b"        role=FormalModuleRole.COMPOSITION,\n"
    b'        declaration_namespace="FEPComposed.FiniteKernelCategory",\n'
    b"    ),\n"
)
_CATEGORY_OWNER_ANCHOR = (
    b"    FormalModule(\n"
    b'        resource="compositions/smooth_reference_kernel.lean",\n'
    b'        lean_module="FepSketches.compositions.smooth_reference_kernel",\n'
    b"        role=FormalModuleRole.COMPOSITION,\n"
    b'        declaration_namespace="FEPComposed.SmoothReferenceKernel",\n'
    b"    ),\n"
)
# The factorized GNN denotation is a second prospective foundation owner. Its
# manifest block is recognized by exact digest and subtracted before the
# category transition, so the historical preimage is recovered unchanged.
_FACTORIZED_MANIFEST_SHA256 = (
    "92d9e1908f419512bec33786655e264508ae12322b9fd84f7b576378d928393e"
)
_FACTORIZED_OWNER_BLOCK = (
    b"    FormalModule(\n"
    b'        resource="gnn_denotation_factorized.lean",\n'
    b'        lean_module="FepSketches.gnn_denotation_factorized",\n'
    b"        role=FormalModuleRole.FOUNDATION,\n"
    b'        declaration_namespace="FEP.GnnFactorized",\n'
    b"    ),\n"
)
_FACTORIZED_OWNER_ANCHOR = (
    b"    FormalModule(\n"
    b'        resource="gnn_denotation_continuous.lean",\n'
    b'        lean_module="FepSketches.gnn_denotation_continuous",\n'
    b"        role=FormalModuleRole.FOUNDATION,\n"
    b'        declaration_namespace="FEP.GnnContinuous",\n'
    b"    ),\n"
)
HISTORICAL_METADATA_ARCHIVE = "tests/fixtures/historical_h3_custody_metadata.json"
HISTORICAL_METADATA_ARCHIVE_SHA256 = (
    "8ae9aff5bdc2061bdae4d419ec8203dc5f10975a379f35c3000cff814ff71d5d"
)
_HISTORICAL_LOCK_ARCHIVE = (
    Path(__file__).resolve().parent.parent
    / "fixtures"
    / "historical_h3_custody_lock.json"
)
_HISTORICAL_LOCK_SHA256 = (
    "9ac2d0173116817a20aeb9393f42a32174631a340d830edc7732f00a6a089623"
)
# The reviewed Python 3.11/Pillow 13 lock is a new profile, not a reversible
# commentary delta: uv removed the 3.10-only resolution and wheel inventory.
# Its exact predecessor is retained as a frozen archive for historical controls.
_FLOOR_LOCK_SHA256 = "5301956db0694e7fe19949769480a03bbe24a4fcdd76511b54490867102d9b36"
# The reviewed python-dependencies upgrade (ast-serialize 0.13.1, librt 0.16.0,
# matplotlib 3.11.2, mypy 2.4.1, pytest-httpserver 1.2.0, ruff 0.17.3 and
# types-PyYAML 20261103; pytest stays 9.1.1 because xdist 3.8.0 loses loadgroup
# grouping under pytest 9.2's private NodeId change) rewrote the wheel
# inventory and is likewise not reversible line-by-line. The next profile
# advances only pytest-httpserver to 1.2.1, ruff to 0.17.4 and types-PyYAML
# to 20261111. The third advances only ruff to 0.17.5 and types-PyYAML to
# 20261113, with pytest still 9.1.1 for the same reason. The fourth advances
# PyYAML to 6.0.4, ruff to 0.17.6 and types-PyYAML to 20261122. The fifth
# advances only pytest to 9.2.0 and pytest-xdist to 3.9.0. The sixth updates
# only types-PyYAML to 6.0.12.20261206 (#422). The seventh advances PyYAML to
# 6.0.5, mypy to 2.5.0 (with librt 0.17.0 and mypy-extensions 1.2.0), ruff to
# 0.17.7 and types-PyYAML to 6.0.12.20261216 (#450, 2026-12-24). All seven
# profiles share the authenticated predecessor archive.
_DEPENDENCY_UPGRADE_LOCK_SHA256S = (
    "ba277c91ae48671009f68b75a367ec93ce4a598cd678599c22f1534c5ecaae4b",
    "0dde7b33869c6508caa52c0d836b13e9908429d520a6eafc4f1387021215d918",
    "eac04aae6655702ca5d054b973162d4a9c4ec5f8a0e475a7341e0fb79592a1c5",
    "2e231ec0365d88cfcbbfa357861691855327fd0260a80f1398d6fdd1c1022316",
    "872b75906164d707cc4aabbe92f67d28bf12a78c83ddf8d1525ed23effbba32d",
    "fac9e8d5a6d60448f43cf58c589e46a20425f984732185d2d218a1304bc72a66",
    "18dd841d4fefc83ad2a85f6473d28445f4be5e4202a77cf94745497496eee857",
)


def _historical_lock_from_archive() -> bytes:
    """Recover only the exact predecessor lock used by historical custody tests."""
    payload = json.loads(_HISTORICAL_LOCK_ARCHIVE.read_bytes())
    assert set(payload) == {
        "schema_version",
        "kind",
        "source_commit",
        "encoding",
        "evidence_boundary",
        "sha256",
        "size",
        "data",
    }
    assert payload["schema_version"] == 1
    assert payload["kind"] == "historical-h3-custody-lock-companion"
    assert payload["source_commit"] == "360139b4d1a6f4f8fba1ae5c9eb9fd505eadf302"
    assert payload["encoding"] == "zlib+base64"
    assert payload["sha256"] == _HISTORICAL_LOCK_SHA256
    raw = zlib.decompress(base64.b64decode(payload["data"]))
    assert len(raw) == payload["size"]
    assert hashlib.sha256(raw).hexdigest() == _HISTORICAL_LOCK_SHA256
    return raw


_ARCHIVED_METADATA_SHA256 = (
    "a93635ab635881aac257efdc3a6d627f73bb7865c5626a83aaa6aa8d06b90737"
)
_RECORDED_METADATA_SHA256 = (
    "f8f2b0a7e575237fe75041d836d0c30a545b2efb3bc9a9e1a91f2c16abb44b96"
)
_T01_NORMALIZED_METADATA_SHA256 = (
    "388f3415107f756bf9bac21712e48e4a3a3a37b99b77ee068802f254aaeee2f1"
)
# P09 changes only the misleading coverage comment; exact metadata is still
# authenticated before the unchanged historical companion can be decoded.
_P09_NORMALIZED_METADATA_SHA256 = (
    "863aa12a02252166d024eace543f6edde6b8e8a1a16fbd3e27ecc37c4df708ad"
)
_P08_NORMALIZED_METADATA_SHA256 = (
    "d7ed08b3f006b84c1663bbc160f683d56405ade76739aa292f8a5440baeb98e1"
)
_P08_P09_NORMALIZED_METADATA_SHA256 = (
    "e3dc9c2f05b7793788a8cd9e42f44c6ff9fcf501b7414742ba3b7fc224874cd8"
)
_UV_REQUIREMENT = b'\n[tool.uv]\nrequired-version = "==0.13.7"\n'
# The retained predecessor epoch carries the 0.13.0 guard. Both reviewed epochs
# strip to the same normalized profile, so either satisfies the requirement.
_UV_REQUIREMENT_HISTORICAL = b'\n[tool.uv]\nrequired-version = "==0.13.0"\n'
_UV_REQUIREMENTS = (_UV_REQUIREMENT, _UV_REQUIREMENT_HISTORICAL)


def _strip_uv_requirement(profile: bytes) -> bytes:
    """Remove exactly one reviewed guard; an unknown guard survives unchanged."""
    for token in _UV_REQUIREMENTS:
        if profile.count(token) == 1:
            return profile.replace(token, b"", 1)
    return profile


_HISTORICAL_CUSTODY_ORIGINALS = {
    "src/fep_lean/formal/compositions/h3_case_study.lean": (
        "7a8ba9346dc9ab700ac6276c26421b46c0437eabaab7cd448a2bc05998318849",
        252275,
        60488,
    ),
    "tests/test_horizon2_gaussian_vfe_readiness.py": (
        "b36f3a1b9e80f7e83705178c31d7483b8a334e8c2d905508f39154e13fcb2455",
        34650,
        10244,
    ),
}
_HISTORICAL_CUSTODY_SOURCE_PATHS = frozenset(
    (
        "lean/lake-manifest.json",
        "lean/lakefile.lean",
        "lean/lean-toolchain",
        "pyproject.toml",
        "uv.lock",
        "src/fep_lean/formal/manifest.py",
        "src/fep_lean/formal/gaussian_information_geometry.lean",
        "lean/FepSketches/gaussian_information_geometry.lean",
        "src/fep_lean/formal/smooth_information_geometry.lean",
        "lean/FepSketches/smooth_information_geometry.lean",
        "src/fep_lean/formal/compositions/gaussian_filter.lean",
        "lean/FepSketches/compositions/gaussian_filter.lean",
        "src/fep_lean/formal/h3_reference_model.lean",
        "lean/FepSketches/h3_reference_model.lean",
        "src/fep_lean/formal/compositions/h3_case_study.lean",
        "lean/FepSketches/compositions/h3_case_study.lean",
        "specs/done/horizon-2-smooth-stochastic/readiness/acceptance.json",
        "specs/done/horizon-2-smooth-stochastic/readiness/matrix.yaml",
        "specs/done/horizon-2-smooth-stochastic/slices/07-r0-gaussian-vfe-natural-gradient.md",
        "specs/done/horizon-2-smooth-stochastic/spikes/07_gaussian_vfe_natural_gradient.lean",
        "tests/test_horizon2_gaussian_vfe_readiness.py",
        "tests/_support/h2_r0_custody.py",
    )
)


def historical_manifest_bytes(project_root: Path, live: bytes) -> bytes:
    """Recover authenticated history only from the two exact recognized inputs.

    Recognizing the prospective category manifest is a static input transition,
    not approval of its mathematical API or execution. Unknown live changes
    fail before decoding, and a changed companion fails before decoding too.
    The historical validator and every existing archive remain unchanged.
    """
    from tests._support.source_epoch import before_agency_manifest

    live = before_agency_manifest(live)
    if b"fep_formal" in live:
        assert live.count(b"from fep_formal.lean_source import ") == 1
        assert live.count(b'"fep_formal"') == 3
        assert live.count(b"fep_formal") == 4
        live = live.replace(
            b"from fep_formal.lean_source import ",
            b"from fep_lean.lean_source import ",
            1,
        )
        live = live.replace(b'"fep_formal"', b'"fep_lean"')
    # The enum stays unchanged; authenticate the complete historical preimage
    # before removing its reviewed lint-only annotation for static replay.
    enum_note = b"  # noqa: UP042 - Preserve the public Enum string representation."
    unannotated = live.replace(enum_note, b"", 1)
    if live.count(enum_note) == 1 and hashlib.sha256(unannotated).hexdigest() in {
        _HISTORICAL_MANIFEST_SHA256,
        _CATEGORY_MANIFEST_SHA256,
        _FACTORIZED_MANIFEST_SHA256,
    }:
        live = unannotated
    if hashlib.sha256(live).hexdigest() == _FACTORIZED_MANIFEST_SHA256:
        assert live.count(_FACTORIZED_OWNER_BLOCK) == 1
        assert live.count(_FACTORIZED_OWNER_ANCHOR + _FACTORIZED_OWNER_BLOCK) == 1
        live = live.replace(_FACTORIZED_OWNER_BLOCK, b"", 1)
    live_digest = hashlib.sha256(live).hexdigest()
    if live_digest not in {_HISTORICAL_MANIFEST_SHA256, _CATEGORY_MANIFEST_SHA256}:
        from tests._support.source_epoch import predecessor_source

        live = predecessor_source(project_root, "src/fep_lean/formal/manifest.py", live)
        live_digest = hashlib.sha256(live).hexdigest()
    assert live_digest in {_HISTORICAL_MANIFEST_SHA256, _CATEGORY_MANIFEST_SHA256}, (
        "unreviewed live custody manifest: src/fep_formal/formal/manifest.py"
    )
    predecessor = live
    if live_digest == _CATEGORY_MANIFEST_SHA256:
        assert live.count(_CATEGORY_OWNER_BLOCK) == 1
        assert live.count(_CATEGORY_OWNER_ANCHOR + _CATEGORY_OWNER_BLOCK) == 1
        predecessor = live.replace(_CATEGORY_OWNER_BLOCK, b"", 1)

    raw = (project_root / HISTORICAL_MANIFEST_ARCHIVE).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == HISTORICAL_MANIFEST_ARCHIVE_SHA256, (
        "historical custody manifest archive identity changed"
    )
    payload = json.loads(raw)
    assert set(payload) == {
        "schema_version",
        "kind",
        "source_commit",
        "encoding",
        "evidence_boundary",
        "files",
    }
    assert type(payload["schema_version"]) is int and payload["schema_version"] == 1
    assert payload["kind"] == "historical-h3-custody-manifest-companion"
    assert payload["source_commit"] == "5e1cc9095b5f0590772c739d27558c2c711f9a44"
    assert payload["encoding"] == "zlib+base64"
    assert payload["evidence_boundary"] == (
        "Original public manifest bytes for offline historical custody unit controls. "
        "No Lean/test execution, current native acceptance, or renewed scientific approval."
    )
    relative = "src/fep_lean/formal/manifest.py"
    assert set(payload["files"]) == {relative}
    entry = payload["files"][relative]
    assert set(entry) == {"sha256", "size", "data"}
    assert entry["sha256"] == _HISTORICAL_MANIFEST_SHA256
    assert type(entry["size"]) is int and entry["size"] == 22567
    assert isinstance(entry["data"], str) and len(entry["data"]) == 4456
    compressed = base64.b64decode(entry["data"], validate=True)
    decoder = zlib.decompressobj()
    data = decoder.decompress(compressed, entry["size"] + 1)
    assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
    assert len(data) == entry["size"]
    assert hashlib.sha256(data).hexdigest() == _HISTORICAL_MANIFEST_SHA256
    assert predecessor == data, "category owner subtraction changed historical bytes"
    return data


def _recorded_pyproject_release(data: bytes) -> bytes:
    """Apply only root release tokens already allowed by the unchanged owner."""
    from tests._support.h2_r0_custody import RELEASE_METADATA_REPLACEMENTS
    from tests._support.release_lineage import LATER_RELEASE_VERSIONS

    historical, recorded = (
        token.encode() for token in RELEASE_METADATA_REPLACEMENTS["pyproject.toml"]
    )
    candidates = [
        recorded,
        *(
            recorded.replace(b'"1.4.0"', f'"{v}"'.encode())
            for v in LATER_RELEASE_VERSIONS
        ),
    ]
    present = [token for token in candidates if token in data]
    assert len(present) == 1 and data.count(present[0]) == 1, (
        "unreviewed root release token: pyproject.toml"
    )
    assert historical not in data, "unreviewed root release token: pyproject.toml"
    return data.replace(present[0], recorded, 1)


def _identity_metadata_predecessor(live: bytes) -> bytes:
    """Reverse the exact identity packaging delta only after full-profile sealing."""
    replacements = (
        (b'name = "fep-formal"\n', b'name = "fep_lean"\n', 1),
        (
            b'fep-formal = "fep_formal.cli:main"\nfep-lean = "fep_formal.cli:legacy_main"\n',
            b'fep-lean = "fep_lean.cli:main"\n',
            1,
        ),
        (b'include = ["fep_formal*", "fep_lean"]\n', b'include = ["fep_lean*"]\n', 1),
        (
            b'fep_formal = ["data/*.yaml", "formal/*.lean", "formal/compositions/*.lean"]\nfep_lean = ["**/*.pyi", "py.typed"]\n',
            b'fep_lean = ["data/*.yaml", "formal/*.lean", "formal/compositions/*.lean"]\n',
            1,
        ),
        (b'"src/fep_formal/', b'"src/fep_lean/', 7),
    )
    candidate = live
    for current, recorded, count in replacements:
        if candidate.count(current) != count:
            return live
        candidate = candidate.replace(current, recorded)
    normalized = _recorded_pyproject_release(_strip_uv_requirement(candidate))
    if hashlib.sha256(normalized).hexdigest() != (
        "b735a00e551b460b224e4780765104647f52b1e5bf9f7df9d6effb7ea1cf62f7"
    ):
        return live
    return candidate


_FLOOR_METADATA = (
    b"# Pillow is transitive through matplotlib. Keep the resolved decoder at the\n"
    b"# first release outside every open Pillow advisory; 13.0.0 requires Python\n"
    b"# >=3.11, which is also the supported packaging floor. Do not lower.\n"
    b"# Werkzeug is transitive through pytest-httpserver. Keep it at the first\n"
    b"# release outside the open Werkzeug advisory; 3.1.9 is the published fix\n"
    b"# for security alert 1. Do not lower.\n"
    b'constraint-dependencies = ["pillow>=13.0.0", "werkzeug>=3.1.9"]\n'
)
_FLOOR_REQUIRES_COMMENT = (
    b"# 3.11 is the oldest release still receiving security fixes (3.10 reached\n"
    b"# end of life 2026-10-01). Pillow 13.0.0 declares requires-python >=3.11, so an\n"
    b"# older advertised range keeps a vulnerable decoder in the lock while\n"
    b"# Dependabot resolves at the declared floor. Do not lower.\n"
)
_FLOOR_MYPY_COMMENT = (
    b"# covered separately by the declared Python 3.11+ distribution matrix.\n"
)
_FLOOR_PYPROJECT_SHA256 = (
    "079d3655ee1242d59c73b4668fdad201ede746dfccabeaa0d44e38b54a1061f7"
)
# The floor digest seals the 2.1.0 root release token. A later approved root
# release (tests/_support/release_lineage.py) changes only that token, so the
# floor profile is compared with the token mapped back to the sealed release.
_FLOOR_RELEASE_TOKEN = b'[project]\nname = "fep-formal"\nversion = "2.1.0"\n'


def _floor_profile_digest(live: bytes) -> str:
    """Digest the floor profile with one approved root release token sealed."""
    from tests._support.release_lineage import LATER_RELEASE_VERSIONS

    for version in LATER_RELEASE_VERSIONS:
        token = _FLOOR_RELEASE_TOKEN.replace(b'"2.1.0"', f'"{version}"'.encode())
        if live.count(token) == 1:
            live = live.replace(token, _FLOOR_RELEASE_TOKEN, 1)
            break
    return hashlib.sha256(live).hexdigest()


def _python_floor_metadata_predecessor(live: bytes) -> bytes:
    """Reverse the reviewed packaging changes for historical fixture checks."""
    # The setuptools change followed Ruff's move to py311. Reverse both
    # only when the entire candidate matches the sealed Python floor profile.
    ruff_current = b'target-version = "py311"\n'
    ruff_predecessor = live.replace(ruff_current, b'target-version = "py310"\n', 1)
    build_current = b'requires = ["setuptools>=84.1.0"]\n'
    if ruff_predecessor.count(build_current) == 1:
        ruff_predecessor = ruff_predecessor.replace(
            build_current, b'requires = ["setuptools>=77.0.3"]\n', 1
        )
    if (
        live.count(ruff_current) == 1
        and _floor_profile_digest(ruff_predecessor) == _FLOOR_PYPROJECT_SHA256
    ):
        live = ruff_predecessor
    floor = b'requires-python = ">=3.11"\n'
    historical = b'requires-python = ">=3.10"\n'
    mypy_historical = (
        b"# covered separately by the declared Python 3.10+ distribution matrix.\n"
    )
    if (
        _floor_profile_digest(live) != _FLOOR_PYPROJECT_SHA256
        or live.count(_FLOOR_METADATA) != 1
        or live.count(_FLOOR_REQUIRES_COMMENT) != 1
        or live.count(_FLOOR_MYPY_COMMENT) != 1
        or live.count(floor) != 1
    ):
        return live
    return (
        live.replace(_FLOOR_METADATA, b"", 1)
        .replace(_FLOOR_REQUIRES_COMMENT, b"", 1)
        .replace(_FLOOR_MYPY_COMMENT, mypy_historical, 1)
        .replace(floor, historical, 1)
    )


_SDIST_BACKEND_LINES = (
    b'build-backend = "fep_build_backend"\n'
    b'backend-path = ["compat/fep-lean/build_backend"]\n'
)
_SDIST_BACKEND_LINES_PREDECESSOR = b'build-backend = "setuptools.build_meta"\n'


def function_ratchet_metadata_predecessor(live: bytes) -> bytes:
    """Reverse reviewed metadata changes for historical controls only.

    The deterministic sdist backend build-system delta is reversed first only
    when the complete remaining profile authenticates through the existing
    sealed chain. Unknown changes survive unchanged so the historical metadata
    gate still refuses them before parsing or decoding any companion.
    """
    # Accept the one additional packaged JSON file only if the entire
    # predecessor still authenticates against the sealed metadata profiles.
    exchange = b'fep_formal = ["data/*.yaml", "data/formal-exchange.json", "formal/*.lean", "formal/compositions/*.lean"]\n'
    if live.count(exchange) == 1:
        previous = live.replace(
            exchange, exchange.replace(b'"data/formal-exchange.json", ', b""), 1
        )
        # Only this earlier sealed profile exempted the audit reader from
        # the statement limit. Leave an unrecognized profile untouched.
        anchor = b'"src/fep_formal/verification/_subprocess.py" = ["PLR0915"]\n'
        audit = b'"src/fep_formal/verification/formalism_audit.py" = ["PLR0915"]\n'
        if audit not in previous and previous.count(anchor) == 1:
            previous = previous.replace(anchor, anchor + audit, 1)
        candidate = function_ratchet_metadata_predecessor(previous)
        return live if candidate == previous else candidate
    if live.count(_SDIST_BACKEND_LINES) != 1:
        return _function_ratchet_metadata_predecessor(live)
    candidate = _function_ratchet_metadata_predecessor(
        live.replace(
            _SDIST_BACKEND_LINES,
            _SDIST_BACKEND_LINES_PREDECESSOR,
            1,
        )
    )
    if b'name = "fep-formal"\n' in candidate:
        return live
    return candidate


def _function_ratchet_metadata_predecessor(live: bytes) -> bytes:
    """Authenticate and reverse the sealed P06 lint policy before the backend."""
    live = _python_floor_metadata_predecessor(live)
    if b'name = "fep-formal"\n' in live:
        predecessor = _identity_metadata_predecessor(live)
        if predecessor == live:
            return live
        live = predecessor
    if sum(live.count(token) for token in _UV_REQUIREMENTS) != 1:
        return live
    normalized = _recorded_pyproject_release(_strip_uv_requirement(live))
    # Exact American package-description successor; historical/static replay only.
    # Authenticate the complete release-normalized profile before changing bytes.
    if (
        hashlib.sha256(normalized).hexdigest()
        == "b735a00e551b460b224e4780765104647f52b1e5bf9f7df9d6effb7ea1cf62f7"
    ):
        current = b'description = "FEP Lean4 catalog, OpenGauss-oriented session model, manuscript artifacts"\n'
        historical = b'description = "FEP Lean4 catalogue, OpenGauss-oriented session model, manuscript artifacts"\n'
        assert live.count(current) == 1
        live = live.replace(current, historical, 1)
        normalized = _recorded_pyproject_release(_strip_uv_requirement(live))
    if hashlib.sha256(normalized).hexdigest() != (
        "08901ea1eb52a26b19067d292be8169591d16ad16b0112bbaccc2c4cf36353ab"
    ):
        return live
    rule = b'    "PLR0915", # statement complexity; source-line spans have a separate ratchet\n'
    policy = b'\n# A statement is not a source line. Keep a 100-statement ceiling for active\n# Python and separately enforce the issue\'s 200-line limit in the seven\n# refactored owners. Existing exceptions below are bounded by function name\n# and statement count in test_check_inventory.py; new or larger exceptions fail.\n[tool.ruff.lint.pylint]\nmax-statements = 100\n\n[tool.ruff.lint.per-file-ignores]\n"specs/h3-reference-study/bundle_study.py" = ["PLR0915"]\n"specs/h3-reference-study/export_native.py" = ["PLR0915"]\n"src/fep_lean/catalogue/latex.py" = ["PLR0915"]\n"src/fep_lean/output/evidence.py" = ["PLR0915"]\n"src/fep_lean/output/release_bundle/_acceptance.py" = ["PLR0915"]\n"src/fep_lean/output/release_bundle/_identity.py" = ["PLR0915"]\n"src/fep_lean/output/reporter.py" = ["PLR0915"]\n"src/fep_lean/verification/_subprocess.py" = ["PLR0915"]\n"src/fep_lean/verification/formalism_audit.py" = ["PLR0915"]\n"tests/test_distribution.py" = ["PLR0915"]\n"tests/test_distribution_supplemental.py" = ["PLR0915"]\n"tests/test_h3_reference_study.py" = ["PLR0915"]\n"tests/test_h3_study_bundle.py" = ["PLR0915"]\n'
    assert live.count(rule) == 1 and live.count(policy) == 1
    predecessor = live.replace(rule, b"", 1).replace(policy, b"", 1)
    restored = _recorded_pyproject_release(_strip_uv_requirement(predecessor))
    assert hashlib.sha256(restored).hexdigest() == (
        "bb9aec5b3afcdb31a0aea57cc220a178bb20824d633e5ac9e5f69fc2c296dc9a"
    )
    return predecessor


def bridge_dev_metadata_predecessor(live: bytes) -> bytes:
    """Reverse only the exact reviewed safe-XML dev dependency addition.

    Release normalization remains the existing enumerated policy. Unknown
    metadata changes survive and fail the unchanged historical profile gate;
    neither archives nor production validators are changed.
    """
    live = function_ratchet_metadata_predecessor(live)
    if b'name = "fep-formal"\n' in live:
        return live
    if sum(live.count(token) for token in _UV_REQUIREMENTS) != 1:
        return live
    normalized = _recorded_pyproject_release(_strip_uv_requirement(live))
    if hashlib.sha256(normalized).hexdigest() != (
        "bb9aec5b3afcdb31a0aea57cc220a178bb20824d633e5ac9e5f69fc2c296dc9a"
    ):
        return live
    addition = b'    "defusedxml>=0.7.1",\n'
    assert live.count(addition) == 1
    predecessor = live.replace(addition, b"", 1)
    restored = _recorded_pyproject_release(_strip_uv_requirement(predecessor))
    assert hashlib.sha256(restored).hexdigest() == _P08_P09_NORMALIZED_METADATA_SHA256
    return predecessor


def bridge_dev_lock_predecessor(live: bytes) -> bytes:
    """Reverse the exact locked safe-XML addition for historical controls only."""
    from tests._support.release_lineage import LATER_RELEASE_VERSIONS

    if hashlib.sha256(live).hexdigest() == _FLOOR_LOCK_SHA256:
        live = _historical_lock_from_archive()
    if live.count(b'[[package]]\nname = "fep-formal"\n') == 1:
        candidate = live.replace(
            b'[[package]]\nname = "fep-formal"\n',
            b'[[package]]\nname = "fep-lean"\n',
            1,
        )
    else:
        candidate = live
    anchor = b'[[package]]\nname = "fep-lean"\nversion = '
    current = anchor + b'"1.6.0"\n'
    tokens = [
        anchor + f'"{version}"\n'.encode()
        for version in ("1.4.0", *LATER_RELEASE_VERSIONS)
    ]
    present = [token for token in tokens if token in candidate]
    if len(present) != 1 or candidate.count(present[0]) != 1:
        return live
    normalized = candidate.replace(present[0], current, 1)
    digest = hashlib.sha256(normalized).hexdigest()
    if digest in _DEPENDENCY_UPGRADE_LOCK_SHA256S:
        restored = _historical_lock_from_archive()
        legacy = b'[[package]]\nname = "fep-formal"\n'
        if restored.count(legacy) == 1:
            restored = restored.replace(legacy, b'[[package]]\nname = "fep-lean"\n', 1)
        frozen = [token for token in tokens if token in restored]
        if len(frozen) != 1 or restored.count(frozen[0]) != 1:
            return live
        normalized = restored.replace(frozen[0], current, 1)
        digest = hashlib.sha256(normalized).hexdigest()
    if digest != "b8c54ac9d66c570bdd3c8e50f10234ac785dc078bcfa5e52c9749161ab82e252":
        return live
    start = normalized.index(b'[[package]]\nname = "defusedxml"\n')
    end = normalized.index(b"[[package]]\n", start + 1)
    package = normalized[start:end]
    dependency = b'    { name = "defusedxml" },\n'
    requirement = b'    { name = "defusedxml", marker = "extra == \'dev\'", specifier = ">=0.7.1" },\n'
    for addition in (package, dependency, requirement):
        assert normalized.count(addition) == 1
        normalized = normalized.replace(addition, b"", 1)
    assert normalized.count(b"revision = 5\n") == 1
    normalized = normalized.replace(b"revision = 5\n", b"revision = 3\n", 1)
    assert (
        hashlib.sha256(normalized).hexdigest()
        == "a63b4f59ad21b2f8376fd6faeea5f94f4266988e58dee86bcad490f887e52b88"
    )
    return normalized.replace(current, present[0], 1)


def _authenticated_metadata_archive(project_root: Path, live: bytes) -> bytes:
    """Authenticate the live metadata profile and raw companion without decoding.

    The combined constructor runs this before manifest restoration so a bad
    metadata input cannot cause any other archived source to be decoded.
    """
    assert sum(live.count(token) for token in _UV_REQUIREMENTS) == 1, (
        "unreviewed uv requirement: pyproject.toml"
    )
    predecessor = bridge_dev_metadata_predecessor(live)
    assert b'name = "fep-formal"\n' not in predecessor, (
        "unreviewed normalized metadata: pyproject.toml"
    )
    normalized = _recorded_pyproject_release(_strip_uv_requirement(predecessor))
    assert hashlib.sha256(normalized).hexdigest() in {
        _RECORDED_METADATA_SHA256,
        _T01_NORMALIZED_METADATA_SHA256,
        _P09_NORMALIZED_METADATA_SHA256,
        _P08_NORMALIZED_METADATA_SHA256,
        _P08_P09_NORMALIZED_METADATA_SHA256,
    }, "unreviewed normalized metadata: pyproject.toml"

    raw = (project_root / HISTORICAL_METADATA_ARCHIVE).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == HISTORICAL_METADATA_ARCHIVE_SHA256, (
        "historical custody metadata archive identity changed"
    )
    return raw


def historical_metadata_bytes(project_root: Path, live: bytes) -> bytes:
    """Restore only the exact authenticated predecessor/T01/P09/P08 unit profiles.

    Live input must retain the pinned uv section and an approved root release
    token. Unknown normalized metadata fails before archive parsing/decoding;
    changed companion bytes fail before parsing/decoding too. Returned bytes
    preserve historical static custody, never current execution or approval.
    """
    raw = _authenticated_metadata_archive(project_root, live)
    payload = json.loads(raw)
    assert set(payload) == {
        "schema_version",
        "kind",
        "source_commit",
        "encoding",
        "evidence_boundary",
        "files",
    }
    assert type(payload["schema_version"]) is int and payload["schema_version"] == 1
    assert payload["kind"] == "historical-h3-custody-metadata-companion"
    assert payload["source_commit"] == "5e1cc9095b5f0590772c739d27558c2c711f9a44"
    assert payload["encoding"] == "zlib+base64"
    assert payload["evidence_boundary"] == (
        "Original public metadata bytes for offline historical custody unit controls. "
        "Only the unchanged release-token owner recovers the recorded historical metadata. "
        "No archived execution, current native acceptance, or renewed scientific approval."
    )
    assert set(payload["files"]) == {"pyproject.toml"}
    entry = payload["files"]["pyproject.toml"]
    assert set(entry) == {"sha256", "size", "data"}
    assert entry["sha256"] == _ARCHIVED_METADATA_SHA256
    assert type(entry["size"]) is int and entry["size"] == 3105
    assert isinstance(entry["data"], str) and len(entry["data"]) == 2100
    compressed = base64.b64decode(entry["data"], validate=True)
    decoder = zlib.decompressobj()
    original = decoder.decompress(compressed, entry["size"] + 1)
    assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
    assert len(original) == entry["size"]
    assert hashlib.sha256(original).hexdigest() == _ARCHIVED_METADATA_SHA256
    recorded = _recorded_pyproject_release(original)
    assert hashlib.sha256(recorded).hexdigest() == _RECORDED_METADATA_SHA256
    # The frozen validator still owns its exact recorded 1.4 -> 1.3 transition.
    from tests._support.h2_r0_custody import RELEASE_METADATA_REPLACEMENTS

    historical_token, recorded_token = (
        token.encode() for token in RELEASE_METADATA_REPLACEMENTS["pyproject.toml"]
    )
    assert hashlib.sha256(
        recorded.replace(recorded_token, historical_token, 1)
    ).hexdigest() == (
        "71af4247c0daccfbec4f8ba7670bc217cda3647f58501c7a58d46d8a4852b9bc"
    )
    return recorded


def historical_custody_sources(project_root: Path) -> dict[str, bytes]:
    """Decode only the two sealed original resources, never execute either.

    Check the archive identity, metadata, expected sizes and recorded source
    digests before decoding; check each decoded digest again before returning
    any bytes. Normal CI does not need old Git objects or network access.
    """
    raw = (project_root / HISTORICAL_CUSTODY_ARCHIVE).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == HISTORICAL_CUSTODY_ARCHIVE_SHA256, (
        "historical custody archive identity changed"
    )
    payload = json.loads(raw)
    assert set(payload) == {
        "schema_version",
        "kind",
        "source_commit",
        "encoding",
        "evidence_boundary",
        "files",
    }
    assert type(payload["schema_version"]) is int and payload["schema_version"] == 1
    assert payload["kind"] == "historical-h3-custody-unit-sources"
    assert payload["source_commit"] == "5e1cc9095b5f0590772c739d27558c2c711f9a44"
    assert payload["encoding"] == "zlib+base64"
    assert payload["evidence_boundary"] == (
        "Original public source bytes for offline historical custody unit controls. "
        "No Lean/test execution, current native acceptance, or renewed scientific approval."
    )
    assert set(payload["files"]) == set(_HISTORICAL_CUSTODY_ORIGINALS)
    sources = {}
    for relative, (digest, size, encoded_size) in _HISTORICAL_CUSTODY_ORIGINALS.items():
        entry = payload["files"][relative]
        assert set(entry) == {"sha256", "size", "data"}
        assert entry["sha256"] == digest, relative
        assert type(entry["size"]) is int and entry["size"] == size, relative
        assert isinstance(entry["data"], str) and len(entry["data"]) == encoded_size
        compressed = base64.b64decode(entry["data"], validate=True)
        decoder = zlib.decompressobj()
        data = decoder.decompress(compressed, size + 1)
        assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
        assert len(data) == size, relative
        assert hashlib.sha256(data).hexdigest() == digest, relative
        sources[relative] = data
    return sources


def historical_custody_validator_bytes(live: bytes) -> bytes:
    """Recover the exact sealed validator for static custody, never execute it."""
    historical_digest = (
        "46c45d3eb5a19c8a6c9814d660ff9e6f8f0ddaeff6b4cd17ff14520fded27b53"
    )
    if hashlib.sha256(live).hexdigest() == historical_digest:
        return live
    assert hashlib.sha256(live).hexdigest() == (
        "253aef1ed90e0ca02583693cbd9de3bc338bd75cf70cf5b747cb4dd57a305b64"
    ), "unreviewed live custody validator: tests/_support/h2_r0_custody.py"
    replacements = (
        (
            'MANIFEST_PATH = "src/fep_formal/formal/manifest.py"\nRECORDED_MANIFEST_PATH = "src/fep_lean/formal/manifest.py"',
            'MANIFEST_PATH = "src/fep_lean/formal/manifest.py"',
        ),
        (
            '# This pair names immutable predecessor-schema keys, not live source paths.\nALLOWED_PRIOR_CHANGES = (\n    "src/fep_lean/formal/manifest.py",\n    READINESS_TEST_PATH,\n)',
            "ALLOWED_PRIOR_CHANGES = (MANIFEST_PATH, READINESS_TEST_PATH)",
        ),
        (
            '_sha256(manifest.encode())\n        == successor["source_sha256"][RECORDED_MANIFEST_PATH]',
            '_sha256(manifest.encode()) == successor["source_sha256"][MANIFEST_PATH]',
        ),
        (
            'path.replace("src/fep_formal/", "src/fep_lean/", 1): _sha256(\n                (project_root / path).read_bytes()\n            )',
            "path: _sha256((project_root / path).read_bytes())",
        ),
    )
    text = live.decode()
    for current, previous in replacements:
        assert text.count(current) == 1
        text = text.replace(current, previous, 1)
    assert text.count("RECORDED_MANIFEST_PATH") == 4
    text = text.replace("RECORDED_MANIFEST_PATH", "MANIFEST_PATH")
    assert text.count("src/fep_formal/") == 2
    historical = text.replace("src/fep_formal/", "src/fep_lean/").encode()
    assert hashlib.sha256(historical).hexdigest() == historical_digest
    return historical


def historical_custody_root(project_root: Path, destination: Path) -> Path:
    """Restore an authentic historical custody control into an empty temp root.

    The unchanged validator must accept all 22 original bound inputs before a
    negative control mutates them. This is historical replay of static custody
    only: archived Lean/test sources are never executed and no native/scientific
    evidence is renewed. Every production file remains read-only.
    """
    from tests._support.custody_fixture_knobs import _logical_source
    from tests._support.h2_r0_custody import (
        H3_ADDENDUM_PATH,
        MANIFEST_PATH,
        PRIOR_PATH,
        SUCCESSOR_PATH,
        VALIDATOR_PATH,
        validate_h2_r0_custody,
    )
    from tests._support.release_lineage import LATER_RELEASE_VERSIONS

    assert destination.is_dir() and not destination.is_symlink()
    assert not any(destination.iterdir()), "historical custody root must be empty"
    assert destination.resolve() != project_root.resolve()
    records = {
        PRIOR_PATH: "06fa2f40cec8cc0174eb4583e1e86436ba6bb081db494ff1e2b5086e196d289a",
        SUCCESSOR_PATH: "6311a998b1a66bb31949e194eb9e36a2e361dfbfb0f0e7d715b3a17e3e396bae",
        H3_ADDENDUM_PATH: "69279a2c2641a81799c272dca277d4c255a46eaa48c94cb86c1072aa0fa936c6",
    }
    prepared = {}
    for relative, digest in records.items():
        data = (project_root / relative).read_bytes()
        assert hashlib.sha256(data).hexdigest() == digest, relative
        prepared[relative] = data
    recorded_sources = json.loads(prepared[H3_ADDENDUM_PATH])["source_sha256"]
    assert set(recorded_sources) == _HISTORICAL_CUSTODY_SOURCE_PATHS
    assert recorded_sources[VALIDATOR_PATH] == (
        "46c45d3eb5a19c8a6c9814d660ff9e6f8f0ddaeff6b4cd17ff14520fded27b53"
    )
    live_metadata = (project_root / "pyproject.toml").read_bytes()
    # Authenticate metadata before either companion can be parsed or decoded.
    _authenticated_metadata_archive(project_root, live_metadata)
    live_manifest = (project_root / MANIFEST_PATH).read_bytes()
    historical_manifest = historical_manifest_bytes(project_root, live_manifest)
    historical_metadata = historical_metadata_bytes(project_root, live_metadata)
    archived = historical_custody_sources(project_root)
    pins = historical_toolchain_files(project_root)
    for relative, digest in recorded_sources.items():
        canonical = relative.replace("src/fep_lean/", "src/fep_formal/", 1).replace(
            "lean/FepSketches/", "src/fep_formal/formal/", 1
        )
        archive_key = canonical.replace("src/fep_formal/", "src/fep_lean/", 1)
        if canonical == MANIFEST_PATH:
            data = historical_manifest
        elif relative == "pyproject.toml":
            data = historical_metadata
        elif archive_key in archived:
            data = archived[archive_key]
        elif relative in pins:
            data = pins[relative]
        else:
            data = _logical_source(project_root, relative).read_bytes()
            if relative == VALIDATOR_PATH:
                data = historical_custody_validator_bytes(data)
            elif relative == "uv.lock":
                data = bridge_dev_lock_predecessor(data)
                anchor = b'[[package]]\nname = "fep-lean"\nversion = '
                tokens = [
                    anchor + f'"{version}"\n'.encode()
                    for version in ("1.4.0", *LATER_RELEASE_VERSIONS)
                ]
                present = [token for token in tokens if token in data]
                assert len(present) == 1 and data.count(present[0]) == 1
                data = data.replace(present[0], anchor + b'"1.4.0"\n', 1)
            elif canonical in _CARRIER_IMPORT_ADDITIONS:
                data = historical_carrier_bytes(canonical, data)
        assert hashlib.sha256(data).hexdigest() == digest, canonical
        prepared[relative] = data
    # Nothing is written until every exact original source and record checks.
    for relative, data in prepared.items():
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        if relative.startswith("src/fep_lean/"):
            canonical_target = destination / relative.replace(
                "src/fep_lean/", "src/fep_formal/", 1
            )
            canonical_target.parent.mkdir(parents=True, exist_ok=True)
            canonical_target.write_bytes(data)
    provenance = {
        "kind": "historical-static-custody-unit-control",
        "source_commit": "5e1cc9095b5f0590772c739d27558c2c711f9a44",
        "archive_sha256": HISTORICAL_CUSTODY_ARCHIVE_SHA256,
        "manifest_archive_sha256": HISTORICAL_MANIFEST_ARCHIVE_SHA256,
        "observed_manifest_sha256": hashlib.sha256(live_manifest).hexdigest(),
        "restored_manifest_sha256": _HISTORICAL_MANIFEST_SHA256,
        "metadata_archive_sha256": HISTORICAL_METADATA_ARCHIVE_SHA256,
        "observed_pyproject_sha256": hashlib.sha256(live_metadata).hexdigest(),
        "restored_pyproject_sha256": _RECORDED_METADATA_SHA256,
        "restored_source_paths": sorted(recorded_sources),
        "current_observed_h3_sources": {
            str(p.relative_to(project_root)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(
                (project_root / "src/fep_lean/formal/compositions").glob(
                    "h3_case_study*.lean"
                )
            )
        },
        "current_native_or_scientific_acceptance": False,
        "archived_source_execution": False,
    }
    marker = destination / "output/historical-custody-unit-control.json"
    marker.parent.mkdir(parents=True, exist_ok=True)
    marker.write_text(json.dumps(provenance, sort_keys=True) + "\n", encoding="utf-8")
    accepted = validate_h2_r0_custody(destination)
    assert accepted["decision"] == "preserve_accepted_R0"
    assert accepted["native_evidence"] == {
        "status": "not_executed",
        "historical_evidence_reused": False,
        "probes": [],
    }
    return destination
