"""Reject unsafe or inconsistent cover inputs through the public metadata API."""

from __future__ import annotations

import hashlib
from pathlib import Path
from typing import Any

import pytest
import yaml
from PIL import Image

from fep_formal.output.publication_metadata import (
    FINAL_MANUSCRIPT_DOI,
    FINAL_MANUSCRIPT_VERSION,
    PublicationMetadataError,
    load_graphical_abstract,
    load_manuscript_edition,
    load_repository_url,
    project_cover_author,
)


def _asset_project(root: Path) -> tuple[dict[str, object], bytes]:
    (root / "docs" / "manuscript").mkdir(parents=True)
    image = root / "cover.png"
    Image.new("RGB", (2, 2), (10, 20, 30)).save(image)
    data = image.read_bytes()
    metadata: dict[str, object] = {
        "path": "cover.png",
        "media_type": "image/png",
        "width_px": 2,
        "height_px": 2,
        "sha256": hashlib.sha256(data).hexdigest(),
        "alt_text": "A small valid cover fixture.",
    }
    _write_asset_metadata(root, metadata)
    return metadata, data


def _write_asset_metadata(root: Path, value: object) -> None:
    (root / "docs/manuscript/config.yaml").write_text(
        yaml.safe_dump({"publication": {"graphical_abstract": value}}), encoding="utf-8"
    )


def test_cover_asset_valid_bytes_and_public_projection(tmp_path: Path) -> None:
    metadata, data = _asset_project(tmp_path)
    asset = load_graphical_abstract(tmp_path)
    assert asset.data == data
    assert asset.manuscript_variables() == {
        "source_path": "cover.png",
        "render_path": "assets/cover.png",
        **{key: value for key, value in metadata.items() if key != "path"},
    }


@pytest.mark.parametrize(
    ("field", "value", "reason"),
    [
        ("path", "../cover.png", "unsafe graphical abstract asset path"),
        ("path", "assets//cover.png", "unsafe graphical abstract asset path"),
        ("path", "absent.png", "required graphical abstract asset is missing"),
        ("media_type", "image/jpeg", "must be an image/png"),
        ("sha256", "not-a-digest", "64 lowercase hex"),
        ("sha256", "0" * 64, "sha256 does not match"),
        ("width_px", 3, "dimensions do not match"),
        ("height_px", True, "positive integer"),
        ("alt_text", "  ", "non-empty string"),
    ],
)
def test_cover_asset_rejects_invalid_metadata(
    tmp_path: Path, field: str, value: object, reason: str
) -> None:
    metadata, before = _asset_project(tmp_path)
    metadata[field] = value
    _write_asset_metadata(tmp_path, metadata)
    with pytest.raises(PublicationMetadataError, match=reason):
        load_graphical_abstract(tmp_path)
    assert (tmp_path / "cover.png").read_bytes() == before


@pytest.mark.parametrize("kind", ("symlink", "file_parent", "root_symlink"))
def test_cover_asset_rejects_filesystem_aliases(tmp_path: Path, kind: str) -> None:
    project = tmp_path / "project"
    project.mkdir()
    metadata, before = _asset_project(project)
    if kind == "symlink":
        (project / "alias.png").symlink_to(project / "cover.png")
        metadata["path"] = "alias.png"
        reason = "traverses a symlink"
    elif kind == "file_parent":
        (project / "blocker").write_text("ordinary file")
        metadata["path"] = "blocker/cover.png"
        reason = "ancestor is not a directory"
    else:
        alias = tmp_path / "alias"
        alias.symlink_to(project, target_is_directory=True)
        project = alias
        reason = "project root traverses a symlink"
    _write_asset_metadata(project, metadata)
    with pytest.raises(PublicationMetadataError, match=reason):
        load_graphical_abstract(project)
    assert (project / "cover.png").read_bytes() == before


@pytest.mark.parametrize("kind", ("bad_header", "rgba"))
def test_cover_asset_rejects_invalid_png_after_digest_match(
    tmp_path: Path, kind: str
) -> None:
    metadata, data = _asset_project(tmp_path)
    if kind == "bad_header":
        data = b"not a PNG even though the digest matches"
        reason = "not a canonical PNG"
    else:
        Image.new("RGBA", (2, 2), (10, 20, 30, 255)).save(tmp_path / "cover.png")
        data = (tmp_path / "cover.png").read_bytes()
        reason = "8-bit non-interlaced RGB PNG"
    (tmp_path / "cover.png").write_bytes(data)
    metadata["sha256"] = hashlib.sha256(data).hexdigest()
    _write_asset_metadata(tmp_path, metadata)
    with pytest.raises(PublicationMetadataError, match=reason):
        load_graphical_abstract(tmp_path)


@pytest.mark.parametrize("payload", (b"[unterminated", b"\xff"))
def test_repository_owner_rejects_unreadable_yaml(
    tmp_path: Path, payload: bytes
) -> None:
    (tmp_path / "CITATION.cff").write_bytes(payload)
    with pytest.raises(PublicationMetadataError, match="cannot read CITATION.cff"):
        load_repository_url(tmp_path)


def test_repository_owner_rejects_insecure_url_and_nonmapping(tmp_path: Path) -> None:
    owner = tmp_path / "CITATION.cff"
    owner.write_text("repository-code: http://example.invalid/repo\n")
    with pytest.raises(PublicationMetadataError, match="must be an https URL"):
        load_repository_url(tmp_path)
    owner.write_text("- not a mapping\n")
    with pytest.raises(PublicationMetadataError, match="must be a mapping"):
        load_repository_url(tmp_path)


@pytest.mark.parametrize("payload", (b"[unterminated", b"\xff"))
def test_cover_projection_rejects_invalid_yaml_before_owner_lookup(
    tmp_path: Path, payload: bytes
) -> None:
    with pytest.raises(
        PublicationMetadataError, match="invalid manuscript cover config"
    ):
        project_cover_author(payload, tmp_path)


def _live_config() -> tuple[Path, dict[str, Any]]:
    root = Path(__file__).resolve().parents[1]
    config = yaml.safe_load((root / "docs/manuscript/config.yaml").read_bytes())
    return root, config


def _preview_config() -> tuple[Path, dict[str, Any]]:
    root, config = _live_config()
    config["publication"]["status"] = "preview"
    config["publication"].pop("doi", None)
    paper = config["paper"]
    prefix = f"Preview {paper['version']} — "
    if not paper["subtitle"].startswith(prefix):
        paper["subtitle"] = prefix + paper["subtitle"]
    return root, config


def _final_config() -> tuple[Path, dict[str, Any]]:
    root, config = _live_config()
    config["publication"]["status"] = "final"
    config["publication"]["doi"] = FINAL_MANUSCRIPT_DOI
    config["publication"].pop("doi_status", None)
    config["publication"].pop("reserved_doi", None)
    paper = config["paper"]
    paper["version"] = FINAL_MANUSCRIPT_VERSION
    paper["date"] = "2026-12-01"
    if paper["subtitle"].startswith("Preview "):
        paper["subtitle"] = paper["subtitle"].split(" — ", 1)[1]
    return root, config


def test_edition_statement_follows_validated_preview_and_final_metadata(
    tmp_path: Path,
) -> None:
    source = tmp_path / "docs/manuscript/config.yaml"
    source.parent.mkdir(parents=True)
    preview = {
        "paper": {"version": "9.8.7", "subtitle": "Preview 9.8.7 — Example"},
        "publication": {"status": "preview"},
    }
    source.write_text(yaml.safe_dump(preview))
    statement = load_manuscript_edition(tmp_path)
    assert "preview" in statement and "9.8.7" in statement
    assert "doi" not in statement.lower() and "10.5281/" not in statement
    preview["publication"]["doi"] = FINAL_MANUSCRIPT_DOI
    source.write_text(yaml.safe_dump(preview))
    with pytest.raises(PublicationMetadataError, match="preview"):
        load_manuscript_edition(tmp_path)

    final = {
        "paper": {"version": FINAL_MANUSCRIPT_VERSION, "subtitle": "Example"},
        "publication": {"status": "final", "doi": FINAL_MANUSCRIPT_DOI},
    }
    source.write_text(yaml.safe_dump(final))
    statement = load_manuscript_edition(tmp_path)
    assert f"final {FINAL_MANUSCRIPT_VERSION}" in statement
    assert (
        f"[{FINAL_MANUSCRIPT_DOI}](https://doi.org/{FINAL_MANUSCRIPT_DOI})" in statement
    )
    for block, field, bad in [
        ("paper", "version", "9.8.7"),
        ("publication", "doi", "10.5281/zenodo.19699233"),
    ]:
        source.write_text(
            yaml.safe_dump({**final, block: {**final[block], field: bad}})
        )
        with pytest.raises(PublicationMetadataError, match="final manuscript"):
            load_manuscript_edition(tmp_path)


def test_final_edition_matches_its_verified_archive() -> None:
    """The final edition, its archive and the preferred citation share one DOI."""
    import json

    root = Path(__file__).resolve().parents[1]
    archive = json.loads((root / "docs/fep_2_2_0_manuscript_archive.json").read_bytes())
    citation = yaml.safe_load((root / "CITATION.cff").read_bytes())
    _, final_config = _final_config()
    source = yaml.safe_dump(final_config).encode()
    config = yaml.safe_load(project_cover_author(source, root))
    paper = config["paper"]
    assert archive["doi_resolution_verified"]
    assert archive["anonymous_downloads_match_accepted_payload"]
    assert archive["version"] == FINAL_MANUSCRIPT_VERSION
    assert archive["doi"] == FINAL_MANUSCRIPT_DOI
    assert paper["version"] == FINAL_MANUSCRIPT_VERSION
    preferred = citation["preferred-citation"]
    assert preferred["version"] == archive["version"]
    assert preferred["doi"] == archive["doi"]
    assert preferred["url"] == f"https://doi.org/{archive['doi']}"
    assert preferred["version"] == archive["version"]
    assert citation["doi"] == "10.5281/zenodo.23196891"
    assert config["publication"]["status"] == "final"
    assert config["publication"]["doi"] == FINAL_MANUSCRIPT_DOI
    assert FINAL_MANUSCRIPT_DOI == "10.5281/zenodo.25614386"
    assert "Preview" not in paper["subtitle"]
    for identifier in (
        "10.5281/zenodo.23607007",
        archive["scholarly_concept_doi"],
        archive["software_source_doi"],
        citation["doi"],
    ):
        assert identifier not in str(config)


@pytest.mark.parametrize(
    ("block", "field", "value"),
    [
        ("publication", "doi", None),
        ("publication", "doi", "10.5281/zenodo.23607007"),
        ("publication", "doi", "10.5281/zenodo.19699233"),
        ("publication", "doi", "10.5281/zenodo.25609060"),
        ("publication", "doi_status", "reserved"),
        ("publication", "reserved_doi", "10.5281/zenodo.25614386"),
        ("publication", "status", "published"),
        ("publication", "status", None),
        ("paper", "doi", "10.5281/zenodo.25614386"),
        ("paper", "version", "2.4.0"),
        ("paper", "subtitle", "Preview 2.2.0 — Still a preview"),
        ("paper", "subtitle", " "),
    ],
)
def test_final_edition_rejects_another_identity(
    block: str, field: str, value: str | None
) -> None:
    root, config = _final_config()
    config[block][field] = value
    with pytest.raises(PublicationMetadataError, match="manuscript"):
        project_cover_author(yaml.safe_dump(config).encode(), root)


@pytest.mark.parametrize(
    ("field", "value"),
    [
        ("doi", "10.5281/zenodo.23607007"),
        ("doi", "10.5281/zenodo.25614386"),
        ("doi", "10.5281/zenodo.23196891"),
        ("doi_status", "10.5281/zenodo.23607007"),
        ("reserved_doi", "10.5281/zenodo.99999999"),
        ("status", "published"),
        ("status", None),
    ],
)
def test_preview_rejects_a_supplied_identifier_or_wrong_status(
    field: str, value: str | None
) -> None:
    root, config = _preview_config()
    project_cover_author(yaml.safe_dump(config).encode(), root)
    config["publication"][field] = value
    with pytest.raises(PublicationMetadataError, match="preview"):
        project_cover_author(yaml.safe_dump(config).encode(), root)


@pytest.mark.parametrize(
    "subtitle", ["AI-Driven Theorem Sketching", "Preview 2.1.0 — Old edition"]
)
def test_versioned_cover_requires_matching_preview_label(subtitle: str) -> None:
    root, config = _preview_config()
    config["paper"]["subtitle"] = subtitle
    with pytest.raises(PublicationMetadataError, match="preview subtitle"):
        project_cover_author(yaml.safe_dump(config).encode(), root)
