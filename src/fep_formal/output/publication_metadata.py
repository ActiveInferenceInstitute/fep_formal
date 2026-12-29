"""Canonical publication metadata projected from maintained owner files."""

from __future__ import annotations

import os
import re
import struct
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import Any

import yaml

from fep_formal._paths import FepFormalError, project_root_from_manuscript
from fep_formal.output.fsutil import sha256_bytes


class PublicationMetadataError(ValueError, FepFormalError):
    """Raised when publication metadata cannot be consumed unambiguously."""


@dataclass(frozen=True)
class PublicationAuthor:
    """One author identity projected from ``CITATION.cff``."""

    name: str
    affiliation: str
    email: str
    orcid: str

    def manuscript_variables(self) -> dict[str, str]:
        """Return the stable author-information block variables."""
        return {
            "name": self.name,
            "affiliation": self.affiliation,
            "email": self.email,
            "orcid": self.orcid,
        }


@dataclass(frozen=True)
class GraphicalAbstractAsset:
    """Validated canonical graphical-abstract bytes and publication metadata."""

    source_path: str
    render_path: str
    media_type: str
    width_px: int
    height_px: int
    sha256: str
    alt_text: str
    data: bytes

    def manuscript_variables(self) -> dict[str, str | int]:
        """Return stable variables safe to expose to authored front matter."""
        return {
            "source_path": self.source_path,
            "render_path": self.render_path,
            "media_type": self.media_type,
            "width_px": self.width_px,
            "height_px": self.height_px,
            "sha256": self.sha256,
            "alt_text": self.alt_text,
        }


def _mapping(value: Any, *, label: str) -> dict[str, Any]:
    if not isinstance(value, dict):
        raise PublicationMetadataError(f"{label} must be a mapping")
    return value


def _required_text(mapping: dict[str, Any], key: str, *, label: str) -> str:
    value = mapping.get(key)
    if not isinstance(value, str) or not value.strip():
        raise PublicationMetadataError(f"{label} {key} must be a non-empty string")
    return value.strip()


def _required_positive_int(mapping: dict[str, Any], key: str, *, label: str) -> int:
    value = mapping.get(key)
    if isinstance(value, bool) or not isinstance(value, int) or value <= 0:
        raise PublicationMetadataError(f"{label} {key} must be a positive integer")
    return value


def _safe_project_file(project_root: Path, relative: str, *, label: str) -> Path:
    """Resolve one regular in-root file without following symlink components."""
    root = Path(os.path.abspath(project_root))
    posix = PurePosixPath(relative)
    if (
        not relative
        or "\\" in relative
        or posix.is_absolute()
        or posix.as_posix() != relative
        or any(part in {"", ".", ".."} for part in posix.parts)
    ):
        raise PublicationMetadataError(f"unsafe {label} path: {relative}")
    for ancestor in (*reversed(root.parents), root):
        if ancestor.is_symlink():
            raise PublicationMetadataError(
                f"unsafe {label}: project root traverses a symlink: {ancestor}"
            )
    candidate = root
    for index, part in enumerate(posix.parts):
        candidate /= part
        if candidate.is_symlink():
            raise PublicationMetadataError(
                f"unsafe {label}: path traverses a symlink: {relative}"
            )
        if (
            index < len(posix.parts) - 1
            and candidate.exists()
            and not candidate.is_dir()
        ):
            raise PublicationMetadataError(
                f"unsafe {label}: path ancestor is not a directory: {relative}"
            )
    if not candidate.is_file():
        raise PublicationMetadataError(f"required {label} is missing: {relative}")
    if not candidate.resolve().is_relative_to(root):
        raise PublicationMetadataError(f"unsafe {label}: path escapes project root")
    return candidate


def _load_yaml_owner(
    project_root: Path, relative: str, *, label: str
) -> dict[str, Any]:
    path = _safe_project_file(project_root, relative, label=label)
    try:
        return _mapping(
            yaml.safe_load(path.read_text(encoding="utf-8")),
            label=label,
        )
    except (OSError, UnicodeError, yaml.YAMLError) as exc:
        raise PublicationMetadataError(f"cannot read {label}: {exc}") from exc


def load_publication_author(project_root: Path) -> PublicationAuthor:
    """Load the single canonical author identity from ``CITATION.cff``."""
    citation = _load_yaml_owner(project_root, "CITATION.cff", label="CITATION.cff")
    authors = citation.get("authors")
    if not isinstance(authors, list) or len(authors) != 1:
        raise PublicationMetadataError(
            "CITATION.cff must declare exactly one canonical author"
        )
    author = _mapping(authors[0], label="CITATION.cff author")
    preferred = _mapping(
        citation.get("preferred-citation"), label="CITATION.cff preferred-citation"
    )
    preferred_authors = preferred.get("authors")
    if (
        not isinstance(preferred_authors, list)
        or len(preferred_authors) != 1
        or preferred_authors[0] is not author
    ):
        raise PublicationMetadataError(
            "CITATION.cff preferred-citation authors must reuse the canonical authors"
        )
    return PublicationAuthor(
        name=(
            f"{_required_text(author, 'given-names', label='CITATION.cff author')} "
            f"{_required_text(author, 'family-names', label='CITATION.cff author')}"
        ),
        affiliation=_required_text(author, "affiliation", label="CITATION.cff author"),
        email=_required_text(author, "email", label="CITATION.cff author"),
        orcid=_required_text(author, "orcid", label="CITATION.cff author"),
    )


def _cover_orcid_identifier(canonical_url: str) -> str:
    """Validate a canonical ORCID URL and return the template's bare identifier."""
    match = re.fullmatch(
        r"https://orcid\.org/([0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9X])",
        canonical_url,
    )
    if match is None:
        raise PublicationMetadataError(
            "CITATION.cff author orcid must be a canonical https://orcid.org/ URL"
        )
    identifier = match.group(1)
    digits = identifier.replace("-", "")
    total = 0
    for digit in digits[:-1]:
        total = (total + int(digit)) * 2
    checksum = (12 - total % 11) % 11
    if digits[-1] != ("X" if checksum == 10 else str(checksum)):
        raise PublicationMetadataError(
            "CITATION.cff author orcid has an invalid checksum"
        )
    return identifier


# The one final edition this source may render: its version and the DOI reserved
# for it under the scholarly concept. A later edition needs its own reviewed pair.
FINAL_MANUSCRIPT_VERSION = "2.2.0"
FINAL_MANUSCRIPT_DOI = "10.5281/zenodo.25614386"


def manuscript_edition_errors(config: dict[str, Any], version: str) -> tuple[str, ...]:
    """Check the declared edition before projecting or bundling it.

    A preview carries no identifier and names its planned version in the
    subtitle. The final edition carries exactly the DOI reserved for that
    version. The template prints ``publication.doi`` as a link, so no other
    DOI or status field may accompany it. A citation to the previous edition
    belongs only in the CFF reference.
    """
    publication = config.get("publication")
    paper = config.get("paper")
    status, doi = (
        (publication.get("status"), publication.get("doi"))
        if isinstance(publication, dict)
        else (None, None)
    )
    subtitle = paper.get("subtitle") if isinstance(paper, dict) else None
    blocks = [
        block
        for block in (config, publication, paper, config.get("metadata"))
        if isinstance(block, dict)
    ]
    errors = []
    if status == "final":
        if version != FINAL_MANUSCRIPT_VERSION:
            errors.append(
                f"the final manuscript edition must be {FINAL_MANUSCRIPT_VERSION}"
            )
        if doi != FINAL_MANUSCRIPT_DOI:
            errors.append(
                f"the final manuscript edition DOI must be {FINAL_MANUSCRIPT_DOI}"
            )
        if any(
            {"doi_status", "reserved_doi"} & block.keys()
            or (block is not publication and "doi" in block)
            for block in blocks
        ):
            errors.append("the final manuscript edition must declare one DOI field")
        if (
            not isinstance(subtitle, str)
            or not subtitle.strip()
            or re.search(r"\bpreview\b", subtitle, re.IGNORECASE)
        ):
            errors.append("the final manuscript subtitle must not be a preview label")
        return tuple(errors)
    if status != "preview":
        errors.append("manuscript publication status must be preview or final")
    if any({"doi", "doi_status", "reserved_doi"} & block.keys() for block in blocks):
        errors.append("the manuscript preview must omit DOI and reservation fields")
    prefix = f"Preview {version} — "
    if not isinstance(subtitle, str) or not subtitle.startswith(prefix):
        errors.append(f"manuscript preview subtitle must start with {prefix!r}")
    return tuple(errors)


def _edition_statement(config: dict[str, Any]) -> str:
    """Derive front matter from the same edition policy as the title page."""
    paper = _mapping(config.get("paper"), label="manuscript cover paper")
    version = _required_text(paper, "version", label="manuscript edition")
    if not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version):
        raise PublicationMetadataError("manuscript edition requires an X.Y.Z version")
    if errors := manuscript_edition_errors(config, version):
        raise PublicationMetadataError("; ".join(errors))
    publication = config["publication"]
    if publication["status"] == "preview":
        return f"This manuscript is a preview of version {version}."
    doi = publication["doi"]
    return (
        f"This is the final {version} edition of the manuscript, "
        f"identified by DOI [{doi}](https://doi.org/{doi})."
    )


def load_manuscript_edition(project_root: Path) -> str:
    """Return the validated edition statement for the manuscript variables."""
    config = _load_yaml_owner(
        project_root, "docs/manuscript/config.yaml", label="docs/manuscript/config.yaml"
    )
    return _edition_statement(config)


def _cover_config(config_bytes: bytes) -> dict[str, Any]:
    try:
        return _mapping(
            yaml.safe_load(config_bytes.decode("utf-8")),
            label="manuscript cover config",
        )
    except (UnicodeError, yaml.YAMLError) as exc:
        raise PublicationMetadataError("invalid manuscript cover config") from exc


def _cover_edition(config_bytes: bytes) -> str:
    """Validate the edition of the exact cover staged for publication."""
    return _edition_statement(_cover_config(config_bytes))


def project_cover_author(config_bytes: bytes, project_root: Path) -> bytes:
    """Project the canonical CFF author into the template's cover metadata.

    The authored config remains unchanged and must not own a second author
    record. The pinned template preserves this explicitly marked generated
    config instead of replacing it with the authored config during rendering.
    Only this projection uses the bare ORCID identifier: the template supplies
    the URL prefix, while CFF and manuscript variables retain the canonical URL.
    """
    config = _cover_config(config_bytes)
    if "authors" in config or "author" in config:
        raise PublicationMetadataError(
            "manuscript cover config must not duplicate the CITATION.cff author"
        )
    paper = _mapping(config.get("paper"), label="manuscript cover paper")
    # Also support author-only projections without a versioned publication.
    if "version" in paper or "publication" in config:
        _edition_statement(config)
    author = load_publication_author(project_root)
    cover_author = author.manuscript_variables()
    cover_author["orcid"] = _cover_orcid_identifier(author.orcid)
    projection = yaml.safe_dump(
        {"authors": [cover_author]},
        sort_keys=False,
        allow_unicode=True,
    ).encode("utf-8")
    return (
        config_bytes
        + (b"" if config_bytes.endswith(b"\n") else b"\n")
        + b"\n# Project-resolved config: author projected from CITATION.cff\n"
        + projection
    )


def load_repository_url(project_root: Path) -> str:
    """Return the canonical repository URL declared by ``CITATION.cff``.

    Four manuscript hyperlinks previously pointed at ``../docs/...`` and
    ``../src/...``. Those resolve relative to the PDF's own directory, which is
    ``output/pdf/``, so every one of them was dead in the published artifact --
    including the coverage report the manuscript designates as the owner of the
    incidence table. Anchoring them to this URL plus the render's exact commit
    makes them resolvable from anywhere and pinned to the tree they describe.
    """

    citation = _load_yaml_owner(project_root, "CITATION.cff", label="CITATION.cff")
    url = _required_text(citation, "repository-code", label="CITATION.cff")
    if not url.startswith("https://"):
        raise PublicationMetadataError(
            "CITATION.cff repository-code must be an https URL"
        )
    return url.rstrip("/")


def load_graphical_abstract(project_root: Path) -> GraphicalAbstractAsset:
    """Load and validate the configured graphical-abstract cover asset."""
    config = _load_yaml_owner(
        project_root, "docs/manuscript/config.yaml", label="docs/manuscript/config.yaml"
    )
    publication = _mapping(
        config.get("publication"), label="manuscript publication metadata"
    )
    graphical_abstract = _mapping(
        publication.get("graphical_abstract"),
        label="manuscript graphical abstract metadata",
    )
    source_path = _required_text(
        graphical_abstract,
        "path",
        label="manuscript graphical abstract metadata",
    )
    media_type = _required_text(
        graphical_abstract,
        "media_type",
        label="manuscript graphical abstract metadata",
    )
    if media_type != "image/png" or not source_path.endswith(".png"):
        raise PublicationMetadataError(
            "manuscript graphical abstract must be an image/png .png file"
        )
    width_px = _required_positive_int(
        graphical_abstract,
        "width_px",
        label="manuscript graphical abstract metadata",
    )
    height_px = _required_positive_int(
        graphical_abstract,
        "height_px",
        label="manuscript graphical abstract metadata",
    )
    expected_sha256 = _required_text(
        graphical_abstract,
        "sha256",
        label="manuscript graphical abstract metadata",
    )
    if re.fullmatch(r"[0-9a-f]{64}", expected_sha256) is None:
        raise PublicationMetadataError(
            "manuscript graphical abstract sha256 must be 64 lowercase hex characters"
        )
    alt_text = _required_text(
        graphical_abstract,
        "alt_text",
        label="manuscript graphical abstract metadata",
    )
    path = _safe_project_file(
        project_root, source_path, label="graphical abstract asset"
    )
    data = path.read_bytes()
    actual_sha256 = sha256_bytes(data)
    if actual_sha256 != expected_sha256:
        raise PublicationMetadataError(
            "graphical abstract sha256 does not match docs/manuscript/config.yaml"
        )
    if (
        len(data) < 33
        or data[:8] != b"\x89PNG\r\n\x1a\n"
        or data[8:16] != b"\x00\x00\x00\rIHDR"
    ):
        raise PublicationMetadataError("graphical abstract is not a canonical PNG")
    actual_width, actual_height = struct.unpack(">II", data[16:24])
    if (actual_width, actual_height) != (width_px, height_px):
        raise PublicationMetadataError(
            "graphical abstract dimensions do not match docs/manuscript/config.yaml: "
            f"expected {width_px}x{height_px}, found {actual_width}x{actual_height}"
        )
    if data[24:29] != bytes((8, 2, 0, 0, 0)):
        raise PublicationMetadataError(
            "graphical abstract must be 8-bit non-interlaced RGB PNG"
        )
    return GraphicalAbstractAsset(
        source_path=source_path,
        render_path=f"assets/{PurePosixPath(source_path).name}",
        media_type=media_type,
        width_px=width_px,
        height_px=height_px,
        sha256=actual_sha256,
        alt_text=alt_text,
        data=data,
    )


PDF_KEYWORD_SEPARATOR = "; "
_HYPERSETUP_FIELD_RE = re.compile(
    r"^\s*(?P<field>pdfsubject|pdfkeywords)=\{(?P<value>[^{}]*)\}",
    re.MULTILINE,
)


def pdf_metadata_fields(project_root: Path) -> dict[str, str]:
    """Return the PDF ``/Info`` strings ``docs/manuscript/config.yaml`` declares.

    ``paper.subtitle`` and ``keywords`` are authored in ``config.yaml``, but the
    combined PDF's ``\\hypersetup`` is generated by pandoc, which carries only
    title, author and language. The two strings therefore have to be written
    into ``docs/manuscript/preamble.md`` by hand -- the renderer copies that file
    verbatim and never substitutes ``{{placeholders}}`` in it. This function is
    the single definition of what those hand-written strings must say.
    """
    config = _load_yaml_owner(
        project_root, "docs/manuscript/config.yaml", label="docs/manuscript/config.yaml"
    )
    paper = _mapping(config.get("paper"), label="docs/manuscript/config.yaml paper")
    subtitle = _required_text(
        paper, "subtitle", label="docs/manuscript/config.yaml paper"
    )
    raw_keywords = config.get("keywords")
    if not isinstance(raw_keywords, list) or not raw_keywords:
        raise PublicationMetadataError(
            "docs/manuscript/config.yaml keywords must be a non-empty list"
        )
    keywords: list[str] = []
    for entry in raw_keywords:
        if not isinstance(entry, str) or not entry.strip():
            raise PublicationMetadataError(
                "docs/manuscript/config.yaml keywords must all be non-empty strings"
            )
        keyword = entry.strip()
        if any(character in keyword for character in "{}") or ";" in keyword:
            raise PublicationMetadataError(
                f"docs/manuscript/config.yaml keyword is not LaTeX-safe: {keyword}"
            )
        keywords.append(keyword)
    return {
        "pdfsubject": subtitle,
        "pdfkeywords": PDF_KEYWORD_SEPARATOR.join(keywords),
    }


def pdf_metadata_drift(project_root: Path) -> tuple[str, ...]:
    """Return one message per PDF metadata string that no longer matches config.

    A published PDF that silently drops or misstates its own subject and keyword
    list is not reproducible from its declared metadata, and the copy in the
    preamble cannot be checked by the placeholder gate. Returning the drift lets
    the render entry point fail closed before the PDF is built.
    """
    expected = pdf_metadata_fields(project_root)
    preamble = _safe_project_file(
        project_root, "docs/manuscript/preamble.md", label="docs/manuscript/preamble.md"
    )
    try:
        text = preamble.read_text(encoding="utf-8")
    except (OSError, UnicodeError) as exc:
        raise PublicationMetadataError(
            f"cannot read docs/manuscript/preamble.md: {exc}"
        ) from exc
    found = {
        match.group("field"): match.group("value").strip()
        for match in _HYPERSETUP_FIELD_RE.finditer(text)
    }
    drift: list[str] = []
    for field, wanted in expected.items():
        actual = found.get(field)
        if actual is None:
            drift.append(
                f"docs/manuscript/preamble.md declares no \\hypersetup {field}; "
                f"docs/manuscript/config.yaml requires: {wanted}"
            )
        elif actual != wanted:
            drift.append(
                f"docs/manuscript/preamble.md {field} does not match "
                f"docs/manuscript/config.yaml\n  preamble: {actual}\n  config:   {wanted}"
            )
    return tuple(drift)


def publication_cover_defects(manuscript_dir: Path, pdf_dir: Path) -> tuple[str, ...]:
    """Validate the canonical config projection and pinned-template cover evidence.

    This deliberately accepts only the custom paper-cover layout used by this
    publication (template 5b3c0f4). Body author information, comments and a bare
    author declaration cannot substitute for the visible title-page block.
    This checks TeX evidence, not PDF pixels or arbitrary TeX execution semantics.
    """
    root = project_root_from_manuscript(manuscript_dir)
    try:
        source = (manuscript_dir / "config.yaml").read_bytes()
        expected = project_cover_author(source, root)
        projected = (root / "output/manuscript/config.yaml").read_bytes()
        if projected != expected:
            return ("publication cover config is not the exact canonical projection",)
        config = yaml.safe_load(expected)
        paper = _mapping(config.get("paper"), label="publication paper")
        title = _required_text(paper, "title", label="publication paper")
        subtitle = _required_text(paper, "subtitle", label="publication paper")
        publication = config.get("publication")
        cover_doi = publication.get("doi") if isinstance(publication, dict) else None
        author = load_publication_author(root)
        orcid_identifier = _cover_orcid_identifier(author.orcid)
        tex = (pdf_dir / "_combined_manuscript.tex").read_text(encoding="utf-8")
    except (OSError, UnicodeError, ValueError, yaml.YAMLError) as exc:
        return (f"publication cover evidence missing or invalid: {exc}",)

    # Match the pinned template's character-wise text and hyperref escaping;
    # do not unescape TeX into text (that would discard structural evidence).
    replacements = dict(
        zip(
            "\\&%$#_{}~^",
            (
                r"\textbackslash{}",
                r"\&",
                r"\%",
                r"\$",
                r"\#",
                r"\_",
                r"\{",
                r"\}",
                r"\textasciitilde{}",
                r"\textasciicircum{}",
            ),
            strict=True,
        )
    )

    def escaped(value: str) -> str:
        return "".join(replacements.get(char, char) for char in value)

    expected_opening = "\n".join(
        [
            r"\begin{titlepage}",
            r"\centering",
            r"\vspace*{0.55cm}",
            r"{\Huge\sffamily\bfseries " + escaped(title) + r"\par}",
            r"\vspace{0.4em}",
            r"{\Large\sffamily " + escaped(subtitle) + r"\par}",
            r"\vspace{0.75em}",
            r"{\large\sffamily\bfseries " + escaped(author.name) + r"\par}",
            r"{\small\sffamily " + escaped(author.affiliation) + r"\par}",
            r"{\small\sffamily\texttt{" + escaped(author.email) + r"}\par}",
            r"{\small\sffamily\href{https://orcid.org/"
            + orcid_identifier
            + r"}{ORCID: "
            + orcid_identifier
            + r"}\par}",
            r"\vspace{0.08em}",
        ]
    )
    # Remove only actual TeX comments, respecting escaped percent characters.
    tex = re.sub(r"(?<!\\)((?:\\\\)*)%[^\n]*", r"\1", tex)
    parts = tex.split(r"\begin{document}")
    if len(parts) != 2:
        return ("publication cover requires one document environment",)
    preamble, body = parts
    declarations = re.findall(r"^\\author\{.*$", preamble, re.MULTILINE)
    if not declarations or any(
        value != r"\author{" + escaped(author.name) + "}" for value in declarations
    ):
        return ("publication cover author declaration differs from CITATION.cff",)
    covers = re.findall(r"\\begin\{titlepage\}.*?\\end\{titlepage\}", body, re.DOTALL)
    if len(covers) != 1 or not covers[0].startswith(expected_opening + "\n"):
        return (
            "publication titlepage does not contain the canonical cover projection",
        )
    # Inspect the rest of the visible cover too. The template puts its DOI
    # below the verified ORCID block, outside the opening matched above.
    # The final edition shows its reserved DOI there, once; a preview shows none.
    cover = covers[0]
    if cover_doi is not None:
        line = (
            r"{\small\sffamily DOI: \href{https://doi.org/"
            + cover_doi
            + "}{"
            + cover_doi
            + r"}\par}"
        )
        if not cover.startswith(expected_opening + "\n" + line + "\n"):
            return ("the final manuscript titlepage must display its reserved DOI",)
        cover = cover.replace(line, "", 1)
    if re.search(r"\bDOI\s*:|doi\.org/|\b10\.\d{4,9}/", cover, re.IGNORECASE):
        return ("the manuscript titlepage displays an unexpected DOI",)
    # A matching block inside a comment/verbatim/body section is not a cover.
    if body[: body.index(covers[0])].strip():
        return ("publication titlepage is not the document opening",)
    return ()
