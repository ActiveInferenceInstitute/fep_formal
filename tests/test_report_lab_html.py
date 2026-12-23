"""Offline and Node-tooling contracts for the finite report lab HTML."""

from __future__ import annotations

import re
import shutil
import subprocess
from html.parser import HTMLParser
from pathlib import Path

import pytest

PROJECT_ROOT = Path(__file__).resolve().parent.parent
FOUNDATIONS = PROJECT_ROOT / "specs" / "mathematical-foundations"
REPORT_LAB = FOUNDATIONS / "report-lab.html"
REPORT_LAB_BUILD = FOUNDATIONS / "report-lab" / "build.mjs"
REPORT_LAB_TEST = FOUNDATIONS / "report-lab" / "test.mjs"
REPO_BLOB = "https://github.com/ActiveInferenceInstitute/fep_formal/blob/main/"
GUIDE_URL = REPO_BLOB + "specs/mathematical-foundations/README.md"
EXPECTED_LEAN_LINKS = (
    ("SafeReport", "specs/mathematical-foundations/SafeReport.lean"),
    ("CapacityReport", "specs/mathematical-foundations/CapacityReport.lean"),
    ("MixtureReport", "specs/mathematical-foundations/MixtureReport.lean"),
    ("RadiusReport", "specs/mathematical-foundations/RadiusReport.lean"),
    ("SafeMarginalReport", "specs/mathematical-foundations/SafeMarginalReport.lean"),
    (
        "SafeAsymmetricReport",
        "specs/mathematical-foundations/SafeAsymmetricReport.lean",
    ),
)
_EXTERNAL_URL = re.compile(r"https?://[^\s\"'<>)]+")
_FORBIDDEN_SCRIPT_LOAD = re.compile(
    r"\bfetch\s*\(|XMLHttpRequest|WebSocket|EventSource|sendBeacon"
)


class _ReportLabParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.tags: list[tuple[str, dict[str, str | None]]] = []
        self.anchors: list[tuple[str, str]] = []
        self._anchor_href: str | None = None
        self._anchor_text: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attributes = dict(attrs)
        self.tags.append((tag, attributes))
        if tag == "a":
            self._anchor_href = attributes.get("href")
            self._anchor_text = []

    def handle_data(self, data: str) -> None:
        if self._anchor_href is not None:
            self._anchor_text.append(data)

    def handle_endtag(self, tag: str) -> None:
        if tag == "a" and self._anchor_href is not None:
            self.anchors.append((self._anchor_href, "".join(self._anchor_text).strip()))
            self._anchor_href = None
            self._anchor_text = []


def test_report_lab_html_is_offline_self_contained() -> None:
    html = REPORT_LAB.read_text(encoding="utf-8")
    parser = _ReportLabParser()
    parser.feed(html)
    parser.close()

    resource_tags = {
        "link",
        "img",
        "iframe",
        "object",
        "embed",
        "video",
        "audio",
        "source",
        "track",
    }
    loading_attributes = {"src", "srcset", "poster", "data", "http-equiv"}
    for tag, attributes in parser.tags:
        assert tag not in resource_tags, f"resource-loading tag present: {tag}"
        assert not loading_attributes & attributes.keys(), (
            f"resource-loading attributes on {tag}: {attributes}"
        )

    script_bodies = re.findall(
        r"<script\b([^>]*)>(.*?)</script>",
        html,
        flags=re.DOTALL | re.IGNORECASE,
    )
    assert script_bodies, "report lab must carry its inline module script"
    for attributes, body in script_bodies:
        assert "src=" not in attributes
        assert "http://" not in body and "https://" not in body
        assert not _FORBIDDEN_SCRIPT_LOAD.search(body)

    style_bodies = re.findall(
        r"<style\b[^>]*>(.*?)</style>", html, flags=re.DOTALL | re.IGNORECASE
    )
    assert style_bodies, "report lab must carry its inline stylesheet"
    for body in style_bodies:
        assert "@import" not in body
        assert "http://" not in body and "https://" not in body
        assert not re.search(r"url\(\s*['\"]?(?:https?:)?//", body)

    expected_urls = {GUIDE_URL, *(REPO_BLOB + path for _, path in EXPECTED_LEAN_LINKS)}
    seen_urls = {url.split("#", 1)[0] for url in _EXTERNAL_URL.findall(html)}
    assert seen_urls == expected_urls, "unexpected external URL in report lab"

    allowed_anchors = {GUIDE_URL, *expected_urls}
    for href, _text in parser.anchors:
        assert href.startswith("#") or href.split("#", 1)[0] in allowed_anchors, (
            f"unexpected external anchor: {href}"
        )


def test_report_lab_html_links_expected_lean_sources() -> None:
    html = REPORT_LAB.read_text(encoding="utf-8")
    parser = _ReportLabParser()
    parser.feed(html)
    parser.close()
    anchors = {href: text for href, text in parser.anchors}
    for name, relative in EXPECTED_LEAN_LINKS:
        assert (PROJECT_ROOT / relative).is_file()
        expected_url = REPO_BLOB + relative
        matching = [
            (href, text)
            for href, text in anchors.items()
            if href.split("#", 1)[0] == expected_url
        ]
        assert matching, f"missing Lean source link for {name}"
        assert matching[0][1] == name
        suffix = matching[0][0][len(expected_url) :]
        assert suffix == "" or re.fullmatch(r"#L\d+", suffix)


def test_report_lab_node_build_and_tests_are_current() -> None:
    node = shutil.which("node")
    if node is None:
        pytest.skip("Node.js executable is not installed")

    build = subprocess.run(
        [node, str(REPORT_LAB_BUILD), "--check"],
        cwd=PROJECT_ROOT,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert build.returncode == 0, build.stdout + build.stderr
    assert "Checked report-lab.html" in build.stdout

    tests = subprocess.run(
        [node, "--test", str(REPORT_LAB_TEST)],
        cwd=PROJECT_ROOT,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert tests.returncode == 0, tests.stdout + tests.stderr
