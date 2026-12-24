"""The publication entry point refuses a render the template calls successful.

Regression cover for FEP-LEAN-R2. The shared template compiles with
``-interaction=nonstopmode`` and tests its log for four fatal markers, so a
``! `` error and every ``Missing character:`` note exit zero with a PDF
written. The project cannot change the template, so its entry point must not
accept the template's verdict.
"""

from __future__ import annotations

import importlib.util
import json
import shutil
import subprocess
import sys
from collections.abc import Sequence
from pathlib import Path

import pytest
import yaml

from fep_formal._paths import resolve_environment
from fep_formal.output.publication_metadata import (
    FINAL_MANUSCRIPT_DOI,
    FINAL_MANUSCRIPT_VERSION,
    project_cover_author,
    publication_cover_defects,
)
from fep_formal.output.render_log import manuscript_source_digest, receipt_defects

PROJECT_ROOT = Path(__file__).resolve().parent.parent

DIRTY_LOG = """This is XeTeX, Version 3.141592653
Missing character: There is no ᶜ (U+1D9C) in font FreeMono/OT:script=latn;
! Argument of \\TU\\' has an extra }.
Output written on _combined_manuscript.pdf (346 pages).
"""

CLEAN_LOG = """This is XeTeX, Version 3.141592653
Output written on _combined_manuscript.pdf (350 pages).
"""


def _driver():
    scripts = PROJECT_ROOT / "scripts"
    if str(scripts) not in sys.path:
        sys.path.insert(0, str(scripts))
    spec = importlib.util.spec_from_file_location(
        "render_publication", scripts / "render_publication.py"
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    module.crossref_toolchain_defects = lambda: ()
    return module


def _project(tmp_path: Path, log: str) -> Path:
    """A project tree holding one rendered chapter and one compiler log."""
    manuscript = tmp_path / "docs" / "manuscript"
    pdf = tmp_path / "output" / "pdf"
    manuscript.mkdir(parents=True)
    pdf.mkdir(parents=True)
    (pdf / "_combined_manuscript.log").write_text(log, encoding="utf-8")
    (pdf / "_latex_stdout.log").write_text(log, encoding="utf-8")
    (pdf / "_combined_manuscript.md").write_text(
        "The catalogue holds 155 topic-scoped Lean bodies across every "
        "maintained area of the formalization.\n",
        encoding="utf-8",
    )
    (manuscript / "02b_background.md").write_text(
        "The catalogue holds 155 topic-scoped Lean bodies across every "
        "maintained area of the formalization.\n",
        encoding="utf-8",
    )
    _cover_fixture(tmp_path)
    (manuscript / "references.bib").write_text(
        "% Test bibliography\n", encoding="utf-8"
    )
    return tmp_path


def _cover_fixture(root: Path) -> None:
    """Literal custom-cover TeX following pinned template 5b3c0f4's output."""
    (root / "CITATION.cff").write_text(
        "authors: &authors\n"
        "  - given-names: Daniel\n"
        "    family-names: Friedman\n"
        "    affiliation: Institute & Research\n"
        "    email: daniel_test@example.org\n"
        "    orcid: https://orcid.org/0000-0001-6232-9096\n"
        "preferred-citation:\n  authors: *authors\n",
        encoding="utf-8",
    )
    config = b'paper:\n  title: "FEP & Lean"\n  subtitle: "A 100% formalization"\n'
    (root / "docs/manuscript/config.yaml").write_bytes(config)
    generated = root / "output/manuscript"
    generated.mkdir(parents=True, exist_ok=True)
    (generated / "config.yaml").write_bytes(project_cover_author(config, root))
    (root / "output/pdf/_combined_manuscript.tex").write_text(
        r"""\author{Daniel Friedman}
\begin{document}
\begin{titlepage}
\centering
\vspace*{0.55cm}
{\Huge\sffamily\bfseries FEP \& Lean\par}
\vspace{0.4em}
{\Large\sffamily A 100\% formalization\par}
\vspace{0.75em}
{\large\sffamily\bfseries Daniel Friedman\par}
{\small\sffamily Institute \& Research\par}
{\small\sffamily\texttt{daniel\_test@example.org}\par}
{\small\sffamily\href{https://orcid.org/0000-0001-6232-9096}{ORCID: 0000-0001-6232-9096}\par}
\vspace{0.08em}
\end{titlepage}
A clean document.
\begin{equation}\label{eq:fixture}x=y\end{equation}
\end{document}
""",
        encoding="utf-8",
    )


def _successful_template(_command: Sequence[str], _cwd: Path) -> int:
    """The template's own verdict on every render audited so far: success."""
    return 0


def _hydrated() -> int:
    """A successful authored-source render."""
    return 0


def test_a_successful_template_render_over_a_dirty_log_is_rejected(
    tmp_path: Path,
) -> None:
    driver = _driver()
    project = _project(tmp_path, DIRTY_LOG)

    status = driver.render_publication(
        project,
        tmp_path / "template",
        runner=_successful_template,
        hydrator=_hydrated,
        skip_probe=True,
    )

    assert status == 1


def test_a_clean_render_is_accepted(tmp_path: Path) -> None:
    driver = _driver()
    project = _project(tmp_path, CLEAN_LOG)

    status = driver.render_publication(
        project,
        tmp_path / "template",
        runner=_successful_template,
        hydrator=_hydrated,
        skip_probe=True,
    )

    assert status == 0


def test_a_failed_template_render_is_never_accepted(tmp_path: Path) -> None:
    driver = _driver()
    project = _project(tmp_path, CLEAN_LOG)

    status = driver.render_publication(
        project,
        tmp_path / "template",
        runner=lambda _command, _cwd: 1,
        hydrator=_hydrated,
        skip_probe=True,
    )

    assert status == 1


def test_acceptance_runs_even_when_the_template_failed(tmp_path: Path) -> None:
    """The acceptance is the record of what was wrong, not a second opinion."""
    driver = _driver()
    project = _project(tmp_path, DIRTY_LOG)
    calls: list[str] = []

    def runner(_command: Sequence[str], _cwd: Path) -> int:
        calls.append("rendered")
        return 1

    assert (
        driver.render_publication(
            project,
            tmp_path / "template",
            runner=runner,
            hydrator=_hydrated,
            skip_probe=True,
        )
        == 1
    )
    assert calls == ["rendered"]


def test_the_render_command_is_the_documented_template_stage(tmp_path: Path) -> None:
    driver = _driver()
    project = _project(tmp_path, CLEAN_LOG)
    seen: list[Sequence[str]] = []

    def runner(command: Sequence[str], cwd: Path) -> int:
        seen.append(command)
        assert cwd == tmp_path / "template"
        return 0

    driver.render_publication(
        project,
        tmp_path / "template",
        runner=runner,
        hydrator=_hydrated,
        skip_probe=True,
    )

    assert seen == [
        [
            "uv",
            "run",
            "--frozen",
            "python",
            "scripts/pipeline/stage_03_render.py",
            "--project",
            "fep_lean",
        ]
    ]


def test_a_missing_template_names_what_it_tried(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    driver = _driver()
    monkeypatch.delenv(driver.TEMPLATE_ENVIRONMENT_VARIABLE, raising=False)
    with pytest.raises(FileNotFoundError) as error:
        driver.resolve_template(tmp_path / "absent")
    assert "stage_03_render.py" in str(error.value)
    assert str(tmp_path / "absent") in str(error.value)


def test_a_template_is_resolved_from_the_environment(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    driver = _driver()
    stage = tmp_path / "template" / driver.RENDER_STAGE
    stage.parent.mkdir(parents=True)
    stage.write_text("", encoding="utf-8")
    monkeypatch.setenv(driver.TEMPLATE_ENVIRONMENT_VARIABLE, str(tmp_path / "template"))

    assert driver.resolve_template(None) == (tmp_path / "template").resolve()


def test_the_shared_render_lock_is_exclusive(tmp_path: Path) -> None:
    driver = _driver()
    lock = tmp_path / "render.lock"

    assert driver.acquire_lock(lock, timeout_s=0) is True
    assert driver.acquire_lock(lock, timeout_s=0) is False
    assert (lock / driver.HOLDER_PID_FILE).is_file()
    driver.release_lock(lock)
    assert not lock.exists()
    assert driver.acquire_lock(lock, timeout_s=0) is True


def test_a_file_left_in_the_lock_does_not_mask_the_render_verdict(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """A leftover in the lock dir costs a warning, never the render's exit code."""
    driver = _driver()
    template = tmp_path / "template"
    (template / "scripts" / "pipeline").mkdir(parents=True)
    (template / "scripts" / "pipeline" / "stage_03_render.py").write_text(
        "", encoding="utf-8"
    )
    lock = tmp_path / "render.lock"
    monkeypatch.setenv(driver.LOCK_ENVIRONMENT_VARIABLE, str(lock))
    stray = lock / "left-by-a-crashed-render"

    def the_render(*_args: object, **_kwargs: object) -> int:
        stray.write_text("", encoding="utf-8")  # another process left files
        return 7

    monkeypatch.setattr(driver, "render_publication", the_render)

    assert driver.main(["--template", str(template)]) == 7

    captured = capsys.readouterr().out
    assert driver.LOCK_ENVIRONMENT_VARIABLE in captured
    assert stray.is_file()  # a foreign file is reported, not deleted


def test_a_dead_lock_holder_warns_instead_of_waiting_silently(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """A crashed render's lock must be visible to the next render that waits."""
    driver = _driver()
    lock = tmp_path / "render.lock"
    lock.mkdir()
    dead_pid = 4_194_305  # above every platform's pid_max: never allocated
    (lock / driver.HOLDER_PID_FILE).write_text(str(dead_pid), encoding="utf-8")

    now = [0.0]
    monkeypatch.setattr(driver.time, "monotonic", lambda: now[0])

    sleeps: list[float] = []

    def fake_sleep(seconds: float) -> None:
        sleeps.append(seconds)
        now[0] += seconds

    monkeypatch.setattr(driver.time, "sleep", fake_sleep)

    assert driver.acquire_lock(lock, timeout_s=10.0) is False

    captured = capsys.readouterr().out
    assert "appears dead" in captured
    assert str(dead_pid) in captured
    assert sleeps == [5.0, 5.0]  # the documented 5s cadence is unchanged


def test_sources_that_will_not_render_stop_the_publication(tmp_path: Path) -> None:
    """The template typesets output/manuscript, so unhydrated sources ship stale.

    The template renders from the project's own rendered tree when it exists
    and its hydration hook does not fire for this project, so a render run
    without a successful source render reproduces whatever was typeset last.
    """
    driver = _driver()
    project = _project(tmp_path, CLEAN_LOG)
    rendered: list[str] = []

    def runner(_command: Sequence[str], _cwd: Path) -> int:
        rendered.append("template ran")
        return 0

    status = driver.render_publication(
        project,
        tmp_path / "template",
        runner=runner,
        hydrator=lambda: 1,
        skip_probe=True,
    )

    assert status == 1
    assert rendered == []


def test_the_sources_are_hydrated_before_the_template_runs(tmp_path: Path) -> None:
    driver = _driver()
    project = _project(tmp_path, CLEAN_LOG)
    order: list[str] = []

    def runner(_command: Sequence[str], _cwd: Path) -> int:
        order.append("template")
        return 0

    def hydrator() -> int:
        order.append("hydrate")
        return 0

    driver.render_publication(
        project,
        tmp_path / "template",
        runner=runner,
        hydrator=hydrator,
        skip_probe=True,
    )

    assert order == ["hydrate", "template"]


def test_the_release_stamp_flag_reaches_the_hydration_call(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Default off keeps ``render_sources([])``; the flag adds the hard gate."""
    driver = _driver()
    assert driver.build_parser().parse_args([]).require_release_stamp is False
    with_stamp = driver.build_parser().parse_args(["--require-release-stamp"])
    assert with_stamp.require_release_stamp is True
    project = _project(tmp_path, CLEAN_LOG)
    seen: list[list[str]] = []

    def spy(argv: list[str]) -> int:
        seen.append(list(argv))
        return 0

    monkeypatch.setattr(driver, "render_sources", spy)

    driver.render_publication(
        project,
        tmp_path / "template",
        runner=_successful_template,
        skip_probe=True,
        require_release_stamp=True,
    )
    driver.render_publication(
        project,
        tmp_path / "template",
        runner=_successful_template,
        skip_probe=True,
        require_release_stamp=False,
    )

    assert seen == [["--require-release-stamp"], []]


def test_a_clean_render_writes_the_committed_receipt(tmp_path: Path) -> None:
    """A hosted runner reads this file because it cannot run the acceptance."""
    driver = _driver()
    project = _project(tmp_path, CLEAN_LOG)

    status = driver.render_publication(
        project,
        tmp_path / "template",
        runner=_successful_template,
        hydrator=_hydrated,
        skip_probe=True,
    )

    assert status == 0
    receipt = json.loads((project / driver.RECEIPT_PATH).read_text(encoding="utf-8"))
    assert receipt["accepted"] is True
    assert receipt["pages"] == 350
    assert receipt["checks"] == {
        "tex_errors": 0,
        "missing_characters": 0,
        "mermaid_fallbacks": 0,
        "stale_sources": 0,
        "uncaptioned_tables": 0,
        "contents_number_overflows": 0,
        "unresolved_references": 0,
        "publication_cover": 0,
        "unnumbered_equations": 0,
    }
    assert receipt["manuscript_source_digest"] == manuscript_source_digest(
        project / "docs" / "manuscript"
    )
    assert sorted(receipt["source_digests"]) == [
        "../CITATION.cff",
        "02b_background.md",
        "config.yaml",
        "preamble.md",
        "references.bib",
    ]


def test_a_rejected_render_leaves_no_receipt(tmp_path: Path) -> None:
    """A receipt is a claim of acceptance; a rejected render may not make one."""
    driver = _driver()
    project = _project(tmp_path, DIRTY_LOG)

    status = driver.render_publication(
        project,
        tmp_path / "template",
        runner=_successful_template,
        hydrator=_hydrated,
        skip_probe=True,
    )

    assert status == 1
    assert not (project / driver.RECEIPT_PATH).exists()


def test_a_rejected_render_withdraws_the_standing_receipt(tmp_path: Path) -> None:
    """A stale receipt is a live claim, and this run disproves it.

    Sources can drift out of a render without changing: a count that moves
    under ``src/`` leaves every chapter byte-identical, so the digest cannot
    catch it and the previous receipt would keep vouching for a render that no
    longer passes.
    """
    driver = _driver()
    project = _project(tmp_path, CLEAN_LOG)
    assert (
        driver.render_publication(
            project,
            tmp_path / "template",
            runner=_successful_template,
            hydrator=_hydrated,
            skip_probe=True,
        )
        == 0
    )
    receipt = project / driver.RECEIPT_PATH
    assert receipt.is_file()

    (project / "output" / "pdf" / "_combined_manuscript.log").write_text(
        DIRTY_LOG, encoding="utf-8"
    )
    (project / "output" / "pdf" / "_latex_stdout.log").write_text(
        DIRTY_LOG, encoding="utf-8"
    )
    status = driver.render_publication(
        project,
        tmp_path / "template",
        runner=_successful_template,
        hydrator=_hydrated,
        skip_probe=True,
    )

    assert status == 1
    assert not receipt.exists()


def test_continuous_integration_invokes_the_acceptance() -> None:
    """The audited state: a real, tested acceptance that nothing ran.

    ``grep -rn check_render_log --include="*.yml" .github/`` returned no match,
    so every defect this gate catches could reach ``main`` unopposed. This pins
    the wiring, not the wording: some step of the workflow must run the
    acceptance script.
    """
    workflow = yaml.safe_load(
        (PROJECT_ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
    )
    commands = [
        step.get("run", "")
        for job in workflow["jobs"].values()
        for step in job["steps"]
    ]
    assert any("scripts/check_render_log.py" in command for command in commands)


def test_the_committed_receipt_covers_the_committed_manuscript() -> None:
    """The gate's verdict on this checkout, run as a test rather than in CI."""
    assert (
        receipt_defects(
            PROJECT_ROOT / "docs" / "render-acceptance.json",
            PROJECT_ROOT / "docs" / "manuscript",
        )
        == ()
    )


def test_crossref_failure_prevents_hydration_and_template(
    tmp_path: Path,
) -> None:
    driver = _driver()
    driver.crossref_toolchain_defects = lambda: ("missing pandoc-crossref",)

    def forbidden(*_args):
        pytest.fail("a missing crossref capability must stop before any render write")

    assert (
        driver.render_publication(
            tmp_path, tmp_path, runner=forbidden, hydrator=forbidden, skip_probe=True
        )
        == 1
    )


def test_unresolved_references_reject_successful_template(tmp_path: Path) -> None:
    driver = _driver()
    project = _project(tmp_path, CLEAN_LOG)
    (project / "output/pdf/_combined_manuscript.tex").write_text(
        r"\citep{eq:lost} \{\#eq:lost\}", encoding="utf-8"
    )
    assert (
        driver.render_publication(
            project,
            tmp_path,
            runner=_successful_template,
            hydrator=_hydrated,
            skip_probe=True,
        )
        == 1
    )
    assert not (project / driver.RECEIPT_PATH).exists()


def test_unnumbered_equations_reject_successful_template(tmp_path: Path) -> None:
    driver = _driver()
    project = _project(tmp_path, CLEAN_LOG)
    tex = project / "output/pdf/_combined_manuscript.tex"
    tex.write_text(
        tex.read_text()
        .replace(r"\begin{equation}", r"\begin{equation*}")
        .replace(r"\end{equation}", r"\end{equation*}"),
        encoding="utf-8",
    )
    assert publication_cover_defects(project / "docs" / "manuscript", tex.parent) == ()
    assert (
        driver.render_publication(
            project,
            tmp_path,
            runner=_successful_template,
            hydrator=_hydrated,
            skip_probe=True,
        )
        == 1
    )
    assert not (project / driver.RECEIPT_PATH).exists()


@pytest.mark.parametrize(
    "mutation",
    [
        "wrong_author",
        "wrong_visible_author",
        "duplicate_cover",
        "stale_config",
        "body_only",
        "missing_cover",
        "wrong_title",
        "wrong_affiliation",
        "wrong_email",
        "wrong_orcid",
        "doubled_orcid_url",
        "url_orcid_label",
        "stale_orcid_projection",
        "malformed_canonical_orcid",
        "commented_cover",
        "missing_projection",
        "stale_projection",
        "missing_marker",
        "stale_cff",
        "missing_tex",
    ],
)
def test_accept_only_rejects_noncanonical_cover(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, mutation: str
) -> None:
    driver = _driver()
    project = _project(tmp_path, CLEAN_LOG)
    # The real --accept-only route must run the acceptance gate without hydration.
    monkeypatch.setattr(
        driver, "__file__", str(project / "scripts/render_publication.py")
    )
    assert driver.main(["--accept-only"]) == 0
    receipt = project / driver.RECEIPT_PATH
    assert receipt.is_file()
    tex = project / "output/pdf/_combined_manuscript.tex"
    projection = project / "output/manuscript/config.yaml"
    text = tex.read_text()
    if mutation == "wrong_author":
        text = text.replace("Daniel Friedman", "Project Author") + "\nDaniel Friedman\n"
    elif mutation == "wrong_visible_author":
        text = text.replace(r"\bfseries Daniel Friedman", r"\bfseries Project Author")
        text += "\nDaniel Friedman\n"
    elif mutation == "duplicate_cover":
        text += text[
            text.index(r"\begin{titlepage}") : text.index(r"\end{titlepage}")
            + len(r"\end{titlepage}")
        ]
    elif mutation == "stale_config":
        config = project / "docs/manuscript/config.yaml"
        config.write_bytes(config.read_bytes().replace(b"FEP & Lean", b"New Title"))
        projection.write_bytes(project_cover_author(config.read_bytes(), project))
    elif mutation == "body_only":
        text = text.replace(r"\begin{titlepage}", "").replace(r"\end{titlepage}", "")
    elif mutation == "missing_cover":
        text = r"\author{Project Author}" + "\nDaniel Friedman\n"
    elif mutation == "wrong_title":
        text = text.replace(r"FEP \& Lean", "Old title")
    elif mutation == "wrong_affiliation":
        text = text.replace(r"Institute \& Research", "Other Institute")
    elif mutation == "wrong_email":
        text = text.replace(r"daniel\_test@example.org", "wrong@example.org")
    elif mutation == "wrong_orcid":
        text = text.replace("0000-0001-6232-9096", "0000-0000-0000-0000")
    elif mutation == "doubled_orcid_url":
        text = text.replace(
            "https://orcid.org/", "https://orcid.org/https://orcid.org/"
        )
    elif mutation == "url_orcid_label":
        text = text.replace("ORCID: ", "ORCID: https://orcid.org/")
    elif mutation == "stale_orcid_projection":
        projection.write_bytes(
            projection.read_bytes().replace(
                b"orcid: 0000-0001-6232-9096",
                b"orcid: https://orcid.org/0000-0001-6232-9096",
            )
        )
    elif mutation == "malformed_canonical_orcid":
        cff = project / "CITATION.cff"
        cff.write_text(
            cff.read_text().replace("https://orcid.org/", "http://orcid.org/")
        )
    elif mutation == "commented_cover":
        text = "\n".join(
            "% " + line if "author{" not in line else line for line in text.splitlines()
        )
    elif mutation == "missing_projection":
        projection.unlink()
    elif mutation == "stale_projection":
        projection.write_bytes(
            projection.read_bytes().replace(b"Daniel Friedman", b"Project Author")
        )
    elif mutation == "missing_marker":
        projection.write_bytes(
            projection.read_bytes().replace(
                b"# Project-resolved config: author projected from CITATION.cff\n", b""
            )
        )
    elif mutation == "stale_cff":
        cff = project / "CITATION.cff"
        cff.write_text(cff.read_text().replace("Daniel", "New Author"))
    if mutation == "missing_tex":
        tex.unlink()
    else:
        tex.write_text(text)
    assert driver.main(["--accept-only"]) == 1
    assert not receipt.exists()


def test_canonical_escaped_cover_and_projection_pass(tmp_path: Path) -> None:
    project = _project(tmp_path, CLEAN_LOG)
    assert (
        publication_cover_defects(
            project / "docs" / "manuscript", project / "output/pdf"
        )
        == ()
    )


def test_identical_pandoc_and_template_author_declarations_pass(tmp_path: Path) -> None:
    project = _project(tmp_path, CLEAN_LOG)
    tex = project / "output/pdf/_combined_manuscript.tex"
    tex.write_text(r"\author{Daniel Friedman}" + "\n" + tex.read_text())
    assert (
        publication_cover_defects(
            project / "docs" / "manuscript", project / "output/pdf"
        )
        == ()
    )


def test_actual_pinned_template_cover_orcid(tmp_path: Path) -> None:
    """Generate real cover TeX without invoking Pandoc or a PDF compiler."""
    template_path = resolve_environment("FEP_FORMAL_TEMPLATE_DIR")
    if not template_path:
        pytest.skip("set FEP_FORMAL_TEMPLATE_DIR to the pinned template checkout")
    template = Path(template_path).resolve()
    revision = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=template,
        capture_output=True,
        text=True,
        check=True,
        timeout=10,
    ).stdout.strip()
    assert revision == "5b3c0f43940f0322fbc6205b3be4c2854f99329d"
    project = _project(tmp_path, CLEAN_LOG)
    source = project / "docs/manuscript/config.yaml"
    source.write_bytes(
        source.read_bytes()
        + b"  cover: {image: assets/graphical-abstract.png, alt: Graphical abstract}\n"
    )
    generated = project / "output/manuscript"
    (generated / "assets").mkdir()
    shutil.copy2(
        PROJECT_ROOT / "docs/manuscript/assets/graphical-abstract.png",
        generated / "assets/graphical-abstract.png",
    )
    projected = project_cover_author(source.read_bytes(), project)
    (generated / "config.yaml").write_bytes(projected)
    code = r"""
import sys
from pathlib import Path
from infrastructure.rendering._pdf_title_page import (
    generate_title_page_preamble, generate_title_page_body,
)
manuscript = Path(sys.argv[1])
print(generate_title_page_preamble(manuscript))
print(r"\begin{document}")
print(generate_title_page_body(manuscript))
print(r"\end{document}")
"""
    result = subprocess.run(
        [sys.executable, "-c", code, str(generated)],
        cwd=template,
        capture_output=True,
        text=True,
        check=True,
        timeout=30,
    )
    tex = project / "output/pdf/_combined_manuscript.tex"
    tex.write_text(result.stdout, encoding="utf-8")
    assert (generated / "config.yaml").read_bytes() == projected
    assert (
        r"\href{https://orcid.org/0000-0001-6232-9096}{ORCID: 0000-0001-6232-9096}"
        in result.stdout
    )
    assert result.stdout.count("https://orcid.org/") == 1
    assert publication_cover_defects(project / "docs" / "manuscript", tex.parent) == ()
    # Reproduce the old configuration bug through the same real generator.
    (generated / "config.yaml").write_bytes(
        projected.replace(
            b"orcid: 0000-0001-6232-9096",
            b"orcid: https://orcid.org/0000-0001-6232-9096",
        )
    )
    stale = subprocess.run(
        [sys.executable, "-c", code, str(generated)],
        cwd=template,
        capture_output=True,
        text=True,
        check=True,
        timeout=30,
    )
    assert "https://orcid.org/https://orcid.org/" in stale.stdout
    tex.write_text(stale.stdout, encoding="utf-8")
    assert publication_cover_defects(project / "docs" / "manuscript", tex.parent)
    # Even with the config repaired, stale TeX must independently fail.
    (generated / "config.yaml").write_bytes(projected)
    assert publication_cover_defects(project / "docs" / "manuscript", tex.parent) == (
        "publication titlepage does not contain the canonical cover projection",
    )


def test_chapter_html_inherits_only_the_publication_ink(tmp_path: Path) -> None:
    """The template renders each section separately from the combined article."""
    driver = _driver()
    marker = '<style id="fep-publication-ink">body { color: black; }</style>'
    web = tmp_path / "output" / "web"
    web.mkdir(parents=True)
    chapter = web / "manuscript__01_abstract.html"
    original = "<html><head></head><body>Prose</body></html>"
    chapter.write_text(original, encoding="utf-8")
    unrelated = web / "other.html"
    unrelated.write_text(original, encoding="utf-8")
    index = web / "index.html"
    article = original.replace("Prose", marker + "Front matter")
    index.write_text(article, encoding="utf-8")
    for _ in range(2):
        driver.style_web_chapters(tmp_path)
        assert chapter.read_text() == original.replace("</head>", marker + "\n</head>")
        assert unrelated.read_text() == original
        assert index.read_text() == article
    chapter.write_text("<body>Missing head</body>", encoding="utf-8")
    with pytest.raises(ValueError, match="missing HTML head"):
        driver.style_web_chapters(tmp_path)


def test_chapter_equations_follow_the_combined_article(tmp_path: Path) -> None:
    driver = _driver()
    web = tmp_path / "output" / "web"
    web.mkdir(parents=True)
    a, b = web / "manuscript__01.html", web / "manuscript__02.html"
    ink = '<style id="fep-publication-ink">body { color: black; }</style>'
    raw = r'<span class="math display">\[x=y\]</span>'
    first = r'<span><span class="math display">\[x=y\qquad{(1)}\]</span></span>'
    second = (
        '<span id="eq:bayes"><span\n'
        r'class="math display">\[x=y\qquad{(2)}\]</span></span>'
    )
    ref = '<span class="citation" data-cites="eq:bayes">[@eq:bayes]</span>'
    index = web / "index.html"
    index.write_text(ink + first + second, encoding="utf-8")
    a.write_text("<head></head>" + raw + ref, encoding="utf-8")
    b.write_text("<head></head>" + raw + "\n{#eq:bayes}", encoding="utf-8")
    for _ in range(2):
        driver.style_web_chapters(tmp_path)
        assert first in a.read_text()
        assert 'href="index.html#eq:bayes"' in a.read_text()
        assert second in b.read_text()
        assert "{#eq:" not in b.read_text()
        assert index.read_text() == ink + first + second

    for bad in (raw.replace("x=y", "x>y") + " {#eq:bayes}", raw, ""):
        b.write_text("<head></head>" + bad, encoding="utf-8")
        with pytest.raises(ValueError, match="equation"):
            driver.style_web_chapters(tmp_path)

    b.write_text("<head></head>" + second, encoding="utf-8")
    a.write_text("<head></head>" + first + ref.replace("bayes", "gone"))
    with pytest.raises(ValueError, match="eq:gone"):
        driver.style_web_chapters(tmp_path)

    for broken in (
        first.replace("(1)", "(3)"),
        raw,
        '<span class="math display">?</span>',
    ):
        index.write_text(ink + broken)
        with pytest.raises(ValueError, match="article equation"):
            driver.style_web_chapters(tmp_path)


def test_chapters_copy_figures_and_link_article_references(tmp_path: Path) -> None:
    driver = _driver()
    web = tmp_path / "output" / "web"
    assets = tmp_path / "output" / "manuscript" / "assets"
    web.mkdir(parents=True)
    assets.mkdir(parents=True)
    chapter = web / "manuscript__01.html"
    figure = '<img src="assets/method.png">'
    original = (
        "<head></head>"
        + figure
        + '<span class="citation" data-cites="fig:method">[@fig:method]</span>'
        "<code>[author2025]</code> Source [author2025]."
    )
    article = (
        '<style id="fep-publication-ink">body { color: black; }</style>'
        + figure
        + '<a href="#fig:method">3</a><figure id="fig:method"></figure>'
        '<span class="citation" data-cites="author2025">(<a href="#ref-author2025" '
        'role="doc-biblioref">Author 2025</a>, p. 2)</span><div id="ref-author2025"></div>'
    )
    index = web / "index.html"
    index.write_text(article)
    chapter.write_text(original)
    with pytest.raises(ValueError, match="method.png"):
        driver.style_web_chapters(tmp_path)
    assert chapter.read_text() == original
    for body in (b"old", b"new"):
        (assets / "method.png").write_bytes(body)
        driver.style_web_chapters(tmp_path)
        assert (web / "assets" / "method.png").read_bytes() == body
        rendered = chapter.read_text()
        assert '<a href="index.html#fig:method">Fig. 3</a>' in rendered
        assert 'href="index.html#ref-author2025"' in rendered
        assert "<code>[author2025]</code>" in rendered
        assert "Author 2025</a>, p. 2" in rendered
        assert index.read_text() == article
    index.write_text(article.replace("assets/method.png", "assets/../method.png"))
    with pytest.raises(ValueError, match="asset"):
        driver.style_web_chapters(tmp_path)


def test_article_and_chapters_use_print_math_operators(tmp_path: Path) -> None:
    driver = _driver()
    web = tmp_path / "output" / "web"
    web.mkdir(parents=True)
    manuscript = tmp_path / "docs" / "manuscript"
    manuscript.mkdir(parents=True)
    (manuscript / "preamble.md").write_text(
        "\\DeclareMathOperator{\\EFE}{G}\n"
        "\\newcommand{\\R}{\\mathbb{R}}\n"
        "\\newcommand{\\Code}[1]{\\textbf{#1}}\n"
    )
    config = "<script>window.MathJax = window.MathJax || {};</script>"
    index = web / "index.html"
    chapter = web / "manuscript__01.html"
    ink = '<style id="fep-publication-ink">body { color: black; }</style>'
    index.write_text("<head>" + ink + config + "</head>")
    chapter.write_text("<head>" + config + "</head>")
    for _ in range(2):
        driver.style_web_chapters(tmp_path)
        for page in (index, chapter):
            html = page.read_text()
            assert html.count(r'"EFE": "\\operatorname{G}"') == 1
            assert html.count(r'"R": "\\mathbb{R}"') == 1
            assert "textbf" not in html


def _final_cover(project: Path) -> tuple[Path, str]:
    """Give the fixture the reserved DOI and the template's own DOI line."""
    source = project / "docs/manuscript/config.yaml"
    source.write_bytes(
        source.read_bytes()
        + f'  version: "{FINAL_MANUSCRIPT_VERSION}"\n'.encode()
        + f"publication:\n  status: final\n  doi: {FINAL_MANUSCRIPT_DOI}\n".encode()
    )
    (project / "output/manuscript/config.yaml").write_bytes(
        project_cover_author(source.read_bytes(), project)
    )
    line = (
        r"{\small\sffamily DOI: \href{https://doi.org/"
        + FINAL_MANUSCRIPT_DOI
        + "}{"
        + FINAL_MANUSCRIPT_DOI
        + r"}\par}"
    )
    return project / "output/pdf/_combined_manuscript.tex", line


def test_final_cover_requires_exactly_its_reserved_doi(tmp_path: Path) -> None:
    project = _project(tmp_path, CLEAN_LOG)
    tex, line = _final_cover(project)
    manuscript, bare = project / "docs/manuscript", tex.read_text()
    assert publication_cover_defects(manuscript, tex.parent) == (
        "the final manuscript titlepage must display its reserved DOI",
    )
    opening = "\\vspace{0.08em}\n"
    final = bare.replace(opening, opening + line + "\n")
    tex.write_text(final)
    assert publication_cover_defects(manuscript, tex.parent) == ()
    tex.write_text(final.replace(FINAL_MANUSCRIPT_DOI, "10.5281/zenodo.23607007"))
    assert publication_cover_defects(manuscript, tex.parent)
    for extra in (line, "DOI: 10.5281/zenodo.23607007"):
        tex.write_text(
            final.replace(r"\end{titlepage}", extra + "\n" + r"\end{titlepage}")
        )
        assert publication_cover_defects(manuscript, tex.parent) == (
            "the manuscript titlepage displays an unexpected DOI",
        )


@pytest.mark.parametrize(
    "injected",
    [
        r"DOI: 10.5281/zenodo.23607007",
        r"\href{https://doi.org/10.5281/zenodo.23607007}{Record}",
    ],
)
def test_reject_doi_injected_after_the_author(tmp_path: Path, injected: str) -> None:
    project = _project(tmp_path, CLEAN_LOG)
    tex = project / "output/pdf/_combined_manuscript.tex"
    tex.write_text(
        tex.read_text().replace(
            r"\end{titlepage}", injected + "\n" + r"\end{titlepage}"
        )
    )
    assert publication_cover_defects(project / "docs/manuscript", tex.parent)
