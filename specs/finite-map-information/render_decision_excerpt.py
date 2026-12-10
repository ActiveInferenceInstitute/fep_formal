"""Render the marked manuscript passages as a self-contained illustrated PDF."""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from fep_formal.output.svg_raster import MANUSCRIPT_SVG_FIGURES, rasterize_svg

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_PDF = ROOT / "output/finite-map-information/decision-risk-excerpt.pdf"
BEGIN = "<!-- decision-excerpt:begin -->"
END = "<!-- decision-excerpt:end -->"
HEADING = re.compile(r"^#{1,6} +(.+?) +\{#(sec:[\w:-]+)\}\s*$", re.MULTILINE)
FIGURE = re.compile(r"(?<=\()\.\./\.\./output/figures/([\w-]+\.png)(?=\))")
CONTINUE = "<!-- decision-excerpt:continue -->"


def excerpt_source(chapters: Path) -> str:
    """Keep authored content and resolve section references omitted by selection."""
    parts: list[str] = []
    headings: dict[str, str] = {}
    for path in sorted(chapters.glob("*.md")):
        source = path.read_text(encoding="utf-8")
        headings.update((label, title) for title, label in HEADING.findall(source))
        if BEGIN not in source and END not in source:
            continue
        if source.count(BEGIN) != 1 or source.count(END) != 1:
            raise ValueError(f"expected one excerpt marker pair in {path.name}")
        _, marked = source.split(BEGIN)
        if END not in marked:
            raise ValueError(f"excerpt end precedes start in {path.name}")
        parts.append(marked.split(END)[0].strip())
    if not parts:
        raise ValueError(f"no marked manuscript passages under {chapters}")

    body = "\n\n".join(parts)
    included = {label for _, label in HEADING.findall(body)}

    def section_name(match: re.Match[str]) -> str:
        label = match[1]
        title = headings[label]
        where = "" if label in included else " in the full manuscript"
        return f"the section “{title}”{where}"

    body = re.sub(r"\[@(sec:[\w:-]+)\]", section_name, body)
    body = re.sub(r"\bSection the section\b", "The section", body)
    # A marked continuation can share a page across a chapter boundary.
    body = HEADING.sub(lambda m: f"\\clearpage\n\n# {m[1]} {{#{m[2]}}}", body)
    body = re.sub(re.escape(CONTINUE) + r"\s*\\clearpage\s*# ", "## ", body)
    body = re.sub(
        r"^(!\[.*?\]\([^\n]+\)\{[^}\n]*)width=100%",
        r"\1width=78%",
        body,
        flags=re.MULTILINE,
    )
    return body.removeprefix("\\clearpage\n\n")


def render(destination: Path) -> None:
    if destination.suffix.lower() != ".pdf":
        raise ValueError("output filename must end in .pdf")
    for program in ("pandoc", "pandoc-crossref", "xelatex"):
        if shutil.which(program) is None:
            raise RuntimeError(f"{program} must be on PATH")
    body = excerpt_source(ROOT / "docs/manuscript")
    identity = hashlib.sha256(body.encode("utf-8"))
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as directory:
        work = Path(directory)
        for name in sorted(set(FIGURE.findall(body))):
            rasterize_svg(ROOT / MANUSCRIPT_SVG_FIGURES[name], work / name)
            identity.update(hashlib.sha256((work / name).read_bytes()).digest())
        body = FIGURE.sub(r"\1", body)
        source = work / "excerpt.md"
        source.write_text(body, encoding="utf-8")
        header = work / "reading-copy.tex"
        header.write_text(
            f"\\def\\excerptidentifier{{{identity.hexdigest()[:32]}}}\n"
            r"""\AtBeginDocument{\special{pdf:trailerid [<\excerptidentifier> <\excerptidentifier>]}}
\usepackage{titlesec}
\titleformat{\section}{\normalfont\Large\sffamily\bfseries}{}{0pt}{}
\titleformat{\subsection}{\normalfont\large\sffamily\bfseries}{}{0pt}{}
\titlespacing*{\section}{0pt}{0pt}{4pt}
\titlespacing*{\subsection}{0pt}{6pt}{3pt}
\AtBeginDocument{\setlength{\parskip}{3pt plus 0.5pt}}
""",
            encoding="utf-8",
        )
        pdf = work / "excerpt.pdf"
        subprocess.run(
            [
                "pandoc",
                source.name,
                "--filter=pandoc-crossref",
                "--pdf-engine=xelatex",
                f"--include-in-header={header.name}",
                "--variable=papersize:letter",
                "--variable=geometry:margin=0.66in",
                "--variable=fontsize:10pt",
                "--metadata=title:The value of an observation",
                "--metadata=subtitle:Finite decision risk under grouping and noise",
                "--output",
                pdf.name,
            ],
            cwd=work,
            check=True,
            env={
                **os.environ,
                "SOURCE_DATE_EPOCH": os.environ.get("SOURCE_DATE_EPOCH", "0"),
                "FORCE_SOURCE_DATE": "1",
                "TZ": "UTC",
            },
        )
        pdf.replace(destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT_PDF)
    render(parser.parse_args().output.resolve())
