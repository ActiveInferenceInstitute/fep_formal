"""Check archived values independently, optionally checking the final paper."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from PIL import Image

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ASSETS = ROOT / "docs/manuscript/assets"
PAGES = (
    ("graphical-abstract", "Towards Lean 4 Formalization"),
    ("atlas-flow", "When does a step reduce free energy?"),
    ("atlas-fisher", "Which changes can the sensor see?"),
    ("atlas-paths", "A current can disappear from view"),
    ("atlas-choice", "A report can reverse a decision"),
)


def close(a, b):
    if not math.isclose(a, b, rel_tol=1e-12, abs_tol=1e-12):
        raise ValueError(f"{a} differs from {b}")


def check_witness():
    data = json.loads((HERE / "atlas.json").read_text(encoding="utf-8"))
    expected_sources = {
        f"specs/mathematical-foundations/{name}"
        for name in (
            "GaussianFlow.lean",
            "ObservationLoss.lean",
            "atlas.py",
            "test-flow-mixture.mjs",
            "test-observation-loss.mjs",
        )
    }
    if set(data["sources"]) != expected_sources:
        raise ValueError("Incomplete mathematical source manifest")
    for name, expected in data["sources"].items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Changed source {name}")
    if set(data["images"]) != {f"{name}.png" for name, _ in PAGES[1:]}:
        raise ValueError("Incomplete mathematical abstract manifest")
    for name, expected in data["images"].items():
        if hashlib.sha256((ASSETS / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Changed bitmap {name}")
    # At half-unit intervals the exact gap scales by exp(-1). Compare
    # the single Euler update with a unit displacement from the mean.
    for step, row in zip(range(7), data["flow"], strict=True):
        close(row["t"], step / 2)
        close(row["exact"], math.exp(-1) ** step)
        close(row["euler"], (2 - step) ** 2 / 4)
    walk = data["paths"]
    close(walk["paths"], 3**6)
    close(walk["reports"], 2**6)
    # Each step contributes log(4) times the net transition bias.
    close(walk["full_kl"], 5 * (4 - 1) / 6 * math.log(4))
    close(walk["reported_kl"], 0)
    fields = [[0.5, 0.5, -0.5, -0.5], [0.5, -0.5, 0.5, -0.5]]
    if [row["field"] for row in data["scores"]] != fields:
        raise ValueError("Incorrect likelihood ratios or pairing")
    for index, row in enumerate(data["scores"]):
        close(row["before"], 1 / 4)
        close(row["after"], 1 / 4 if index == 0 else 0)
        close(row["full_kl"], 0.75 * math.log(1.5) + 0.25 * math.log(0.5))
        close(row["reported_kl"], row["full_kl"] if index == 0 else 0)
    a, b = data["choices"]
    if (
        data["preferences"] != [0.45, 0.05, 0.5]
        or a["law"] != [0.75, 0.05, 0.2]
        or b["law"] != [0.05, 0.45, 0.5]
    ):
        raise ValueError("Incorrect laws for the action comparison")
    for action in (a, b):
        close(action["loss"], action["fine"] - action["coarse"])
    close(a["fine"], 0.75 * math.log(5 / 3) + 0.2 * math.log(0.4))
    close(a["coarse"], 0.8 * math.log(1.6) + 0.2 * math.log(0.4))
    close(b["fine"], 0.4 * math.log(9))
    close(b["coarse"], 0)
    if not a["fine"] < b["fine"] or not b["coarse"] < a["coarse"]:
        raise ValueError("The reported comparison must reverse")
    print("Checked Gaussian descent, both scores, path laws and action reversal")


def check_pdf(pdf):
    for page, (name, title) in enumerate(PAGES, 1):
        bounds = ["-f", str(page), "-l", str(page)]
        text = subprocess.check_output(["pdftotext", *bounds, str(pdf), "-"], text=True)
        if title not in " ".join(text.split()):
            raise ValueError(f"Unexpected heading on page {page}")
        with TemporaryDirectory() as temporary:
            prefix = Path(temporary) / "image"
            subprocess.run(
                ["pdfimages", "-png", *bounds, str(pdf), str(prefix)], check=True
            )
            (extracted,) = Path(temporary).glob("*.png")
            with (
                Image.open(ASSETS / (name + ".png")) as expected,
                Image.open(extracted) as actual,
            ):
                if (
                    actual.size != expected.size
                    or actual.convert("RGB").tobytes()
                    != expected.convert("RGB").tobytes()
                ):
                    raise ValueError(f"Embedded pixels differ on page {page}")
        print(f"Page {page} matches {name}.png")
    contents = subprocess.check_output(
        ["pdftotext", "-f", "6", "-l", "6", str(pdf), "-"], text=True
    )
    if "Contents" not in contents:
        raise ValueError("Expected the contents to start on page 6")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", type=Path)
    args = parser.parse_args()
    check_witness()
    if args.pdf:
        check_pdf(args.pdf)
