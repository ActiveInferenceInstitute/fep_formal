"""Deterministic builder for the canonical graphical-abstract asset.

``docs/manuscript/assets/graphical-abstract.png`` is an authored image asset whose
exact bytes are pinned by the ``sha256`` recorded in ``docs/manuscript/config.yaml``
and validated by ``fep_formal.output.publication_metadata.load_graphical_abstract``
on every manuscript render.  This module is that asset's producer: the art is
regenerated from a checkout instead of hand-edited pixels, so the pinned bytes
always have a source.

The rendered PNG is written as an 8-bit, non-interlaced RGB file -- the exact
canonical form ``load_graphical_abstract`` requires -- using a standard-library
PNG encoder.  Matplotlib's own writer emits RGBA and would need an additional
dependency to re-encode; the encoder below keeps the producer dependency-free
and byte-deterministic.  No timestamps, host metrics, or wall-clock values
enter the canvas.
"""

from __future__ import annotations

import struct
import zlib
from pathlib import Path
from typing import TYPE_CHECKING, cast

from fep_formal.catalogue.schema import (
    CatalogueMetadataManifest,
    load_catalogue_metadata,
)
from fep_formal.output.fsutil import atomic_write_bytes

if TYPE_CHECKING:
    from matplotlib.figure import Figure

__all__ = [
    "GRAPHICAL_ABSTRACT_RELATIVE",
    "HEIGHT_PX",
    "WIDTH_PX",
    "render_graphical_abstract",
]

GRAPHICAL_ABSTRACT_RELATIVE = Path("docs/manuscript/assets/graphical-abstract.png")

# The canonical asset dimensions ``docs/manuscript/config.yaml`` declares.  The
# canvas is sized so ``figure`` pixels are exactly these: a mismatch is a hard
# error, never a rescale.
WIDTH_PX = 1536
HEIGHT_PX = 1024
# Inch-space canvas the layout is drawn in; WIDTH_PX / 200 by HEIGHT_PX / 200.
CANVAS_W = 7.68
CANVAS_H = 5.12


def _encode_png_rgb(width: int, height: int, rgba: bytes) -> bytes:
    """Encode raw RGBA canvas bytes as a canonical 8-bit RGB PNG."""

    import numpy as np

    canvas = np.frombuffer(rgba, dtype=np.uint8).reshape(height, width, 4)
    # One filter-type-0 byte per scanline, then the RGB triplets.
    raw = np.zeros((height, 1 + width * 3), dtype=np.uint8)
    raw[:, 0] = 0
    raw[:, 1:] = canvas[:, :, :3].reshape(height, width * 3)
    compressed = zlib.compress(raw.tobytes(), 9)

    def chunk(tag: bytes, payload: bytes) -> bytes:
        return (
            struct.pack(">I", len(payload))
            + tag
            + payload
            + struct.pack(">I", zlib.crc32(tag + payload) & 0xFFFFFFFF)
        )

    header = struct.pack(">IIBBBBB", width, height, 8, 2, 0, 0, 0)
    return (
        b"\x89PNG\r\n\x1a\n"
        + chunk(b"IHDR", header)
        + chunk(b"IDAT", compressed)
        + chunk(b"IEND", b"")
    )


def _draw(fig: Figure, metadata: CatalogueMetadataManifest) -> None:
    """Show every topic once, grouped by family, beside the evidence path."""
    from collections import Counter
    from math import cos, sin, tau

    from matplotlib.patches import Circle

    ink, accent = "#000000", "#B00000"
    fig.patch.set_facecolor("white")
    ax = fig.add_axes((0, 0, 1, 1), xlim=(0, CANVAS_W), ylim=(0, CANVAS_H))
    ax.axis("off")
    counts = Counter(row.family for row in metadata)
    step = tau / len(metadata.families)
    cx, cy = 1.94, 2.73
    # Exactly one dot per topic. Each outermost dot also marks a family.
    for index, family in enumerate(metadata.families):
        angle = tau / 4 - index * step
        length = counts[family]
        for row in range(length):
            radius = 0.545 + 1.115 * (row + 1) / max(counts.values())
            x, y = cx + radius * cos(angle), cy + radius * sin(angle)
            last = row == length - 1
            ax.add_patch(
                Circle(
                    (x, y), 0.041 if last else 0.028, fc=accent if last else ink, lw=0
                )
            )
    ax.text(
        cx,
        cy + 0.065,
        str(len(metadata)),
        ha="center",
        va="center",
        color=ink,
        size=24,
        weight="bold",
    )
    ax.text(
        cx,
        cy - 0.205,
        "TOPICS",
        ha="center",
        va="center",
        color=accent,
        size=9,
        weight="bold",
    )
    ax.text(
        cx,
        4.75,
        f"{len(metadata.families)} families of theorems",
        ha="center",
        weight="bold",
        size=13.5,
    )
    ax.text(cx, 0.91, "One dot per topic. One ray per family.", ha="center", size=10)
    ax.plot([3.81, 3.81], [0.86, 4.93], color=ink, lw=0.65)
    ax.text(4.02, 4.75, "Three free energies", size=14, weight="bold")
    functionals = (
        (
            "VFE",
            "Variational",
            "Update beliefs given an observation.\nThe gap is a posterior divergence.",
        ),
        (
            "EFE",
            "Expected",
            "Compare future policies under their\npredicted states and observations.",
        ),
        (
            "GFE",
            "Generalized",
            "Infer missing outcomes, states and\npolicies in an extended model.",
        ),
    )
    for index, (short, title, detail) in enumerate(functionals):
        y = 4.20 - index * 1.02
        ax.text(4.02, y, short, size=12, weight="bold", color=accent)
        ax.text(4.67, y, title, size=12, weight="bold", color=ink)
        ax.text(4.02, y - 0.14, detail, size=10.6, va="top", linespacing=1.3)
    ax.text(
        4.02,
        0.97,
        "The score depends on the law averaged over.",
        fontsize=10,
        style="italic",
    )
    ax.plot([0.16, 7.52], [0.66, 0.66], lw=1.3, color=accent)
    ax.text(
        CANVAS_W / 2,
        0.36,
        "Lean 4 checks the formal statements. Scientific review sets their scope.",
        ha="center",
        size=11,
        weight="bold",
    )
    ax.text(
        CANVAS_W / 2,
        0.105,
        "Stable topic IDs connect definitions, assumptions, proofs and evidence.",
        ha="center",
        size=10,
    )


def render_graphical_abstract(project_root: Path) -> Path:
    """Render the canonical graphical abstract and return its path.

    The output is byte-deterministic for a fixed toolchain: the canvas is
    drawn without dates or host metrics and encoded by the standard-library
    PNG writer above.  The write is atomic so a crash cannot leave a torn
    asset for the sha256-pinned validator.
    """

    project_root = Path(project_root)
    metadata = load_catalogue_metadata(project_root / "config/catalogue_metadata.yaml")
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.backends.backend_agg import FigureCanvasAgg

    fig = plt.figure(figsize=(CANVAS_W, CANVAS_H), dpi=200)
    try:
        _draw(fig, metadata)
        fig.canvas.draw()
        rgba = cast(FigureCanvasAgg, fig.canvas).buffer_rgba()  # type: ignore[no-untyped-call]
        png = _encode_png_rgb(WIDTH_PX, HEIGHT_PX, bytes(rgba))
    finally:
        plt.close(fig)

    header_ok = png[:8] == b"\x89PNG\r\n\x1a\n" and png[12:16] == b"IHDR"
    if not header_ok:
        raise RuntimeError("graphical abstract encoder produced a non-PNG payload")
    width, height = struct.unpack(">II", png[16:24])
    if (width, height) != (WIDTH_PX, HEIGHT_PX):
        raise RuntimeError(
            "graphical abstract dimensions drifted: "
            f"expected {WIDTH_PX}x{HEIGHT_PX}, encoded {width}x{height}"
        )
    if png[24:29] != bytes((8, 2, 0, 0, 0)):
        raise RuntimeError("graphical abstract must be 8-bit non-interlaced RGB")

    target = project_root / GRAPHICAL_ABSTRACT_RELATIVE
    atomic_write_bytes(target, png)
    return target
