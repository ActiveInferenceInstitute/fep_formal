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

    fig.patch.set_facecolor("#0C2039")
    ax = fig.add_axes((0, 0, 1, 1), xlim=(0, CANVAS_W), ylim=(0, CANVAS_H))
    ax.axis("off")
    cyan, gold, white, pale = "#70E7D7", "#FFC88D", "#FFFFFF", "#D0E2EF"
    colors = (cyan, "#8CBEFF", gold, "#D2ACFF")
    counts = Counter(row.family for row in metadata)
    step = tau / len(metadata.families)
    cx, cy = 1.985, 2.64
    for index, family in enumerate(metadata.families):
        angle = tau / 4 - index * step
        length = counts[family]
        for row in range(length):
            radius = 0.585 + 1.095 * (row + 1) / max(counts.values())
            x, y = cx + radius * cos(angle), cy + radius * sin(angle)
            ax.add_patch(Circle((x, y), 0.029, fc=colors[index % len(colors)], lw=0))
        end = 0.585 + 1.095 * length / max(counts.values())
        ax.plot(
            [cx + 0.54 * cos(angle), cx + end * cos(angle)],
            [cy + 0.54 * sin(angle), cy + end * sin(angle)],
            color=colors[index % len(colors)],
            alpha=0.4,
            lw=0.65,
            zorder=0,
        )
    ax.text(
        cx, cy, "FEP", ha="center", va="center", color=white, size=20, weight="bold"
    )
    ax.text(
        cx,
        4.76,
        f"{len(metadata)} topics · {len(metadata.families)} families",
        color=white,
        size=13,
        ha="center",
        weight="bold",
    )
    ax.text(
        cx,
        0.69,
        "One dot per topic, one ray per family",
        ha="center",
        color=pale,
        size=9,
    )
    stages = (
        (
            "GNN-typed sources",
            "Stable IDs join metadata, reviewed\nscope and Lean bodies.",
        ),
        ("Lean 4 and Mathlib", "Check the catalog under pinned\ndependencies."),
        (
            "Native receipt",
            "Bind the source digest and check\nfor warnings or proof gaps.",
        ),
        ("Manuscript", "Publish only the claims admitted\nby the evidence."),
    )
    ax.plot([4.05, 4.05], [1.74, 4.68], color=cyan, lw=1)
    for step_no, (title, description) in enumerate(stages):
        y = 4.68 - 0.976 * step_no
        ax.scatter(
            4.05, y, s=45, color=cyan, edgecolors="#0C2039", linewidths=1.1, zorder=3
        )
        ax.text(4.275, y, title, color=white, fontsize=11.6, va="center", weight="bold")
        ax.text(
            4.275,
            y - 0.206,
            description,
            color=pale,
            fontsize=9.2,
            va="top",
            linespacing=1.3,
        )
    ax.plot([4.05, 4.05], [0.64, 1.62], color=gold, lw=1, ls="--")
    ax.text(4.275, 0.81, "Optional full run", color=gold, size=10.4, weight="bold")
    ax.text(
        4.275,
        0.555,
        "Hermes and OpenGauss need separate evidence.",
        color=pale,
        size=8.15,
    )
    ax.plot([0.18, 7.5], [0.395, 0.395], lw=0.75, color="#48718D")
    ax.text(
        CANVAS_W / 2,
        0.142,
        "Compilation checks each formal statement. Its scientific scope requires separate review.",
        ha="center",
        color=white,
        size=9.4,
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
