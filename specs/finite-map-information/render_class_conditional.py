"""Show how two conditional laws for an absent class reconstruct the same joint."""

from __future__ import annotations

import argparse
from fractions import Fraction
from pathlib import Path

import matplotlib
from empirical_example import CLASSES, COUNTS
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.figure import Figure

from fep_formal.methods.visualization import svg_bytes

HERE = Path(__file__).resolve().parent
ROWS = ("First", "Second", "Third", "Fourth")
Column = tuple[Fraction, ...]


def decompose(
    fallback_row: int,
) -> tuple[Column, tuple[Column, ...], tuple[Column, ...]]:
    """Factor the empirical joint, using a point mass for each unobserved class."""
    total = sum(map(sum, COUNTS))
    columns = tuple(zip(*COUNTS, strict=True))
    class_totals = tuple(map(sum, columns))
    priors = tuple(Fraction(mass, total) for mass in class_totals)
    conditional = tuple(
        tuple(Fraction(x, mass) for x in column)
        if mass
        else tuple(Fraction(r == fallback_row) for r in range(len(COUNTS)))
        for column, mass in zip(columns, class_totals, strict=True)
    )
    joint = tuple(
        tuple(prior * x for x in column)
        for prior, column in zip(priors, conditional, strict=True)
    )
    if any(sum(column) != 1 for column in conditional) or any(
        prob != Fraction(count, total)
        for column, observations in zip(joint, columns, strict=True)
        for prob, count in zip(column, observations, strict=True)
    ):
        raise ValueError(
            "Class-conditional factorization disagrees with the empirical joint"
        )
    return priors, conditional, joint


def render() -> bytes:
    priors, first, joint = decompose(0)
    _, fourth, alternative_joint = decompose(len(ROWS) - 1)
    if joint != alternative_joint or first[-1] == fourth[-1]:
        raise ValueError(
            "The two fallback laws must be distinct and reconstruct the same joint"
        )

    title = "Two observation laws for a class with zero probability"
    ink, muted = "#193341", "#475f69"
    palette = LinearSegmentedColormap.from_list(
        "probability", [(0, "#f6f8f8"), (0.6, "#b3d8d2"), (1, "#075d5c")]
    )
    with matplotlib.rc_context(
        {
            "svg.hashsalt": "fep-class-conditional",
            "svg.fonttype": "none",
            "font.size": 11,
        }
    ):
        fig = Figure(figsize=(9.3, 4.75), facecolor="white")
        fig.text(0.035, 0.925, title, fontsize=17, color=ink)
        fig.text(
            0.035,
            0.85,
            "Prior mass by class   "
            + "   ·   ".join(
                f"{c} = {p}" for c, p in zip(CLASSES, priors, strict=True)
            ),
            color=muted,
        )
        panels = (
            (
                0.13,
                0.42,
                (*first, fourth[-1]),
                ("A", "B", "C to first", "C to fourth"),
                "Observation given class",
            ),
            (0.65, 0.31, joint, CLASSES, "Joint probability"),
        )
        for index, (left, width, columns, labels, heading) in enumerate(panels):
            ax = fig.add_axes((left, 0.17, width, 0.51))
            ax.set_title(heading, loc="left", color=ink, pad=12, fontsize=13)
            values = tuple(zip(*columns, strict=True))
            # Half-integer bounds keep the text centered in each vector cell.
            x_edges = [i - 0.5 for i in range(len(labels) + 1)]
            y_edges = [i - 0.5 for i in range(len(ROWS) + 1)]
            ax.pcolormesh(
                x_edges,
                y_edges,
                [[float(cell) for cell in row] for row in values],
                vmin=0,
                vmax=1,
                cmap=palette,
                shading="flat",
            )
            ax.set_xlim(x_edges[0], x_edges[-1])
            ax.set_ylim(y_edges[-1], y_edges[0])
            ax.set_xticks(range(len(labels)), labels=labels)
            ax.set_yticks(range(len(ROWS)), labels=ROWS if index == 0 else ())
            ax.tick_params(length=0, pad=5, colors=muted)
            for r, row in enumerate(values):
                for c, value in enumerate(row):
                    ax.text(
                        c,
                        r,
                        str(value),
                        ha="center",
                        va="center",
                        color="white" if value >= Fraction(3, 4) else ink,
                        fontsize=12,
                    )
            for p in range(1, len(labels)):
                ax.axvline(p - 0.5, color="white", linewidth=2)
            for p in range(1, len(ROWS)):
                ax.axhline(p - 0.5, color="white", linewidth=2)
            ax.spines[:].set_visible(False)
        fig.text(
            0.035,
            0.045,
            "The last two conditional columns are alternatives for C. Multiplying either by its prior gives the same zero column.",
            fontsize=9.5,
            color=muted,
        )
        description = (
            "Observation rows are first through fourth. The class priors are "
            + ", ".join(map(str, priors))
            + ". Conditional columns for A and B are "
            + " and ".join(", ".join(map(str, col)) for col in first[:2])
            + ". Class C can put all its mass on the first or fourth observation. "
            + "Both choices give joint rows "
            + ", ".join(
                "(" + ", ".join(map(str, row)) + ")" for row in zip(*joint, strict=True)
            )
            + "."
        )
        return svg_bytes(fig, title, description)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    path = args.output_dir / "class-conditional.svg"
    data = render()
    if args.check:
        if not path.is_file() or path.read_bytes() != data:
            print(f"Missing or stale figure: {path}")
            return 1
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
