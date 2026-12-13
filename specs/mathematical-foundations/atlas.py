"""Reproduce the four mathematical abstracts and their finite witnesses.

Run with --check to compare the tracked RGB assets and all source digests.
The mathematical sources and control experiments are independent of the
plotter. No numerical check is used as evidence of Lean compilation.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch

from fep_formal.output.graphical_abstract import _encode_png_rgb

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ASSETS = ROOT / "docs/manuscript/assets"
NAVY = "#102841"
TEAL = "#007A73"
RUST = "#BF4625"
MUTED = "#536680"
PALE = "#D9F2EE"


def kl(p, q):
    """Finite relative entropy with a zero-mass convention."""
    return math.fsum(x * math.log(x / y) for x, y in zip(p, q, strict=True) if x)


def fisher(p, q):
    return math.fsum((x - y) ** 2 / y for x, y in zip(p, q, strict=True))


def hidden_paths():
    """Enumerate the forward and reverse five-step path laws on the ring."""
    f, r = {}, {}
    for states in itertools.product(range(3), repeat=6):
        path = [(j - i) % 3 for i, j in itertools.pairwise(states)]
        f[states] = math.prod((1, 4, 1)[d] for d in path)
        r[states] = math.prod((1, 1, 4)[d] for d in path)
    # Integer masses on a common denominator. Reflection leaves each report fixed.
    reports = {}
    for states, weight in f.items():
        key = tuple(s == 0 for s in states)
        pair = reports.setdefault(key, [0, 0])
        pair[0] += weight
        pair[1] += r[states]
    total = 3 * 6**5
    if (
        sum(f.values()) != total
        or sum(r.values()) != total
        or any(a != b for a, b in reports.values())
    ):
        raise ValueError("Inconsistent path or observation law")
    return {
        "paths": len(f),
        "reports": len(reports),
        "full_kl": kl(f.values(), r.values()) / total,
        "reported_kl": 0,
    }


def witness():
    q = [0.25] * 4
    aligned = [0.375, 0.375, 0.125, 0.125]
    hidden = [0.375, 0.125, 0.375, 0.125]
    scores = []
    for p in (aligned, hidden):
        post = [sum(p[:2]), sum(p[2:])]
        scores.append(
            {
                "field": [a / b - 1 for a, b in zip(p, q, strict=True)],
                "before": fisher(p, q),
                "after": fisher(post, [0.5, 0.5]),
                "full_kl": kl(p, q),
                "reported_kl": kl(post, [0.5, 0.5]),
            }
        )
    c = [0.45, 0.05, 0.50]
    choices = []
    for p in ([0.75, 0.05, 0.20], [0.05, 0.45, 0.50]):
        fine = kl(p, c)
        coarse = kl([sum(p[:2]), p[2]], [sum(c[:2]), c[2]])
        choices.append(
            {"law": p, "fine": fine, "coarse": coarse, "loss": fine - coarse}
        )
    return {
        "paths": hidden_paths(),
        "scores": scores,
        "preferences": c,
        "choices": choices,
        "flow": [
            {"t": i / 100, "exact": math.exp(-2 * i / 100), "euler": (1 - i / 100) ** 2}
            for i in range(301)
        ],
    }


def axes(fig, rect=(0.108, 0.17, 0.845, 0.73)):
    ax = fig.add_axes(rect)
    ax.spines[["top", "right", "left"]].set_visible(False)
    ax.spines["bottom"].set_color("#C7D4DF")
    ax.tick_params(colors=MUTED, labelsize=10, length=0, pad=7)
    ax.grid(axis="y", color="#D4DFE7", lw=0.7)
    ax.set_axisbelow(True)
    return ax


def flow(fig, data):
    ax = axes(fig)
    grid = data["flow"]
    h = [p["t"] for p in grid]
    ax.axvspan(0, 2, color=PALE, zorder=-2)
    ax.axhline(1, ls="--", color=NAVY, lw=1.1)
    ax.plot(h, [p["euler"] for p in grid], color=RUST, lw=2.5)
    ax.plot(h, [p["exact"] for p in grid], color=TEAL, lw=2.5)
    ax.set(xlim=(-0.025, 3.035), ylim=(-0.10, 4.15))
    ax.set_xlabel("Elapsed time or single Euler step  h", color=NAVY, labelpad=8)
    ax.text(0.05, 3.71, "Strict Euler descent", color=TEAL, weight="bold")
    ax.text(0.05, 3.29, "for  0 < h < 2", color=TEAL)
    ax.text(2.25, 3.12, "Euler", color=RUST, weight="bold")
    ax.text(2.27, 0.26, "Exact flow", color=TEAL, weight="bold")
    ax.text(2.27, 0.72, "Initial gap", color=NAVY)
    ax.scatter([1, 2, 3], [0, 1, 4], s=48, color=RUST, edgecolors="white", zorder=5)
    ax.annotate(
        "One step to the mean",
        xy=(1, 0),
        xytext=(0.34, 1.65),
        fontsize=10,
        color=NAVY,
        arrowprops={"arrowstyle": "-", "lw": 0.8, "color": MUTED, "shrinkB": 6},
    )
    fig.text(
        0.045,
        0.952,
        "Remaining gap / initial gap",
        color=NAVY,
        fontsize=12,
        weight="bold",
    )


def score(fig, data):
    ax = fig.add_axes((0, 0, 1, 1), xlim=(0, 1), ylim=(0, 1))
    ax.axis("off")
    for x, head in (
        (0.033, "Score direction"),
        (0.425, "Input field"),
        (0.692, "Reported means"),
        (0.894, "Energy"),
    ):
        ax.text(
            x,
            0.91,
            head,
            ha="left" if x < 0.1 else "center",
            fontsize=10.9,
            weight="bold",
            color=NAVY,
        )
    for i, row in enumerate(data["scores"]):
        y = 0.669 - i * 0.328
        ax.text(
            0.033,
            y,
            ["Between groups", "Within groups"][i],
            color=NAVY,
            weight="bold",
            fontsize=10,
            va="center",
        )
        field = row["field"]
        for k in (0, 1):
            for j in (0, 1):
                val = field[k * 2 + j]
                x = 0.282 + 0.151 * k + 0.067 * j
                ax.add_patch(
                    plt.Rectangle(
                        (x, y - 0.069), 0.064, 0.138, fc=TEAL if val > 0 else RUST
                    )
                )
                ax.text(
                    x + 0.032,
                    y,
                    f"{val:+.1f}",
                    ha="center",
                    va="center",
                    color="white",
                    size=8.9,
                    weight="bold",
                )
            avg = sum(field[2 * k : 2 * k + 2]) / 2
            x = 0.609 + 0.088 * k
            ax.add_patch(
                plt.Rectangle(
                    (x, y - 0.069),
                    0.078,
                    0.138,
                    fc="#E4ECF1" if not avg else TEAL if avg > 0 else RUST,
                )
            )
            ax.text(
                x + 0.039,
                y,
                f"{avg:+.1f}" if avg else "0",
                ha="center",
                va="center",
                color="white" if avg else NAVY,
                size=10,
                weight="bold",
            )
        ax.text(
            0.895,
            y,
            f"{row['before']:.2f} → {row['after']:.2f}",
            ha="center",
            va="center",
            color=NAVY,
            size=10.9,
        )
    ax.axhline(0.505, xmin=0.03, xmax=0.97, color="#C7D4DF", lw=0.8)
    ax.text(
        0.5,
        0.079,
        "Each pair becomes one report. Opposite scores cancel within a pair.",
        ha="center",
        color=MUTED,
        fontsize=10.6,
    )


def paths(fig, data):
    points = [(0.25, 0.775), (0.411, 0.325), (0.089, 0.325)]
    ax = fig.add_axes((0, 0, 1, 1), xlim=(0, 1), ylim=(0, 1))
    ax.axis("off")
    for i, (x, y) in enumerate(points):
        dest = points[(i + 1) % 3]
        ax.add_patch(
            FancyArrowPatch(
                (x, y),
                dest,
                arrowstyle="-|>",
                connectionstyle="arc3,rad=-.18",
                lw=3.3,
                mutation_scale=15,
                shrinkA=19,
                shrinkB=19,
                color=TEAL,
            )
        )
        ax.add_patch(
            FancyArrowPatch(
                dest,
                (x, y),
                arrowstyle="-|>",
                connectionstyle="arc3,rad=-.18",
                lw=1.1,
                mutation_scale=11,
                shrinkA=19,
                shrinkB=19,
                color=RUST,
            )
        )
        ax.scatter(x, y, s=1070, color=NAVY if i else RUST, zorder=3)
        ax.text(
            x,
            y,
            str(i),
            color="white",
            va="center",
            ha="center",
            size=14,
            weight="bold",
        )
    ax.text(
        0.25,
        0.925,
        "A biased walk on a ring",
        color=NAVY,
        size=11.6,
        ha="center",
        weight="bold",
    )
    ax.text(
        0.25, 0.119, "Clockwise  4/6", color=TEAL, size=11, ha="center", weight="bold"
    )
    ax.text(
        0.25, 0.049, "Reverse  1/6    ·    Stay  1/6", color=MUTED, size=10, ha="center"
    )
    ax2 = axes(fig, (0.568, 0.225, 0.383, 0.615))
    steps = range(6)
    ax2.plot(
        steps,
        [n * data["paths"]["full_kl"] / 5 for n in steps],
        color=TEAL,
        lw=2.5,
        marker="o",
    )
    ax2.plot(steps, [0] * 6, color=RUST, lw=2, marker="s")
    ax2.set(xlim=(-0.15, 5.15), ylim=(-0.2, 4), xticks=range(6), yticks=range(5))
    ax2.set_xlabel("Number of steps", color=NAVY, labelpad=7)
    ax2.text(0, 3.3, "Full path", color=TEAL, weight="bold", fontsize=10)
    ax2.text(1.45, 0.315, "Binary report", color=RUST, weight="bold", fontsize=10)
    ax.text(
        0.752,
        0.925,
        "Path divergence in nats",
        color=NAVY,
        size=11.5,
        ha="center",
        weight="bold",
    )


def choice(fig, data):
    ax = axes(fig, (0.118, 0.19, 0.802, 0.713))
    ax.set(xlim=(-0.116, 1.12), ylim=(-0.045, 1.05))
    for row, name, color in zip(data["choices"], ("A", "B"), (TEAL, RUST), strict=True):
        values = [row["fine"], row["coarse"]]
        ax.plot([0, 1], values, color=color, lw=2.7, marker="o", markersize=8)
        for x, v in enumerate(values):
            ax.text(
                x + (0.041 if name == "B" and x else 0),
                v + 0.063,
                f"{name}    {v:.3f}",
                color=color,
                weight="bold",
                ha="center",
                size=11,
            )
    ax.set_xticks([0, 1], ["Three outcomes", "Two reports"])
    ax.text(0.54, 0.78, "Lower is preferred", color=NAVY, weight="bold", ha="center")
    ax.text(
        0.54,
        0.691,
        "Both actions use the same grouping.",
        color=MUTED,
        ha="center",
        size=10,
    )
    fig.text(
        0.044,
        0.954,
        "Expected free energy in nats",
        color=NAVY,
        weight="bold",
        fontsize=12,
    )
    fig.text(
        0.5,
        0.043,
        "Lines connect the same action across two reporting schemes.",
        color=MUTED,
        ha="center",
        fontsize=10.4,
    )


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true")
    opts = cli.parse_args()
    data = witness()
    outputs = {}
    for name, draw in (
        ("flow", flow),
        ("fisher", score),
        ("paths", paths),
        ("choice", choice),
    ):
        fig = plt.figure(figsize=(8, 4.56), dpi=250)
        try:
            draw(fig, data)
            fig.canvas.draw()
            outputs[ASSETS / f"atlas-{name}.png"] = _encode_png_rgb(
                2000, 1140, bytes(fig.canvas.buffer_rgba())
            )
        finally:
            plt.close(fig)
    files = [
        HERE / n
        for n in (
            "GaussianFlow.lean",
            "ObservationLoss.lean",
            "test-flow-mixture.mjs",
            "test-observation-loss.mjs",
            "atlas.py",
        )
    ]

    def digest(buf):
        return hashlib.sha256(buf).hexdigest()

    data["sources"] = {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in files}
    data["images"] = {p.name: digest(value) for p, value in outputs.items()}
    # Keep half-unit checkpoints from the actual 301 plotted samples.
    data["flow"] = data["flow"][::50]
    outputs[HERE / "atlas.json"] = (
        json.dumps(data, indent=2, sort_keys=True) + "\n"
    ).encode()
    for path, content in outputs.items():
        if opts.check:
            if path.read_bytes() != content:
                raise SystemExit(f"Stale mathematical abstract data in {path.name}")
        else:
            path.write_bytes(content)
        print(path.name, digest(content))


if __name__ == "__main__":
    main()
