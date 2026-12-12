"""Draw repeated erasure observations and approximate binary channel simulations."""

from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import product
from pathlib import Path

import matplotlib
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.figure import Figure
from matplotlib.patches import Rectangle

from fep_formal.methods.visualization import svg_bytes

HERE = Path(__file__).resolve().parent
BIT = (0, 1)
REPORTS = (0, None, 1)
HALF = Fraction(1, 2)
QUARTER = Fraction(1, 4)
INK = "#193341"
TEAL = "#006960"
RUST = "#9c3f22"


def paired_reports(*, independent: bool) -> tuple[list[list[Fraction]], Fraction]:
    """Marginal report-pair law and Bayes error from truth-indexed joint masses."""
    truth_masses = []
    for truth in BIT:
        single = {truth: HALF, None: HALF}
        matrix = []
        for first in REPORTS:
            first_mass = single.get(first, Fraction(0))
            row = []
            for second in REPORTS:
                second_mass = single.get(second, Fraction(0))
                pair = (
                    first_mass * second_mass
                    if independent
                    else first_mass * (first == second)
                )
                row.append(HALF * pair)
            matrix.append(row)
        truth_masses.append(matrix)
    left, right = truth_masses
    joint = [
        [a + b for a, b in zip(row0, row1, strict=True)]
        for row0, row1 in zip(left, right, strict=True)
    ]
    error = sum(
        (min(left[i][j], right[i][j]) for i, j in product(range(3), repeat=2)),
        Fraction(0),
    )
    return joint, error


def repeat_figure() -> bytes:
    title = "How often do both readings erase the bit?"
    fig = Figure(figsize=(8.4, 4.55), facecolor="white")
    fig.text(0.045, 0.92, title, fontsize=17, color=INK)
    fig.text(
        0.045,
        0.85,
        "Each reading erases a fair bit with probability 1/2. Cells give the joint report probabilities.",
        color=INK,
    )
    palette = LinearSegmentedColormap.from_list(
        "pair_mass", ["#f4f7f6", "#acd6ca", "#006960"]
    )
    tick_labels = ("0", "erase", "1")
    for i, (left, independent, heading) in enumerate(
        (
            (0.14, True, "Two independent erasures"),
            (0.585, False, "One reading copied twice"),
        )
    ):
        joint, error = paired_reports(independent=independent)
        ax = fig.add_axes((left, 0.27, 0.32, 0.45))
        ax.set_title(heading, fontsize=12, color=INK, pad=11)
        # Draw vector cells with report zero at the top left.
        edges = [j - 0.5 for j in range(len(REPORTS) + 1)]
        ax.pcolormesh(
            edges,
            edges,
            [[float(x) for x in row] for row in joint],
            cmap=palette,
            vmin=0,
            vmax=0.5,
            shading="flat",
        )
        ax.set_xlim(edges[0], edges[-1])
        ax.set_ylim(edges[-1], edges[0])
        ax.set_xticks(range(3), labels=tick_labels)
        ax.set_yticks(range(3), labels=tick_labels)
        ax.set_xlabel("Second report", color=INK)
        if i == 0:
            ax.set_ylabel("First report", color=INK)
        ax.tick_params(length=0, pad=4, colors=INK)
        ax.spines[:].set_visible(False)
        for r, c in product(range(3), repeat=2):
            mass = joint[r][c]
            ax.text(
                c,
                r,
                str(mass),
                ha="center",
                va="center",
                fontsize=12,
                color="white" if mass == HALF else INK,
            )
        for edge in (0.5, 1.5):
            ax.axvline(edge, color="white", linewidth=1.5)
            ax.axhline(edge, color="white", linewidth=1.5)
        ax.add_patch(
            Rectangle(
                (0.5, 0.5), 1, 1, fill=False, linewidth=2.1, edgecolor=RUST, zorder=4
            )
        )
        fig.text(
            left + 0.16,
            0.09,
            f"Minimum error   {error}",
            ha="center",
            fontsize=13,
            weight="bold",
            color=INK,
        )
    return svg_bytes(
        fig,
        title,
        "The first and second reports each take values 0, erase or 1. Only the outlined double-erasure cell leaves the bit unknown. "
        "Independent erasures give that cell probability 1/4 and minimum error 1/8. Copying one reading gives it probability 1/2 and minimum error 1/4.",
    )


def simulation_bounds(
    source: Fraction, target: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """An explicit relay and matching TV upper/payoff lower bounds, for oriented crossovers."""
    if not 0 <= source <= HALF or not 0 <= target <= HALF:
        raise ValueError("orient both crossovers in [0, 1/2]")
    relay = (target - source) / (1 - 2 * source) if source < target else Fraction(0)
    # The two conditional output laws are Bernoulli. Compute each row's
    # total variation after composing with the chosen symmetric relay.
    tv_rows = []
    for truth in BIT:
        source_one = source if truth == 0 else 1 - source
        simulated_one = (1 - source_one) * relay + source_one * (1 - relay)
        target_one = target if truth == 0 else 1 - target
        tv_rows.append(abs(simulated_one - target_one))
    upper = max(tv_rows)
    lower = max(Fraction(0), (1 - target) - (1 - source))
    if lower != upper:
        raise ValueError("Simulation and correct-guessing payoff give different bounds")
    return relay, lower, upper


def deficiency_figure() -> bytes:
    title = "How closely can one binary sensor simulate another?"
    fig = Figure(figsize=(8.4, 4.3), facecolor="white")
    fig.text(0.045, 0.91, title, fontsize=17, color=INK)
    fig.text(
        0.045,
        0.83,
        "One sensor flips a bit with probability 1/4. The other has crossover p.",
        color=INK,
    )
    ax = fig.add_axes((0.11, 0.19, 0.43, 0.53))
    steps = [Fraction(i, 64) for i in range(33)]
    xs = list(map(float, steps))
    forward = [float(simulation_bounds(p, QUARTER)[2]) for p in steps]
    reverse = [float(simulation_bounds(QUARTER, p)[2]) for p in steps]
    ax.plot(xs, forward, color=TEAL, linewidth=2.7, zorder=3)
    ax.plot(xs, reverse, color=RUST, linewidth=2.5, linestyle="--", zorder=3)
    marked = Fraction(3, 8)
    forward_gap = simulation_bounds(marked, QUARTER)[2]
    reverse_gap = simulation_bounds(QUARTER, marked)[2]
    ax.vlines(
        float(marked),
        0,
        float(forward_gap),
        colors="#72868a",
        linestyles=":",
        linewidth=1.2,
    )
    ax.plot(
        float(marked),
        float(forward_gap),
        marker="o",
        markersize=7,
        color=TEAL,
        zorder=4,
    )
    ax.plot(
        float(marked),
        float(reverse_gap),
        marker="s",
        markersize=6,
        color=RUST,
        zorder=4,
    )
    ax.set_xlim(-0.008, 0.51)
    ax.set_ylim(-0.012, 0.26)
    ax.set_xticks(
        [0, 0.125, 0.25, 0.375, 0.5], labels=["0", "1/8", "1/4", "3/8", "1/2"]
    )
    ax.set_yticks([0, 0.125, 0.25], labels=["0", "1/8", "1/4"])
    ax.grid(axis="y", color="#dbe4e3", linewidth=0.7)
    ax.spines[["right", "top"]].set_visible(False)
    ax.spines[["left", "bottom"]].set_color("#8fa0a2")
    ax.set_xlabel("Crossover p", color=INK)
    ax.set_ylabel("Minimum worst-row total variation", color=INK)
    ax.tick_params(length=0, pad=4, colors=INK)
    fig.text(
        0.605,
        0.65,
        "Simulate the quarter-flip target",
        fontsize=11.3,
        weight="bold",
        color=TEAL,
    )
    fig.text(
        0.605,
        0.485,
        f"The solid curve is max(p − 1/4, 0).\nAt p = 3/8 the circle marks {forward_gap}.",
        fontsize=10,
        linespacing=1.6,
        color=INK,
    )
    fig.text(
        0.605,
        0.35,
        "Use the quarter-flip source",
        fontsize=11.3,
        weight="bold",
        color=RUST,
    )
    fig.text(
        0.605,
        0.185,
        f"The dashed curve is max(1/4 − p, 0).\nAt p = 3/8 the square marks {reverse_gap}.",
        fontsize=10,
        linespacing=1.6,
        color=INK,
    )
    return svg_bytes(
        fig,
        title,
        "For crossover p between 0 and 1/2, simulating the quarter-flip target costs max(p − 1/4, 0) in worst-row total variation. "
        "In reverse it costs max(1/4 − p, 0). At p = 3/8 the directed distances are 1/8 and zero.",
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    with matplotlib.rc_context(
        {
            "svg.hashsalt": "fep-sensor-experiments",
            "svg.fonttype": "none",
            "font.size": 10,
        }
    ):
        for filename, render in (
            ("repeated-erasure.svg", repeat_figure),
            ("directed-deficiency.svg", deficiency_figure),
        ):
            path = args.output_dir / filename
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
