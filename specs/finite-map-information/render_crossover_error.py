"""Render the minimum classification error for a symmetric binary channel."""

from __future__ import annotations

import argparse
from fractions import Fraction
from pathlib import Path

import matplotlib
from matplotlib.figure import Figure
from matplotlib.ticker import PercentFormatter

from fep_formal.methods import finite_map_value
from fep_formal.methods.visualization import svg_bytes

HERE = Path(__file__).resolve().parent
COUNTS = ((4, 1), (1, 4))
STEPS = 100
MARKED = (0, STEPS // 4, STEPS // 2, STEPS)


def channel_errors(keep: int, flip: int) -> tuple[Fraction, Fraction]:
    """Push the joint counts through the channel, then optimize the output decisions."""
    channel = ((keep, flip), (flip, keep))
    transformed = [
        [sum(COUNTS[x][c] * channel[x][y] for x in range(2)) for c in range(2)]
        for y in range(2)
    ]
    result = finite_map_value(transformed)
    mass = result.total_count
    observed = Fraction(mass - result.observed_success_count, mass)
    fixed = Fraction(mass - result.fixed_success_count, mass)

    # Check the plotted value against the closed form, independently of the
    # channel pushforward and finite_map_value's rowwise optimization.
    denominator = keep + flip
    formula = Fraction(2 * (denominator + 3 * min(keep, flip)), 10 * denominator)
    if observed != formula or fixed != Fraction(1, 2):
        raise ValueError(
            f"Risk mismatch at keep={keep}, flip={flip}: {observed}, {fixed}"
        )
    return observed, fixed


def render() -> bytes:
    title = "Classification error under a binary symmetric channel"
    observed, fixed = zip(
        *(channel_errors(STEPS - flip, flip) for flip in range(STEPS + 1)), strict=True
    )
    probability = [flip / STEPS for flip in range(STEPS + 1)]
    navy, green, muted = "#18323c", "#186550", "#596a77"
    with matplotlib.rc_context(
        {"svg.hashsalt": "fep-crossover-error", "svg.fonttype": "none", "font.size": 11}
    ):
        fig = Figure(figsize=(7.7, 4.45), facecolor="white")
        fig.text(0.055, 0.92, title, fontsize=16, color=navy)
        fig.text(
            0.055,
            0.85,
            "The two input labels have class counts (4, 1) and (1, 4).",
            color=navy,
        )
        ax = fig.add_axes((0.13, 0.29, 0.80, 0.43))
        ax.set_axisbelow(True)
        ax.grid(axis="y", color="#d6dfe1", linewidth=0.65)
        ax.spines[["top", "right"]].set_visible(False)
        ax.spines[["left", "bottom"]].set_color("#9ba8ac")
        ax.tick_params(axis="both", length=0, pad=5, labelcolor=navy)
        ax.set_xlim(-0.025, 1.025)
        ax.set_ylim(0, 0.575)
        ax.set_xticks([0, 0.25, 0.5, 0.75, 1], ["0", "¼", "½", "¾", "1"])
        ax.set_yticks([0, 0.1, 0.2, 0.3, 0.4, 0.5])
        ax.yaxis.set_major_formatter(PercentFormatter(1, decimals=0))
        ax.set_xlabel("Probability of flipping the input label", color=navy)
        ax.set_ylabel("Error probability", color=navy)
        ax.plot(
            probability,
            [float(p) for p in observed],
            color=green,
            linewidth=2.7,
            label="Optimal decision using the output",
            zorder=3,
        )
        ax.plot(
            probability,
            [float(p) for p in fixed],
            color=muted,
            linewidth=1.7,
            linestyle=(0, (4, 3)),
            label="No observation",
        )
        ax.legend(
            loc="lower left",
            bbox_to_anchor=(-0.02, 1.01),
            frameon=False,
            ncols=2,
            fontsize=10,
            handlelength=2.8,
        )
        for i in MARKED:
            x, y = probability[i], float(observed[i])
            ax.plot(x, y, marker="o", color=green, markersize=5.8, zorder=4)
            ax.annotate(
                f"{y:.0%}",
                (x, y),
                xytext=(0, -15 if i != STEPS // 2 else 6),
                textcoords="offset points",
                ha="center",
                color=green,
                fontsize=10,
            )
        fig.text(
            0.055,
            0.085,
            "At ½, the output is independent of the input. At 1, reversing the output label",
            color=navy,
            fontsize=10.5,
        )
        fig.text(
            0.055,
            0.035,
            "recovers the input and restores the original 20% error.",
            color=navy,
            fontsize=10.5,
        )
        description = (
            "Optimal classification error rises from 20% at zero flips to 35% at a "
            "one-quarter flip probability and 50% at one-half. It then falls to "
            "20% at a certain flip. Ignoring the observation gives 50% error throughout."
        )
        return svg_bytes(fig, title, description)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="compare the figure without writing"
    )
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    figure = render()
    path = args.output_dir / "crossover-error.svg"
    if args.check:
        if not path.is_file() or path.read_bytes() != figure:
            print(f"Missing or stale figure: {path}")
            return 1
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(figure)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
