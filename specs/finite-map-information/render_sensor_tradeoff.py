"""Compare exact risks of two complementary sensors under weighted bit errors."""

from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import product
from pathlib import Path

import matplotlib
from matplotlib.figure import Figure

from fep_formal.methods import finite_channel_decision_value
from fep_formal.methods.visualization import svg_bytes

HERE = Path(__file__).resolve().parent
PAIRS = tuple(product((0, 1), repeat=2))
# The four equally likely inputs identify four different true classes. Each
# deterministic sensor retains one coordinate of that input.
COUNTS = tuple(tuple(int(pair == true) for true in PAIRS) for pair in PAIRS)
SENSORS = tuple(
    tuple(tuple(int(pair[bit] == signal) for signal in (0, 1)) for pair in PAIRS)
    for bit in (0, 1)
)


def risks(weight: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """Expected loss when sensing the first bit, the second bit, or neither."""
    a, scale = weight.as_integer_ratio()
    losses = tuple(
        tuple(
            a * (true[0] != guess[0]) + (scale - a) * (true[1] != guess[1])
            for guess in PAIRS
        )
        for true in PAIRS
    )
    first, second = (
        finite_channel_decision_value(COUNTS, losses, sensor) for sensor in SENSORS
    )
    result = (
        first.channel_risk / scale,
        second.channel_risk / scale,
        Fraction(first.fixed_loss_sum, scale * first.total_count),
    )
    # The unobserved coordinate is an independent fair bit. Its loss weight
    # times its 1/2 mistake probability gives the risk without optimization.
    if result != ((1 - weight) / 2, weight / 2, Fraction(1, 2)):
        raise ValueError(f"Channel result disagrees with fair-bit risk at λ={weight}")
    return result


def render() -> bytes:
    weights = tuple(Fraction(i, 40) for i in range(41))
    first, second, blind = zip(*(risks(w) for w in weights), strict=True)
    x = list(map(float, weights))
    title = "Which bit should the sensor reveal?"
    navy, green, amber = "#172f39", "#086454", "#93521d"
    with matplotlib.rc_context(
        {"svg.hashsalt": "fep-sensor-tradeoff", "svg.fonttype": "none", "font.size": 11}
    ):
        fig = Figure(figsize=(7.65, 4.5), facecolor="white")
        fig.text(0.055, 0.92, title, fontsize=17, color=navy)
        fig.text(
            0.055,
            0.84,
            "Four equally likely pairs. Bit errors cost λ and 1−λ, respectively.",
            color=navy,
        )
        ax = fig.add_axes((0.13, 0.185, 0.83, 0.48))
        ax.plot(
            x,
            list(map(float, first)),
            color=green,
            linewidth=2.5,
            label="Sense first bit",
        )
        ax.plot(
            x,
            list(map(float, second)),
            color=amber,
            linewidth=2.3,
            linestyle=(0, (5, 2)),
            label="Sense second bit",
        )
        ax.plot(
            x,
            list(map(float, blind)),
            color="#526674",
            linewidth=1.6,
            linestyle=(0, (1.2, 1.8)),
            label="No sensor",
        )
        ax.set_axisbelow(True)
        ax.grid(axis="y", color="#d8e0e0", linewidth=0.7)
        ax.spines[["top", "right"]].set_visible(False)
        ax.spines[["left", "bottom"]].set_color("#acbabd")
        ax.tick_params(axis="both", length=0, pad=6)
        ax.set_xlim(0, 1)
        ax.set_ylim(-0.02, 0.535)
        ax.set_xticks([0, 0.25, 0.5, 0.75, 1], labels=["0", "¼", "½", "¾", "1"])
        ax.set_yticks([0, 0.125, 0.25, 0.375, 0.5], labels=["0", "⅛", "¼", "⅜", "½"])
        ax.set_xlabel("Loss weight λ for a wrong first bit", labelpad=7)
        ax.set_ylabel("Minimum expected loss", labelpad=6)
        ax.legend(
            loc="lower left",
            bbox_to_anchor=(-0.02, 1.02),
            ncols=3,
            frameon=False,
            fontsize=10,
            handlelength=2.6,
        )
        ax.plot([0.5], [0.25], marker="o", markersize=6, color=navy)
        ax.annotate(
            "Equal risk ¼",
            (0.5, 0.25),
            xytext=(0.5, 0.405),
            ha="center",
            va="center",
            color=navy,
            fontsize=10,
            arrowprops={"arrowstyle": "-", "color": navy, "linewidth": 0.8},
        )
        return svg_bytes(
            fig,
            title,
            "Errors in the first and second bits cost λ and 1−λ, respectively. "
            "Revealing the first bit gives risk (1−λ)/2 and revealing the second gives λ/2. "
            "Both risks are 1/4 at λ=1/2. A decision without either observation has risk 1/2 throughout.",
        )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    path = args.output_dir / "sensor-tradeoff.svg"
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
