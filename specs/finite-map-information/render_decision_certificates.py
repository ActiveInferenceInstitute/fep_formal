"""Reproduce finite-horizon erasure risks and a rectangular deficiency certificate."""

from __future__ import annotations

import argparse
from fractions import Fraction
from math import comb
from pathlib import Path

import matplotlib
from matplotlib.figure import Figure
from matplotlib.patches import Patch

from fep_formal.methods import (
    ChannelDeficiencyCertificate,
    check_channel_garbling,
    check_channel_separation,
)
from fep_formal.methods.visualization import svg_bytes

HERE = Path(__file__).resolve().parent
FIXTURE = HERE / "rectangular-deficiency.json"
INK = "#173541"
TEAL = "#046a61"
RUST = "#984322"
MUTED = "#526b72"


def read_count_laws(
    e: Fraction, n: int
) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
    """Distributions of the number of visible reports in n independent or copied readings."""
    if not 0 <= e <= 1 or n < 0:
        raise ValueError(
            "an erasure probability in [0,1] and a nonnegative horizon are required"
        )
    independent = tuple(comb(n, k) * (1 - e) ** k * e ** (n - k) for k in range(n + 1))
    if n == 0:
        return independent, (Fraction(1),)
    copied = (e, *(Fraction(0) for _ in range(n - 1)), 1 - e)
    return independent, copied


def horizon_figure() -> bytes:
    title = "Which readings still leave a fair guess?"
    fig = Figure(figsize=(9.3, 4.55), facecolor="white")
    fig.text(0.045, 0.925, title, fontsize=17, color=INK)
    fig.text(
        0.045,
        0.845,
        "A fair hidden bit. Each reading reveals it with probability 1/2 and otherwise erases.",
        color=INK,
    )
    horizons = range(6)
    independent, copied = zip(
        *(read_count_laws(Fraction(1, 2), n) for n in horizons), strict=True
    )
    risk_ax = fig.add_axes((0.10, 0.23, 0.36, 0.43))
    count_ax = fig.add_axes((0.60, 0.23, 0.355, 0.43))
    risk_ax.set_title(
        "Minimum guessing error", fontsize=12, loc="left", color=INK, pad=12
    )
    risk_ax.plot(
        horizons, [float(hist[0] / 2) for hist in copied], "s--", color=RUST, lw=2, ms=6
    )
    risk_ax.plot(
        horizons,
        [float(hist[0] / 2) for hist in independent],
        "o-",
        color=TEAL,
        lw=2.4,
        ms=5,
    )
    risk_ax.set_xticks(horizons)
    risk_ax.set_xlabel("Number of readings", color=INK)
    risk_ax.set_xlim(-0.12, 5.15)
    risk_ax.set_ylim(-0.02, 0.54)
    risk_ax.set_yticks([0, 0.125, 0.25, 0.375, 0.5], ["0", "1/8", "1/4", "3/8", "1/2"])
    count_ax.set_title(
        "Visible reports in three readings", fontsize=12, loc="left", color=INK, pad=12
    )
    for offset, values, color in (
        (-0.18, independent[3], TEAL),
        (0.18, copied[3], RUST),
    ):
        count_ax.bar(
            [k + offset for k in range(4)], values, width=0.31, color=color, zorder=3
        )
    count_ax.set_xticks(range(4))
    count_ax.set_xlabel("Number of visible reports", color=INK)
    count_ax.set_ylabel("Probability", color=INK)
    count_ax.set_ylim(0, 0.54)
    count_ax.set_yticks([0, 0.125, 0.25, 0.375, 0.5], ["0", "1/8", "1/4", "3/8", "1/2"])
    for ax in (risk_ax, count_ax):
        ax.grid(axis="y", color="#d4dedc", lw=0.7)
        ax.set_axisbelow(True)
        ax.spines[["right", "top"]].set_visible(False)
        ax.spines[["left", "bottom"]].set_color("#8b9d9f")
        ax.tick_params(length=0, pad=4, colors=INK)
    fig.legend(
        [Patch(facecolor=TEAL), Patch(facecolor=RUST)],
        ["Independent readings", "Copies of one reading"],
        loc="lower center",
        ncol=2,
        frameon=False,
        bbox_to_anchor=(0.5, 0.012),
    )
    return svg_bytes(
        fig,
        title,
        "With no reading both risks are 1/2. After one, two, three, four and five half-erasure readings, "
        "independent errors are 1/4, 1/8, 1/16, 1/32, 1/64. Copies give 1/4 at every positive horizon. "
        "At three readings, the numbers of visible reports 0, 1, 2 and 3 have probabilities "
        "1/8, 3/8, 3/8, 1/8 for independent draws and 1/2, 0, 0, 1/2 for copies.",
    )


def certificate_figure() -> bytes:
    cert = ChannelDeficiencyCertificate.from_json(FIXTURE.read_bytes())
    composition = check_channel_garbling(cert.source, cert.target, cert.postprocessor)
    rewards = check_channel_separation(cert.source, cert.target, cert.payoffs)
    target = tuple(
        tuple(Fraction(x, composition.target_denominator) for x in row)
        for row in cert.target
    )
    simulated = tuple(
        tuple(Fraction(x, composition.simulated_denominator) for x in row)
        for row in composition.simulated_counts
    )
    if len(target) != 2 or len(target[0]) != 3 or simulated[0] != simulated[1]:
        raise ValueError(
            "this paired-input chart requires one common simulated law on three reports"
        )
    if rewards.target_score - rewards.source_bound != cert.distance:
        raise ValueError(
            "the unit-range guessing payoff must certify the displayed gap"
        )
    title = "Two ways to certify the same simulation error"
    fig = Figure(figsize=(9.35, 4.1), facecolor="white")
    fig.text(0.035, 0.918, title, fontsize=17, color=INK)
    fig.text(
        0.035,
        0.833,
        "Two equally likely inputs. The source outputs a fair coin at either input. The target has three reports.",
        color=INK,
    )
    ax = fig.add_axes((0.155, 0.225, 0.365, 0.45))
    ax.set_title(
        "Conditional output probabilities", loc="left", color=INK, fontsize=12, pad=10
    )
    rows = (target[0], simulated[0], target[1])
    colors = ("#146c63", "#bfdacf", "#935433")
    for y, row in enumerate(rows):
        start = Fraction(0)
        for value, color in zip(row, colors, strict=True):
            if value:
                ax.barh(y, float(value), left=float(start), height=0.61, color=color)
                ax.text(
                    float(start + value / 2),
                    y,
                    str(value),
                    va="center",
                    ha="center",
                    color=INK if color == colors[1] else "white",
                    fontsize=10.5,
                )
            start += value
    ax.set_xlim(0, 1)
    ax.set_yticks(
        range(3), ["Target at 0", "Simulated\nat either input", "Target at 1"]
    )
    ax.set_xticks([])
    ax.invert_yaxis()
    ax.spines[:].set_visible(False)
    ax.tick_params(length=0, pad=5, colors=INK)
    ax.legend(
        [Patch(facecolor=c) for c in colors],
        ["Report A", "Report B", "Report C"],
        loc="upper center",
        bbox_to_anchor=(0.5, -0.09),
        frameon=False,
        ncol=3,
        columnspacing=0.7,
        handlelength=1.05,
        handletextpad=0.3,
        fontsize=9.5,
    )
    fig.text(
        0.61,
        0.65,
        "Upper bound from row distances",
        fontsize=12,
        weight="bold",
        color=TEAL,
    )
    fig.text(
        0.61,
        0.462,
        f"At either input, {cert.distance} of the mass must\nmove between reports A and C.",
        fontsize=10.5,
        color=INK,
        linespacing=1.55,
    )
    fig.text(
        0.61,
        0.332,
        "Lower bound from the payoff",
        fontsize=12,
        weight="bold",
        color=RUST,
    )
    fig.text(
        0.61,
        0.12,
        f"Target score  {rewards.target_score}\nBest source score  {rewards.source_bound}\nUnit-range payoff gap  {cert.distance}",
        fontsize=10.5,
        color=INK,
        linespacing=1.4,
    )
    return svg_bytes(
        fig,
        title,
        "The target puts probabilities (3/4, 1/4, 0) and (0, 1/4, 3/4) on reports A, B and C. "
        "The witnessed simulation has (3/8, 1/4, 3/8) at either input. Each row has total variation distance 3/8. "
        "The unit-range payoff scores 7/8 at the target and at most 1/2 at the source, forcing distance at least 3/8.",
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    with matplotlib.rc_context(
        {"svg.hashsalt": "fep-decision-certs", "svg.fonttype": "none", "font.size": 10}
    ):
        for name, render in (
            ("erasure-horizon.svg", horizon_figure),
            ("rectangular-certificate.svg", certificate_figure),
        ):
            path = args.output_dir / name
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
