"""Plot certified deficiency intervals and the cost of stopping an erasure experiment."""

from __future__ import annotations

import argparse
from fractions import Fraction
from pathlib import Path

import matplotlib
from matplotlib.figure import Figure

from fep_formal.methods import (
    ChannelDeficiencyIntervalCertificate,
    channel_deficiency_bounds,
    check_channel_deficiency,
    check_channel_separation,
)
from fep_formal.methods.visualization import svg_bytes

HERE = Path(__file__).resolve().parent
INTERVAL = HERE / "rectangular-deficiency-interval.json"
INK = "#173744"
TEAL = "#096b61"
RUST = "#964625"
GRID = "#dbe4e1"
HALF = Fraction(1, 2)


def paid_losses(
    e0: Fraction,
    e1: Fraction,
    price: Fraction,
    horizon: int,
    *,
    buy_after_reveal: bool = False,
) -> tuple[Fraction, Fraction]:
    """Return error and expected fees for a fair bit and a fixed cap on paid readings."""
    if not 0 <= e0 <= 1 or not 0 <= e1 <= 1 or price < 0 or horizon < 0:
        raise ValueError(
            "erasure rates must be probabilities; fees and horizon must be nonnegative"
        )
    error = HALF * min(e0**horizon, e1**horizon)
    purchases = (
        Fraction(horizon)
        if buy_after_reveal
        else sum(((e0**k + e1**k) / 2 for k in range(horizon)), Fraction(0))
    )
    return error, price * purchases


def trim_axes(ax) -> None:
    ax.set_axisbelow(True)
    ax.spines[["right", "top"]].set_visible(False)
    ax.spines[["left", "bottom"]].set_color("#81969a")
    ax.tick_params(pad=4, length=0, colors=INK)


def purchase_figure() -> bytes:
    title = "When is one more reading worth its fee?"
    fig = Figure(figsize=(9.4, 4.45), facecolor="white")
    fig.text(0.045, 0.925, title, color=INK, fontsize=17)
    fig.text(
        0.045,
        0.844,
        "A fair bit. A wrong report costs one. A visible bit can always be reported correctly.",
        color=INK,
    )
    left = fig.add_axes((0.085, 0.225, 0.375, 0.40))
    right = fig.add_axes((0.60, 0.225, 0.365, 0.40))
    left.set_title("Equal erasure rates", loc="left", size=12, pad=28, color=INK)
    right.set_title("Truth-dependent erasures", loc="left", size=12, pad=28, color=INK)
    left.text(
        0,
        1.05,
        "Erasure 1/2, fee 1/8, at most three readings",
        transform=left.transAxes,
        fontsize=9.7,
        color=INK,
    )
    right.text(
        0,
        1.05,
        "Erasure 1/4 or 3/4, at most four readings",
        transform=right.transAxes,
        fontsize=9.7,
        color=INK,
    )
    policies = [
        paid_losses(HALF, HALF, Fraction(1, 8), 0),
        paid_losses(HALF, HALF, Fraction(1, 8), 3, buy_after_reveal=True),
        paid_losses(HALF, HALF, Fraction(1, 8), 3),
    ]
    xs = range(len(policies))
    errors, fees = zip(*policies, strict=True)
    left.bar(
        xs, list(map(float, errors)), width=0.55, color=TEAL, label="Guessing error"
    )
    left.bar(
        xs,
        list(map(float, fees)),
        bottom=list(map(float, errors)),
        width=0.55,
        color="#c5824c",
        label="Expected fees",
    )
    for x, (error, fee) in enumerate(policies):
        total = error + fee
        left.text(
            x,
            float(total) + 0.012,
            str(total),
            ha="center",
            va="bottom",
            color=INK,
            fontsize=10,
        )
    left.set_xticks(xs, ["Stop now", "Buy all three", "Stop at\nfirst reveal"])
    left.set_ylim(0, 0.57)
    left.set_yticks([0, 0.25, 0.5], ["0", "1/4", "1/2"])
    left.set_ylabel("Expected total loss", color=INK)
    left.legend(
        loc="upper center",
        bbox_to_anchor=(0.5, -0.30),
        frameon=False,
        ncols=2,
        handlelength=1,
        handletextpad=0.4,
        columnspacing=0.9,
        fontsize=9,
    )
    e0, e1 = Fraction(1, 4), Fraction(3, 4)
    price = Fraction(1, 16)
    benefits = []
    for k in range(4):
        blank_mass = (e0**k + e1**k) / 2
        present = paid_losses(e0, e1, price, k)[0]
        after = paid_losses(e0, e1, price, k + 1)[0]
        benefits.append((present - after) / blank_mass)
    right.plot(
        range(4), list(map(float, benefits)), "o-", color=TEAL, linewidth=2.1, zorder=3
    )
    right.axhline(float(price), color=RUST, linestyle="--", linewidth=1.8, zorder=2)
    label_offsets = ((9, -1), (2, 7), (2, 7), (0, 14))
    for k, (benefit, offset) in enumerate(zip(benefits, label_offsets, strict=True)):
        right.annotate(
            str(benefit),
            (k, float(benefit)),
            xytext=offset,
            textcoords="offset points",
            size=9.5,
            ha="left" if k == 0 else "center",
            color=INK,
        )
    right.set_xlim(-0.1, 3.18)
    right.set_ylim(0, 0.405)
    right.set_xticks(range(4))
    right.set_yticks([0, 0.125, 0.25, 0.375], ["0", "1/8", "1/4", "3/8"])
    right.set_xlabel("Blank readings already seen", color=INK)
    right.set_ylabel("Expected error saved\nby one more reading", color=INK)
    fig.text(0.60, 0.067, "Dashed line   ·   Fee of 1/16", color=RUST, size=9.6)
    for ax in (left, right):
        trim_axes(ax)
        ax.grid(axis="y", color=GRID, linewidth=0.7)
    return svg_bytes(
        fig,
        title,
        "With half-erasure readings priced at 1/8, stopping now costs 1/2, buying all three costs 7/16, "
        "and buying until the first reveal or the third trial costs 9/32. When the bit-zero and bit-one "
        "erasure probabilities are 1/4 and 3/4, the conditional error saved by one more reading after "
        "0, 1, 2 and 3 blanks is 3/8, 3/16, 3/40 and 3/112. A price of 1/16 exceeds the fourth saving.",
    )


def interval_figure() -> bytes:
    cert = ChannelDeficiencyIntervalCertificate.from_json(INTERVAL.read_bytes())
    budgets = (0, 12, 15)
    runs = [
        channel_deficiency_bounds(cert.source, cert.target, max_pivots=n)
        for n in budgets
    ]
    if (runs[1].lower_bound, runs[1].upper_bound) != (
        cert.lower_bound,
        cert.upper_bound,
    ):
        raise ValueError("the 12-pivot result differs from the saved interval")
    bounds = check_channel_deficiency(
        cert.source, cert.target, cert.postprocessor, cert.payoffs
    )
    scores = check_channel_separation(cert.source, cert.target, cert.payoffs)
    mean_range = Fraction(
        sum(max(row) - min(row) for row in cert.payoffs), len(cert.payoffs)
    )
    title = "What can a limited search certify?"
    fig = Figure(figsize=(9.4, 4.18), facecolor="white")
    fig.text(0.04, 0.923, title, fontsize=17, color=INK)
    fig.text(
        0.04,
        0.836,
        "Three inputs, two source outputs and a target that reports the input. Each row shows one pivot budget.",
        color=INK,
    )
    ax = fig.add_axes((0.14, 0.22, 0.40, 0.45))
    ax.set_title("Certified interval", loc="left", color=INK, fontsize=12, pad=11)
    for i, result in enumerate(runs):
        low, high = result.lower_bound, result.upper_bound
        y = 2 - i
        if low == high:
            ax.plot(float(low), y, marker="D", color=TEAL, markersize=7)
            ax.text(
                float(low),
                y + 0.17,
                str(low),
                ha="center",
                va="bottom",
                color=INK,
                fontsize=10.2,
            )
        else:
            ax.hlines(y, float(low), float(high), color=TEAL, linewidth=3)
            ax.plot(
                [float(low), float(high)],
                [y, y],
                "|",
                color=TEAL,
                markersize=13,
                markeredgewidth=2.2,
            )
            for end in (low, high):
                ax.text(
                    float(end),
                    y + 0.16,
                    str(end),
                    ha="center",
                    va="bottom",
                    color=INK,
                    fontsize=10.2,
                )
    ax.set_xlim(-0.045, 1.045)
    ax.set_ylim(-0.48, 2.56)
    ax.set_yticks([2, 1, 0], labels=[f"{n} pivots" for n in budgets])
    ax.set_xticks([0, 0.25, 0.5, 0.75, 1], labels=["0", "1/4", "1/2", "3/4", "1"])
    ax.set_xlabel("Minimum worst-row distance", color=INK)
    ax.grid(axis="x", color=GRID, linewidth=0.7)
    trim_axes(ax)
    fig.text(
        0.605,
        0.66,
        "Replay the 12-pivot certificate",
        size=12.5,
        weight="bold",
        color=INK,
    )
    fig.text(0.605, 0.516, "Payoff lower bound", size=11, weight="bold", color=RUST)
    fig.text(
        0.605,
        0.398,
        f"Target score {scores.target_score}, best source score {scores.source_bound}.\nMean row range {mean_range}, so the lower bound is {bounds.lower_bound}.",
        size=10.4,
        linespacing=1.45,
        color=INK,
    )
    fig.text(0.605, 0.27, "Simulator upper bound", size=11, weight="bold", color=TEAL)
    fig.text(
        0.605,
        0.14,
        "Row distances   "
        + ", ".join(map(str, bounds.row_distances))
        + f".\nLargest row distance   {bounds.upper_bound}.",
        size=10.4,
        linespacing=1.45,
        color=INK,
    )
    return svg_bytes(
        fig,
        title,
        "At pivot budgets zero, twelve and fifteen, the checked intervals are [0,1], [1/3,2/3] and [1/2,1/2]. "
        "The twelve-pivot certificate has target payoff 1, best source payoff 2/3, mean row range 1 "
        "and all three simulated row distances 2/3. The strict interval bounds the optimum without identifying it.",
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    with matplotlib.rc_context(
        {
            "svg.hashsalt": "fep-budgeted-decisions",
            "svg.fonttype": "none",
            "font.size": 10,
        }
    ):
        for name, render in (
            ("paid-observation-stopping.svg", purchase_figure),
            ("partial-deficiency.svg", interval_figure),
        ):
            path = args.output_dir / name
            data = render()
            if args.check:
                if not path.is_file() or data != path.read_bytes():
                    print(f"Missing or stale figure: {path}")
                    return 1
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
