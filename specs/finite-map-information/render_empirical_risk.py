"""Render exact contributions to two empirical risks under the same finite joint law."""

from __future__ import annotations

import argparse
from fractions import Fraction
from pathlib import Path

import matplotlib
from matplotlib.figure import Figure

from fep_formal.methods import finite_channel_decision_value, finite_decision_value
from fep_formal.methods.visualization import svg_bytes

HERE = Path(__file__).resolve().parent
COUNTS = ((3, 1, 0), (1, 3, 0), (1, 1, 0), (0, 0, 0))
LOSSES = ((0, 1), (1, 0), (1, 1))
CLASSES = ("A", "B", "C")
POLICIES = ((0, 0, 0, 0), (0, 1, 0, 0))


def empirical_losses() -> tuple[list[list[int]], list[list[int]]]:
    """Score the ten individual cases and check totals and ties with the public methods."""
    rows = [[c for c, count in enumerate(row) for _ in range(count)] for row in COUNTS]
    contributions = [
        [sum(LOSSES[c][policy[i]] for c in row) for i, row in enumerate(rows)]
        for policy in POLICIES
    ]
    mass = sum(map(len, rows))
    identity = [[int(i == j) for j in range(len(rows))] for i in range(len(rows))]
    direct = finite_decision_value(COUNTS, LOSSES)
    observed = finite_channel_decision_value(COUNTS, LOSSES, identity)
    fixed, fine = map(sum, contributions)
    if (
        (mass, fixed, fine) != (10, 5, 3)
        or (direct.total_count, direct.fixed_loss_sum, direct.observed_loss_sum)
        != (mass, fixed, fine)
        or observed.optimal_actions_by_output != ((0,), (1,), (0, 1), (0, 1))
        or observed.channel_risk != Fraction(fine, mass)
        or direct.gain != Fraction(fixed - fine, mass)
    ):
        raise ValueError(
            "Empirical case losses and public decision-value results disagree"
        )
    return rows, contributions


def render() -> bytes:
    rows, contributions = empirical_losses()
    ink, muted, error = "#193341", "#485f68", "#994d22"
    title = "How observing the row saves two errors"
    with matplotlib.rc_context(
        {"svg.hashsalt": "fep-empirical-risk", "svg.fonttype": "none", "font.size": 10}
    ):
        fig = Figure(figsize=(8.5, 4.55), facecolor="white")
        grid = fig.add_axes((0.025, 0.02, 0.95, 0.97))
        grid.set(xlim=(0, 100), ylim=(0, 100))
        grid.set_axis_off()

        def label(x, y, text, *, size=10, color=ink, align="left"):
            grid.text(x, y, text, color=color, fontsize=size, ha=align, va="center")

        label(1, 93, title, size=17)
        label(
            1,
            84,
            "Each circle is one case, labeled by true class. Filled circles cost 1. Open circles cost 0.",
            color=muted,
        )
        label(1, 69, "Input row", size=11)
        label(22, 69, "Always report A", size=12)
        label(48.5, 69, "Errors", size=10, align="right")
        label(54, 69, "Choose per row", size=12)
        label(98.5, 69, "Errors", size=10, align="right")
        grid.plot([1, 99], [64, 64], color="#9fb0b3", linewidth=0.8)
        for i, row in enumerate(rows):
            y = 57 - 10 * i
            label(1, y, ("0", "1", "2 · tie", "3 · empty")[i])
            for k, policy in enumerate(POLICIES):
                first_x = (24, 72)[k]
                action = policy[i]
                if k:
                    label(54, y, f"Report {CLASSES[action]}", size=9.5)
                if not row:
                    label(first_x, y, "—", align="center", color=muted)
                for j, cls in enumerate(row):
                    x = first_x + 5.1 * j
                    wrong = bool(LOSSES[cls][action])
                    grid.scatter(
                        [x],
                        [y],
                        s=205,
                        facecolors=error if wrong else "white",
                        edgecolors=error if wrong else "#738a91",
                        linewidths=1.15,
                    )
                    label(
                        x,
                        y,
                        CLASSES[cls],
                        size=9,
                        color="white" if wrong else muted,
                        align="center",
                    )
                label((47.3, 97.3)[k], y, str(contributions[k][i]), align="right")
        grid.plot([1, 99], [21, 21], color="#9fb0b3", linewidth=0.8)
        label(1, 14.5, "Risk per case", size=11)
        mass = sum(map(len, rows))
        for x, costs in zip((47.3, 97.3), contributions, strict=True):
            label(x, 14.5, f"{sum(costs)}/{mass}", size=15, align="right")
        label(
            1,
            4.8,
            "Class C has zero cases and costs 1 under either action. Rows 2 and 3 tie under both actions.",
            size=9.2,
            color=muted,
        )
        return svg_bytes(
            fig,
            title,
            "Of ten cases the first row has three A and one B, the second one A and three B, "
            "the third one of each, and the last is empty. Reporting A always gives row "
            "losses 1, 3, 1, 0. Reporting A, B, A, A gives 1, 1, 1, 0. Both actions "
            "achieve one error on the third row and zero errors on the last. The empirical "
            "risks are 5/10 and 3/10. Class C has zero observed cases and loss one either way.",
        )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    path = args.output_dir / "empirical-risk.svg"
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
