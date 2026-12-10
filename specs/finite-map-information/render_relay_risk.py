"""Render exact binary relay decision risks for the manuscript and offline explorer."""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from string import Template

import matplotlib
from matplotlib.figure import Figure
from matplotlib.ticker import PercentFormatter

from fep_formal.methods import finite_channel_decision_value
from fep_formal.methods.visualization import svg_bytes

HERE = Path(__file__).resolve().parent
COUNTS = ((4, 1), (1, 4))
ZERO_ONE = ((0, 1), (1, 0))
PROBABILITIES = tuple(Fraction(k, 8) for k in range(9))
DEPTHS = range(7)
DEFAULT_P, DEFAULT_N = Fraction(3, 4), 1


@dataclass(frozen=True)
class RelayStage:
    crossover: Fraction
    risk: Fraction
    follow_risk: Fraction
    rule: str


def trajectory(p: Fraction) -> list[RelayStage]:
    """Iterate independent relays by passing each output count table to the next."""
    keep, flip = p.denominator - p.numerator, p.numerator
    relay = ((keep, flip), (flip, keep))
    counts = COUNTS
    stages = []
    for n in DEPTHS:
        channel = ((1, 0), (0, 1)) if n == 0 else relay
        decision = finite_channel_decision_value(counts, ZERO_ONE, channel)
        counts = decision.output_counts
        mass = decision.total_count * decision.channel_denominator
        follow = Fraction(counts[0][1] + counts[1][0], mass)
        # Even minus odd flip parity has expectation (1-2p)^n. The original
        # observation is wrong 1/5 of the time and the relays act independently.
        q = (1 - (1 - 2 * p) ** n) / 2
        direct = (1 + 3 * q) / 5
        optimal = min(direct, 1 - direct)
        if decision.channel_risk != optimal or follow != direct:
            raise ValueError(f"Parity and count-table risks disagree at p={p}, n={n}")
        rule = {
            ((0,), (1,)): "Follow the output",
            ((1,), (0,)): "Reverse the output",
            ((0, 1), (0, 1)): "Either class is optimal",
        }[decision.optimal_actions_by_output]
        stages.append(RelayStage(q, decision.channel_risk, follow, rule))
    return stages


def figure(series: dict[Fraction, list[RelayStage]]) -> bytes:
    title = "How repeated relays change classification error"
    with matplotlib.rc_context(
        {
            "svg.hashsalt": "fep-relay-risk",
            "svg.fonttype": "none",
            "font.size": 10,
        }
    ):
        fig = Figure(figsize=(8.4, 4.45), facecolor="white")
        fig.text(0.04, 0.93, title, fontsize=16.5, color="#172d39")
        fig.text(
            0.04,
            0.855,
            "Each relay independently flips its input with probability p.",
            color="#374d58",
        )
        left = fig.add_axes((0.09, 0.26, 0.39, 0.44))
        right = fig.add_axes((0.595, 0.26, 0.365, 0.44))
        colors = ("#535e6a", "#007060", "#326a9a", "#a15b26")
        for p, label, marker, color in zip(
            (Fraction(0), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2)),
            ("0 or 1", "1/8 or 7/8", "1/4 or 3/4", "1/2"),
            ("o", "s", "^", "D"),
            colors,
            strict=True,
        ):
            left.plot(
                DEPTHS,
                [float(s.risk) for s in series[p]],
                label=label,
                color=color,
                marker=marker,
                markersize=4.3,
                linewidth=1.6,
            )
        left.set_title("Best decision at each depth", loc="left", fontsize=11.5, pad=10)
        left.set_ylabel("Error probability")
        left.set_ylim(0.17, 0.535)
        left.set_yticks([0.2, 0.3, 0.4, 0.5])
        left.legend(
            loc="upper left",
            bbox_to_anchor=(-0.06, -0.235),
            ncols=2,
            title="Flip probability p",
            frameon=False,
            fontsize=9,
            title_fontsize=9,
        )
        stages = series[DEFAULT_P]
        right.plot(
            DEPTHS,
            [float(s.follow_risk) for s in stages],
            label="Always follow",
            color=colors[3],
            linestyle="--",
            marker="D",
            markersize=5,
            linewidth=1.5,
        )
        right.plot(
            DEPTHS,
            [float(s.risk) for s in stages],
            label="Choose optimally",
            color=colors[2],
            marker="o",
            markersize=3.8,
            linewidth=1.8,
        )
        right.set_title(
            "Following or reversing at p = 3/4", loc="left", fontsize=11.5, pad=10
        )
        right.set_ylim(0.17, 0.70)
        right.set_yticks([0.2, 0.3, 0.4, 0.5, 0.6, 0.7])
        right.legend(
            loc="upper left", bbox_to_anchor=(-0.07, -0.235), frameon=False, fontsize=9
        )
        for ax in (left, right):
            ax.set_xticks(DEPTHS)
            ax.set_xlabel("Number of relays")
            ax.set_axisbelow(True)
            ax.grid(axis="y", color="#d9e0e2", linewidth=0.75)
            ax.tick_params(axis="both", length=0, pad=4)
            ax.spines[["top", "right"]].set_visible(False)
            ax.spines[["left", "bottom"]].set_color("#a7b8bc")
            ax.yaxis.set_major_formatter(PercentFormatter(1, decimals=0))
        return svg_bytes(
            fig,
            title,
            "Binary input counts are (4,1) and (1,4). At flip probabilities p and 1-p, "
            "optimal error is identical at every relay depth. For p=3/4 after one relay, "
            "following the label errs 65% of the time and reversing it errs 35%. After "
            "two relays, following is optimal with error 42.5%. At p=0 or 1 the optimum "
            "remains 20%; at p=1/2 one relay suffices to reach 50%.",
        )


def chart_rows(stages: list[RelayStage]) -> str:
    return "".join(
        f'<tr{" class=selected" if n == DEFAULT_N else ""}><th scope="row">{n}</th>'
        f"<td>{s.crossover}</td><td>{s.risk}</td><td>{s.follow_risk}</td><td>{s.rule}</td></tr>"
        for n, s in enumerate(stages)
    )


def render() -> dict[str, bytes]:
    series = {p: trajectory(p) for p in PROBABILITIES}
    records = {
        str(p): [
            {
                "crossover": str(s.crossover),
                "risk": str(s.risk),
                "follow": str(s.follow_risk),
                "riskPercent": float(100 * s.risk),
                "followPercent": float(100 * s.follow_risk),
                "rule": s.rule,
            }
            for s in stages
        ]
        for p, stages in series.items()
    }
    options = "".join(
        f'<option value="{p}"{" selected" if p == DEFAULT_P else ""}>{p}</option>'
        for p in PROBABILITIES
    )
    stages = series[DEFAULT_P]
    current = stages[DEFAULT_N]
    page = Template(
        (HERE / "relay-risk.html.in").read_text(encoding="utf-8")
    ).substitute(
        options=options,
        depth=DEFAULT_N,
        max_depth=DEPTHS[-1],
        current_risk=current.risk,
        current_follow=current.follow_risk,
        current_rule=current.rule,
        current_q=current.crossover,
        table=chart_rows(stages),
        data=json.dumps(records, separators=(",", ":")),
    )
    return {"relay-risk.svg": figure(series), "relay-risk.html": page.encode()}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="detect drift without writing files"
    )
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    if not args.check:
        args.output_dir.mkdir(parents=True, exist_ok=True)
    stale = []
    for name, content in render().items():
        path = args.output_dir / name
        if args.check:
            if not path.is_file() or path.read_bytes() != content:
                stale.append(name)
        else:
            path.write_bytes(content)
    if stale:
        print("Missing or stale: " + ", ".join(stale))
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
