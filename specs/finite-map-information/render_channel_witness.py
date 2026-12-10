"""Illustrate proposed postprocessors and the set of attainable binary channels."""

from __future__ import annotations

import argparse
from fractions import Fraction
from pathlib import Path
from string import Template

import matplotlib
from matplotlib.figure import Figure

from fep_formal.methods import (
    ChannelGarblingCheck,
    check_channel_garbling,
    check_channel_separation,
)
from fep_formal.methods.visualization import svg_bytes

HERE = Path(__file__).resolve().parent
SOURCE = ((3, 1, 0), (0, 2, 2))
TARGET = ((14, 10), (4, 20))
TICKETS = range(4)


def comparisons() -> list[ChannelGarblingCheck]:
    """Move tickets between the outputs of intermediate label zero."""
    return [
        check_channel_garbling(SOURCE, TARGET, ((j, 3 - j), (1, 2), (0, 3)))
        for j in TICKETS
    ]


def binary_region() -> bytes:
    """Map the square of binary reporting rules to its image under the 3/8 channel."""
    source = ((5, 3), (3, 5))
    target = ((3, 1), (1, 3))
    certificate = check_channel_separation(source, target, ((1, 0), (0, 1)))

    def point(q0: Fraction, q1: Fraction) -> tuple[Fraction, Fraction]:
        # q0 and q1 are the chances of reporting 1 given each source output.
        return (5 * q0 + 3 * q1) / 8, (3 * q0 + 5 * q1) / 8

    zero, one = Fraction(0), Fraction(1)
    vertices = [point(zero, zero), point(one, zero), point(one, one), point(zero, one)]
    u, v = zip(*vertices, strict=True)
    limit = max(y - x for x, y in vertices)
    if (one + limit) / 2 != certificate.source_bound:
        raise ValueError("Geometric contrast bound disagrees with the source payoff")
    title = "Which binary targets can this sensor simulate?"
    description = (
        "From a sensor with crossover 3/8, the achievable output-1 probabilities "
        "have vertices (0,0), (5/8,3/8), (1,1), and (3/8,5/8). A quarter-flip "
        "relay reaches (7/16,9/16). The quarter-flip target (1/4,3/4) lies "
        "above the supporting line v − u = 1/4. Its accuracy is 3/4 versus "
        "at most 5/8 for any source reporting rule under a uniform input prior."
    )
    ink, teal, copper = "#1e3542", "#146c63", "#993d20"
    with matplotlib.rc_context(
        {"svg.hashsalt": "fep-binary-region", "svg.fonttype": "none", "font.size": 10}
    ):
        fig = Figure(figsize=(8.8, 4.85), facecolor="white")
        fig.text(0.055, 0.925, title, size=17, color=ink)
        fig.text(
            0.055,
            0.862,
            "The source flips a fair input bit with probability 3/8.",
            color=ink,
        )
        ax = fig.add_axes((0.09, 0.15, 0.41, 0.61), aspect="equal")
        ax.fill(
            list(map(float, u)),
            list(map(float, v)),
            color="#d2e9e5",
            edgecolor=teal,
            linewidth=1.8,
            zorder=2,
        )
        ax.plot(
            [0, float(1 - limit)],
            [float(limit), 1],
            color=copper,
            linewidth=1.5,
            linestyle=(0, (4, 3)),
            zorder=3,
        )
        ax.plot(*point(zero, one), "o", color=teal, markersize=7, zorder=4)
        ax.plot(
            *point(Fraction(1, 4), Fraction(3, 4)),
            "s",
            color=ink,
            markersize=6,
            zorder=4,
        )
        ax.plot(
            Fraction(1, 4), Fraction(3, 4), "X", color=copper, markersize=9, zorder=4
        )
        ticks = [0, 0.25, 0.5, 0.75, 1]
        labels = ["0", "¼", "½", "¾", "1"]
        ax.set(
            xlim=(-0.02, 1.02),
            ylim=(-0.02, 1.02),
            xlabel="u   P(report 1 | bit 0)",
            ylabel="v   P(report 1 | bit 1)",
        )
        ax.set_xticks(ticks, labels=labels)
        ax.set_yticks(ticks, labels=labels)
        ax.grid(color="#dde4e5", linewidth=0.65)
        ax.set_axisbelow(True)
        ax.spines[["right", "top"]].set_visible(False)
        ax.spines[["left", "bottom"]].set_color("#9dadb2")
        ax.tick_params(length=0, pad=4)
        fig.text(
            0.53, 0.72, "Inside the shaded region", weight="bold", size=12, color=teal
        )
        fig.text(
            0.53,
            0.55,
            "The circle keeps the source report (3/8, 5/8).\n"
            "The square adds a quarter-flip relay (7/16, 9/16).\n"
            "Every point in the region has a reporting rule.",
            linespacing=1.55,
            color=ink,
        )
        fig.text(
            0.53, 0.43, "Beyond the dashed line", weight="bold", size=12, color=copper
        )
        fig.text(
            0.53,
            0.20,
            "The cross is the quarter-flip target (1/4, 3/4).\n"
            "Its contrast v − u is 1/2. The source permits\n"
            "at most 1/4. For a fair bit this caps accuracy\n"
            f"at {certificate.source_bound}. The target earns {certificate.target_score}.",
            linespacing=1.55,
            color=ink,
        )
        return svg_bytes(fig, title, description)


def figure(results: list[ChannelGarblingCheck]) -> bytes:
    title = "Which postprocessor reproduces the target sensor?"
    teal, ink = "#00685e", "#193341"
    with matplotlib.rc_context(
        {"svg.hashsalt": "fep-channel-witness", "svg.fonttype": "none", "font.size": 10}
    ):
        fig = Figure(figsize=(8.4, 4.65), facecolor="white")
        fig.text(0.045, 0.92, title, fontsize=17, color=ink)
        fig.text(
            0.045,
            0.855,
            "Solid lines show simulated probabilities. Dashed lines show the requested targets.",
            color=ink,
        )
        for i, left in enumerate((0.112, 0.572)):
            ax = fig.add_axes((left, 0.29, 0.362, 0.41))
            ax.set_title(f"Given input {i}", loc="left", fontsize=12, pad=9, color=ink)
            probabilities = [
                Fraction(r.simulated_counts[i][0], r.simulated_denominator)
                for r in results
            ]
            target = Fraction(TARGET[i][0], sum(TARGET[i]))
            ax.plot(
                TICKETS,
                list(map(float, probabilities)),
                "o-",
                color=teal,
                linewidth=2.2,
                markersize=6,
            )
            ax.axhline(
                float(target),
                color="#a95722",
                linewidth=1.9,
                linestyle=(0, (4, 3)),
                zorder=3,
            )
            ax.set_xlim(-0.2, 3.22)
            ax.set_ylim(-0.04, 1.04)
            ax.set_xticks(list(TICKETS), labels=["0", "⅓", "⅔", "1"])
            ax.set_yticks([0, 0.5, 1], labels=["0", "½", "1"])
            ax.text(
                0.04,
                float(target) + 0.065,
                f"Target {target}",
                va="bottom",
                ha="left",
                color="#92491a",
                fontsize=9,
            )
            ax.grid(axis="y", color="#dae2e3", linewidth=0.65)
            ax.set_axisbelow(True)
            ax.spines[["top", "right"]].set_visible(False)
            ax.spines[["bottom", "left"]].set_color("#95a8ad")
            ax.tick_params(length=0, pad=5)
            if i == 0:
                ax.set_ylabel("Probability of final output 0", color=ink)
        fig.text(
            0.52,
            0.165,
            "Postprocessor probability of output 0 given intermediate label 0",
            ha="center",
            color=ink,
        )
        fig.text(
            0.045,
            0.066,
            "At ⅔ both input rows match. At ⅓, input 0 gives 1/3 instead of the target 7/12.",
            fontsize=10.3,
            color=ink,
        )
        return svg_bytes(
            fig,
            title,
            "The solid lines give the simulated chance of output 0. For input 0 the values "
            "are 1/12, 1/3, 7/12, and 5/6. For input 1 all four give 1/6. The dashed "
            "target levels are 7/12 and 1/6. Two of three tickets from intermediate "
            "label 0 must report 0 in this family to match both inputs.",
        )


def result_panel(j: int, result: ChannelGarblingCheck) -> str:
    rows = []
    for i, simulated_row in enumerate(result.simulated_counts):
        target = Fraction(TARGET[i][0], result.target_denominator)
        simulated = Fraction(simulated_row[0], result.simulated_denominator)
        difference = simulated - target
        delta = f"+{difference}" if difference > 0 else str(difference)
        rows.append(
            f'<tr><th scope="row">Input {i}</th><td>{simulated}</td><td>{target}</td><td>{delta}</td></tr>'
        )
    status = "Both input rows match" if result.matches else "Input 0 differs"
    return f"""
    <section class="case" id="case-{j}" aria-labelledby="heading-{j}">
      <h2 id="heading-{j}">{status}</h2>
      <p>Intermediate label 0 sends {j} of 3 tickets to output 0 and {3 - j} of 3 to output 1.</p>
      <table aria-label="Target and simulated probabilities for final output zero">
        <thead><tr><th scope="col">Condition</th><th scope="col">Simulated</th><th scope="col">Target</th><th scope="col">Difference</th></tr></thead>
        <tbody>{"".join(rows)}</tbody>
      </table>
      <p class="joint">Simulated ticket counts <code>{list(result.simulated_counts[0])}, {list(result.simulated_counts[1])}</code> per {result.simulated_denominator} tickets.</p>
    </section>"""


def explorer(results: list[ChannelGarblingCheck]) -> bytes:
    controls = []
    selectors = []
    for j in TICKETS:
        checked = " checked" if j == 2 else ""
        controls.append(
            f'<label><input type="radio" name="n" id="n{j}" value="{j}" aria-controls="case-{j}"{checked}> {j} of 3</label>'
        )
        selectors.append(f".explorer:has(#n{j}:checked) #case-{j} {{ display:block }}")
    template = Template((HERE / "channel-witness.html.in").read_text(encoding="utf-8"))
    return template.substitute(
        controls="\n".join(controls),
        selectors="\n".join(selectors),
        cases="\n".join(result_panel(j, result) for j, result in enumerate(results)),
    ).encode()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    results = comparisons()
    files = {
        "channel-witness.svg": figure(results),
        "channel-witness.html": explorer(results),
        "channel-region.svg": binary_region(),
    }
    for filename, data in files.items():
        path = args.output_dir / filename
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
