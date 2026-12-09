"""Render the five partitions of one finite decision problem with exact risks."""

from __future__ import annotations

import argparse
from pathlib import Path
from string import Template

import matplotlib
from matplotlib.figure import Figure

from fep_formal.methods import FiniteGroupedDecisionValue, finite_grouped_decision_value
from fep_formal.methods.visualization import svg_bytes

HERE = Path(__file__).resolve().parent
COUNTS = ((5, 0), (0, 3), (1, 5))
LOSSES = ((0, 4, 1), (6, 0, 1))
ACTIONS = ("Predict A", "Predict B", "Defer")
PARTITIONS = {
    "000": "All rows together",
    "001": "Rows 1 and 2 together",
    "010": "Rows 1 and 3 together",
    "011": "Rows 2 and 3 together",
    "012": "Every row separate",
}
DEFAULT = "001"
COSTS = (LOSSES[0][1], 6)


def losses_for(cost: int) -> tuple[tuple[int, ...], ...]:
    return ((LOSSES[0][0], cost, LOSSES[0][2]), LOSSES[1])


def draw_figure(risks: dict[str, FiniteGroupedDecisionValue]) -> bytes:
    title = "Which observations can share an action?"
    values = [risk.grouped_loss_sum for risk in risks.values()]
    total = risks[DEFAULT].total_count
    with matplotlib.rc_context(
        {
            "svg.hashsalt": "fep-grouped-decision",
            "svg.fonttype": "none",
            "font.size": 11,
        }
    ):
        fig = Figure(figsize=(7.6, 3.8), facecolor="white")
        ax = fig.add_axes((0.33, 0.20, 0.59, 0.57))
        fig.text(0.04, 0.91, title, fontsize=17, color="#172d39")
        fig.text(0.04, 0.82, f"Optimal total loss over {total} cases", fontsize=11)
        positions = range(len(values))
        ax.barh(
            positions,
            values,
            height=0.47,
            color=["#23695c" if key == DEFAULT else "#637f94" for key in risks],
            zorder=2,
        )
        ax.set_yticks(list(positions), labels=list(PARTITIONS.values()))
        ax.tick_params(axis="both", length=0, pad=6)
        ax.set_xticks(range(0, max(values) + 1, 2))
        ax.set_xlim(0, max(values) + 1.5)
        ax.invert_yaxis()
        ax.spines[:].set_visible(False)
        ax.grid(axis="x", color="#d5dee2", linewidth=0.7)
        for y, value in enumerate(values):
            ax.text(
                value + 0.22, y, str(value), va="center", color="#172d39", fontsize=11
            )
        fig.text(0.33, 0.055, "Loss units (lower is better)", fontsize=10)
        description = (
            f"Minimum total loss for {total} cases. "
            + "; ".join(
                f"{PARTITIONS[k]}: {r.grouped_loss_sum}" for k, r in risks.items()
            )
            + ". Bars start at zero."
        )
        return svg_bytes(fig, title, description)


def panel(key: str, cost: int, risk: FiniteGroupedDecisionValue) -> str:
    metrics = (
        ("No observation", risk.fixed_loss_sum),
        ("Group observed", risk.grouped_loss_sum),
        ("Row observed", risk.observed_loss_sum),
    )
    bars = "".join(
        f'<div class="bar-row"><dt>{name}</dt><dd><span class="track" aria-hidden="true">'
        f'<i style="width:{100 * value / risk.fixed_loss_sum:.4f}%"></i></span>'
        f"<strong>{value}</strong></dd></div>"
        for name, value in metrics
    )
    rows = []
    for label in dict.fromkeys(key):
        members = [o for o, group in enumerate(key) if group == label]
        costs = [
            sum(COUNTS[o][c] * loss for o in members for c, loss in enumerate(column))
            for column in zip(*losses_for(cost), strict=True)
        ]
        winners = [
            action
            for action, loss in zip(ACTIONS, costs, strict=True)
            if loss == min(costs)
        ]
        cells = "".join(f"<td>{value}</td>" for value in costs)
        row_ids = ", ".join(str(o + 1) for o in members)
        rows.append(
            f'<tr><th scope="row">{row_ids}</th>{cells}<td>{", ".join(winners)}</td></tr>'
        )
    visibility = "" if key == DEFAULT and cost == COSTS[0] else " hidden"
    return f"""
<section class="result" id="p-{key}-{cost}" aria-label="Decision results"{visibility}>
  <h2>{PARTITIONS[key]}</h2>
  <p>Optimal total loss over {risk.total_count} cases</p>
  <dl class="bars">{bars}</dl>
  <div class="gain-grid">
    <div><h3>Value of the group</h3><strong>{risk.group_gain}</strong><p>loss units saved per case<br>over a fixed action</p></div>
    <div><h3>Value of the exact row</h3><strong>{risk.refinement_gain}</strong><p>additional loss units saved<br>per case within groups</p></div>
  </div>
  <div class="scroll"><table>
    <caption>Loss by group and action</caption>
    <thead><tr><th scope="col">Rows</th>{"".join(f'<th scope="col">{a}</th>' for a in ACTIONS)}<th scope="col">Best action(s)</th></tr></thead>
    <tbody>{"".join(rows)}</tbody>
  </table></div>
</section>"""


def render() -> dict[str, bytes]:
    panels = []
    for cost in COSTS:
        risks = {
            key: finite_grouped_decision_value(
                COUNTS, losses_for(cost), tuple(map(int, key))
            )
            for key in PARTITIONS
        }
        if cost == COSTS[0]:
            figure = draw_figure(risks)
        panels.extend(panel(key, cost, risk) for key, risk in risks.items())

    counts = []
    for index, (class_a, class_b) in enumerate(COUNTS):
        options = "".join(
            f'<option value="{group}"{" selected" if str(group) == DEFAULT[index] else ""}>'
            f"{group + 1}</option>"
            for group in range(len(COUNTS))
        )
        counts.append(
            f'<tr><th scope="row">{index + 1}</th><td>{class_a}</td><td>{class_b}</td>'
            f'<td><select class="group" aria-label="Group for observation row {index + 1}">'
            f"{options}</select></td></tr>"
        )
    options = "".join(f'<option value="{cost}">{cost}</option>' for cost in COSTS)
    costs = []
    for cls, losses in zip(("A", "B"), LOSSES, strict=True):
        cells = [
            f'<td><select id="cost" aria-label="Loss for predicting B when the class is A">'
            f"{options}</select></td>"
            if cls == "A" and a == 1
            else f"<td>{value}</td>"
            for a, value in enumerate(losses)
        ]
        costs.append(f'<tr><th scope="row">{cls}</th>{"".join(cells)}</tr>')
    template = Template((HERE / "grouped-decision.html.in").read_text(encoding="utf-8"))
    page = template.substitute(
        counts="".join(counts), losses="".join(costs), panels="".join(panels)
    )
    return {"grouped-decision.svg": figure, "grouped-decision.html": page.encode()}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    if not args.check:
        args.output_dir.mkdir(parents=True, exist_ok=True)
    stale = []
    for name, data in render().items():
        path = args.output_dir / name
        if args.check:
            if not path.is_file() or path.read_bytes() != data:
                stale.append(name)
        else:
            path.write_bytes(data)
    if stale:
        print("Missing or stale: " + ", ".join(stale))
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
