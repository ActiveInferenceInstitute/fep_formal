// All graphics have a text-equivalent table or labeled values.
export function figures(model) {
  const fmt = (v, digits = 5) => {
    if (v === null) return "undefined";
    if (v === 0) return "0";
    if (Math.abs(v) < Math.max(0.0001, 10 ** -digits)) return v.toExponential(3);
    return String(+v.toFixed(digits));
  };
  const pct = (v) => fmt(100 * v, 3) + "%";
  const signed = (n) => (n > 0 ? "+" : "") + fmt(n, 8);
  const field = (name, value, caption) =>
    `<div><dt>${name}</dt><dd>${value}</dd><dd class="caption">${caption}</dd></div>`;
  const table = (
    caption,
    columns,
    rows,
  ) => `<div class="scroll"><table><caption>${caption}</caption>
    <thead><tr>${columns.map((s) => `<th scope="col">${s}</th>`).join("")}</tr></thead>
    <tbody>${rows
      .map(
        (row) =>
          `<tr>${row
            .map((value, i) => (i ? `<td>${value}</td>` : `<th scope="row">${value}</th>`))
            .join("")}</tr>`,
      )
      .join("")}</tbody></table></div>`;

  // Coordinates scale with the plot. Labels stay at the document font size.
  function chart(series, end, mark, label, ref, note) {
    const x = (n) => (600 * n) / end,
      y = (v) => (1 - v) * 200;
    const ticks = Array.from({ length: 5 }, (_, i) => Math.round((i * end) / 4));
    const path = (values) => values.map((v, i) => (i ? "L" : "M") + x(i) + "," + y(v)).join(" ");
    const grid = [0, 0.25, 0.5, 0.75, 1];
    return `<figure class="linechart"><figcaption>${series
      .map(([s, , color]) => `<span><i class="${color}"></i>${s}</span>`)
      .join("")}</figcaption>
      <div class="plot">
        ${grid.map((v) => `<span class="y-label" style="bottom:${100 * v}%">${100 * v}%</span>`).join("")}
        <svg viewBox="0 0 600 200" preserveAspectRatio="none" role="img" aria-label="${note}">
          ${grid.map((v) => `<path class="grid" d="M0,${y(v)} H600"/>`).join("")}
          <path class="cursor" d="M${x(mark)},0 V200"/>
          ${series.map(([, v, color]) => `<path class="line ${color}" d="${path(v)}"/>`).join("")}
        </svg>
        <span class="marker" style="left:${(100 * mark) / end}%;bottom:${100 * ref}%"></span>
        ${ticks.map((n) => `<span class="x-label" style="left:${(100 * n) / end}%">${n}</span>`).join("")}
      </div><div class="axis">${label}</div></figure>`;
  }

  function observations(p, r) {
    const rows = [
      ["Raw", r.raw, "clay"],
      ["Corrected", r.corrected, "teal"],
      ["Continuous", r.continuous, "ink"],
    ];
    const choice = (x) => (Math.abs(x.odds) < 1e-12 ? "Tie" : x.odds > 0 ? "A" : "B");
    const extent = Math.max(
      0.05,
      ...rows.map(([, row]) => Math.ceil(Math.abs(row.p - 0.5) * 20) / 20),
    );
    const bar = ([name, row, color]) => {
      const v = ((row.p - 0.5) * 50) / extent;
      return `<div class="odds-row"><b>${name}</b><div class="odds-track"><div class="${color}"
        style="left:${50 + Math.min(0, v)}%;width:${Math.abs(v)}%"></div></div><span>${pct(row.p)}</span></div>`;
    };
    const sample = Math.min(r.bins, 6);
    const bins = (
      total,
      shown,
      color,
    ) => `<div><div class="bins ${color}" style="--n:${shown}"></div>
      <span>${total.toLocaleString("en-US")} ${total === 1 ? "bin" : "bins"} · width 1/${2 * total}</span></div>`;
    return {
      heading: "Probability of choosing A",
      figure: `<div class="odds">${rows.map(bar).join("")}
          <div class="odds-scale"><span>${pct(0.5 - extent)}</span><span>50%</span><span>${pct(0.5 + extent)}</span></div></div>
        <div class="cutline"><span>Left half</span><span>${sample === r.bins ? "Full grid" : "Equal spans, magnified"}</span><span>Right half</span></div>
        <div class="partition">${bins(r.bins, sample, "teal")}${bins(r.right, sample * 2 ** Number(p.extra), "clay")}</div>`,
      result:
        choice(r.raw) !== choice(r.corrected)
          ? "The correction changes the favored policy."
          : "Both scores give the same ranking.",
      facts:
        field("Raw log odds", signed(r.raw.odds), "Favored · " + choice(r.raw)) +
        field("Corrected log odds", signed(r.corrected.odds), "Favored · " + choice(r.corrected)) +
        field("Grid bias", fmt(r.bias, 7), "Raw minus corrected"),
      details:
        table(
          "Scores and posterior odds",
          ["Score", "EFE for A", "EFE for B", "Log odds A/B"],
          rows.map(([s, t]) => [s, ...t.scores.map((v) => fmt(v, 9)), signed(t.odds)]),
        ) +
        `<p>Largest absolute score error after correction <b>${fmt(r.maxError, 9)}</b>. The general bound here is ${fmt(12 * r.mesh, 9)}.</p>`,
    };
  }

  function resolution(p, r) {
    const last = Math.max(16, p.level + 1, (r.first ?? 0) + 2);
    const xs = Array.from({ length: last + 1 }, (_, i) =>
      model.discountedBound(p.beta, p.charge, (12 * p.precision) / 2 ** (i + 1)),
    );
    const label = {
      all: "Every level",
      finite: "Level " + r.first,
      limit: "Limit only",
      infeasible: "None",
    }[r.status];
    const result = r.meets
      ? "The selected resolution certifies the target."
      : r.status === "infeasible"
        ? "Execution error alone exceeds the allowance in this bound."
        : r.status === "limit"
          ? "Only zero mesh reaches this target in the bound."
          : "Refine to level " + r.first + " to certify this target.";
    return {
      heading: "Loss bound by refinement level",
      figure: chart(
        [
          ["Upper bound", xs, "teal"],
          ["Target", xs.map(() => p.target), "clay"],
        ],
        last,
        p.level,
        "Refinement level",
        r.bound,
        "Upper bound " + pct(r.bound) + " at level " + p.level + " against target " + pct(p.target),
      ),
      result,
      facts:
        field("Current bound", pct(r.bound), "At level " + p.level) +
        field(
          "Coarsest grid",
          label,
          r.first === null ? "No finite level" : "Width 1/" + 2 ** (r.first + 1),
        ) +
        field("Limiting bound", pct(r.floor), "As cells shrink"),
      details:
        `<p>Upper bound on sensitivity to scaled score error <b>${fmt(r.sensitivity)}</b>. The widest cell is 1/${2 ** (p.level + 1)}. The formula allows τ ≥ β, zero precision and zero charge.</p>` +
        table(
          "Certified loss at each level",
          ["Level", "Max. width", "Upper bound", "Meets target"],
          xs.map((v, i) => [
            i,
            "1/" + 2 ** (i + 1),
            pct(v),
            r.first !== null && i >= r.first ? "Yes" : "No",
          ]),
        ),
    };
  }

  function scaling(p, r) {
    return {
      heading: "Guarantee over increasing horizons",
      figure: chart(
        [
          ["Selected rates", r.points.map((v) => v.bound), "teal"],
          ["Both exponents 1", r.points.map((v) => v.critical), "clay"],
        ],
        12,
        p.decade,
        "Horizon exponent n, each step multiplies the horizon by ten",
        r.current.bound,
        "Bound " +
          pct(r.current.bound) +
          " at exponent " +
          p.decade +
          ", tending to " +
          pct(r.limit),
      ),
      result:
        r.limit === 0
          ? "The bound vanishes as the discount tends to one."
          : "The limiting bound on the normalized return gap is " + pct(r.limit) + ".",
      facts:
        field("Effective horizon", "10^" + p.decade, "Discount 1 − 10⁻ⁿ") +
        field("Current bound", pct(r.current.bound), "Selected decay rates") +
        field("Critical rates", pct(r.current.critical), "Both exponents 1"),
      details: table(
        "From one to a trillion steps",
        ["Horizon", "Planning x", "Charge c", "Bound"],
        r.points.map((v, i) => ["10^" + i, fmt(v.x, 6), fmt(v.execution, 6), pct(v.bound)]),
      ),
    };
  }
  function feedback(p, r) {
    const end = Math.max(100, Math.ceil(p.depth / 100) * 100);
    const xs = Array.from({ length: end + 1 }, (_, n) => 1 - p.overlap ** n);
    const rows = [...new Set([0, 1, 10, 50, 100, p.depth, end])].sort((a, b) => a - b);
    return {
      heading: "Difference in expected loss after n actions",
      figure: chart(
        [
          ["History loss", xs, "teal"],
          ["State-only loss", xs.map(() => 0), "clay"],
        ],
        end,
        p.depth,
        "Actions taken",
        1 - r.survival,
        "After " +
          p.depth +
          " actions the gap is " +
          pct(1 - r.survival) +
          " for the history loss and zero for a state-only loss.",
      ),
      result: `At step ${p.depth}, the replacement has probability ${pct(r.survival)} of still having chosen only zero.`,
      facts:
        field("Lifetime gap", pct(r.gap), "Normalized, infinite") +
        field("Prefix gap", pct(r.prefix), p.depth + " terms from step 0") +
        field("Tail bound", pct(r.tail), "Maximum omitted error"),
      details:
        table(
          "The memory example",
          ["Step", "Original loss", "Replacement loss", "Stage gap"],
          rows.map((n) => [n, "1", fmt(p.overlap ** n), fmt(xs[n])]),
        ) +
        `<p>Effective horizon <b>${fmt(r.horizon, 2)}</b>. Actual omitted gap <b>${pct(r.omitted)}</b>.</p>`,
    };
  }

  function design(p, r) {
    function compact(margin) {
      if (!margin) return "Infeasible";
      if (margin.length <= 10) return margin;
      const [a, b] = margin.split("/").map(Number);
      return "≈" + fmt(a / b, 5);
    }
    const codes = r.menu
      ? table(
          "Optimal sign codes",
          ["Row", ...r.menu.map((_, i) => "Test " + (i + 1))],
          r.signatures.map((s, i) => [
            "P" + i,
            ...[...s].map(
              (x) =>
                `<span class="sign ${x === "+" ? "teal" : "clay"}">${x === "+" ? "+" : "−"}</span>`,
            ),
          ]),
        )
      : `<p class="empty">This budget cannot distinguish all ${r.points.length} rows. At least ${r.minimum} tests are required.</p>`;
    const proof =
      { line: "Lean instance", square: "Lean instance", "near-line": "Lean instance" }[p.example] ??
      "Computed example";
    const rows = r.tests.map((t, i) => [
      i + 1,
      t.word,
      t.difference.join(", "),
      t.margin,
      t.dual.join(", "),
    ]);
    return {
      heading: "Which beliefs can the tests distinguish?",
      figure:
        `<div class="curve" aria-label="Optimal margins for every budget">
        ${r.frontier
          .map(
            (
              margin,
              i,
            ) => `<button type="button" data-budget="${i}" aria-pressed="${Math.min(p.budget, r.frontier.length - 1) === i}">
          <span>${i}${i === r.frontier.length - 1 ? "+" : ""} ${i === 1 ? "test" : "tests"}</span>
          <b title="${margin ?? "Infeasible"}">${compact(margin)}</b></button>`,
          )
          .join("")}</div>` + codes,
      result: r.menu
        ? `All ${r.pairs.length} pairs are separated using ${r.menu.length} tests. ${r.margin === r.ceiling.margin ? "The unrestricted optimum is reached." : "A larger budget can improve the margin."}`
        : "The budget is below the minimum.",
      facts:
        field("Best margin", compact(r.margin), proof) +
        field("Minimum tests", r.minimum, "To cover every pair") +
        field(
          "Optimal from",
          r.ceiling.budget + " tests",
          "Limiting pair P" + r.ceiling.pair.join(" and P"),
        ),
      details:
        table(
          "Occupied beliefs",
          ["Row", ...r.points[0].map((_, i) => "State " + i)],
          r.points.map((s, i) => ["P" + i, ...s]),
        ) +
        (r.menu
          ? table(
              "Rational witnesses",
              ["Test", "Signs", "Loss difference", "Margin", "Dual weights"],
              rows,
            ) +
            table(
              "First test separating each pair",
              ["Rows", "Test"],
              r.pairs.map(({ a, b, test }) => ["P" + a + " and P" + b, test + 1]),
            )
          : "") +
        `<p>The exact margin here is <b>${r.margin ?? "unavailable"}</b>. The unrestricted optimum is <b>${r.ceiling.margin}</b>. A plus sign favors action zero. A minus sign favors action one.</p>`,
    };
  }

  function geometry(p, r) {
    const grid = r.states
      .map(
        (row, i) =>
          `<div class="heatrow"><b>P${i}</b>${row
            .map((v) => `<span style="--value:${Math.round(100 * v)}%">${fmt(v, 4)}</span>`)
            .join("")}</div>`,
      )
      .join("");
    return {
      heading: "State probabilities at each report",
      figure: `<div class="heatmap"><div class="heatrow"><b></b>${[0, 1, 2, 3].map((i) => `<b>State ${i}</b>`).join("")}</div>${grid}</div>`,
      result:
        r.optimum === null
          ? "All four beliefs coincide. Both quantities vanish."
          : `The ratio C/T is ${fmt(r.factor)}. Its sharp limiting value is ${r.optimum}.`,
      facts:
        field("Variation C", fmt(r.variation), "Average posterior TV") +
        field("Best risk increase T", fmt(r.risk), "Two actions") +
        field("Sharp factor", r.optimum ?? "Undefined", "Across all channels"),
      details:
        `<p>One maximizing loss difference is (${r.decision.join(", ")}). In each listed pair the conditional weights are 1/${1 + p.ratio} and ${p.ratio}/${1 + p.ratio}, then reversed for a second output.</p>` +
        table(
          "Reporting channel",
          ["Pair", "Mass per output"],
          r.edges.map(([i, j]) => ["P" + i + " and P" + j, "1/" + 2 * r.edges.length]),
        ),
    };
  }
  return { observations, resolution, scaling, feedback, design, geometry };
}
