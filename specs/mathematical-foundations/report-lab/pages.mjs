import {fmt, lineChart, barChart} from "./reader.mjs";

const range = (label, min, max, value, show) => ({label, min, max, value, show});
const quarter = v => {
  const n = v, d = 4;
  const g = (a, b) => (b === 0 ? a : g(b, a % b));
  const k = g(n, d);
  return k === d ? String(n / d) : `${n / k}/${d / k}`;
};
export function pages(model) {
  return [
    {
      id: "safe", label: "Safe override", chapter: "Safe binary decisions",
      question: "When can a switch survive a contaminated population?",
      lead: "A fixed baseline predicts one state at two reports. At each report the edge is the nominal mass saved minus the mass lost by reversing. The adversary may replace a fraction t of the whole joint law.",
      controls: [
        range("Replacement budget t", 0, 8, 4, v => `${v}/8`),
        range("Edge at report A", -4, 8, 3, quarter),
        range("Edge at report B", -4, 8, 3, quarter),
      ],
      view([k, a, b]) {
        const t = k / 8, edges = [a / 4, b / 4];
        const rates = model.safeRevise(edges);
        const r = model.safeReport({t, edges, rates});
        const points = Array.from({length: 9}, (_, i) => [i / 8, model.safeReport({t: i / 8, edges, rates}).worst]);
        const best = Array.from({length: 9}, (_, i) => [i / 8, model.safeReport({t: i / 8, edges, rates}).best]);
        return {
          figure: lineChart(420, 180, [
            {points, color: "#006e68"},
            {points: best, color: "#a63d20", dash: true},
          ], "replacement budget t", "guaranteed saving"),
          metrics: [
            ["Nominal revised saving", fmt(r.nominal)],
            ["Worst saving", fmt(r.worst)],
            ["Optimal guarantee", fmt(r.best)],
            ["Surplus", r.upside === 0 ? "0" : fmt((1 - t) * r.upside - t)],
          ],
          observation: "The solid line is switching on every strictly profitable report; the dashed line is the maximin guarantee. They meet until the break-even budget; above it the baseline is the unique safe policy.",
        };
      },
      rule: "worst(r) = (1 − t) Σ r<sub>y</sub> g<sub>y</sub> − t max<sub>y</sub> r<sub>y</sub> &nbsp; · &nbsp; best = max(0, (1 − t)G − t)",
      why: "At each report the nominal contribution is linear in the switching probability. The adversary places the entire replacement mass where the reversal loses most under the baseline, charging t times the largest switching probability. Scaling every profitable row can never improve the positive coefficient.",
      try: "Set both edges to 1/4 and raise t from 1/3 to 1/2. The optimal guarantee reaches zero at t = 1/3. Make one edge negative and notice that only the positive row determines G.",
      check: "With edges 1/4, 1/4 and t = 1/4, G = 1/2 and the guarantee is (3/4)(1/2) − 1/4 = 1/8. Keeping the baseline gives zero. Switching both rows attains 1/8.",
      owners: [["specs/mathematical-foundations/SafeReport.lean", "SafeReport"]],
    },
    {
      id: "capacity", label: "Report capacity", chapter: "Hard capacity",
      question: "Which reports should share a limited budget?",
      lead: "Three offers have known nonnegative conditional scores. A hard limit allows at most k purchases. Selecting the top scores is optimal, and a single price certifies the value of every capacity.",
      controls: [
        range("Score A", -4, 12, 8, quarter),
        range("Score B", -4, 12, 4, quarter),
        range("Score C", -4, 12, 2, quarter),
        range("Hard capacity k", 0, 3, 1, String),
      ],
      view([a, b, c, k]) {
        const scores = [a / 4, b / 4, c / 4];
        const r = model.capacityReport({scores, capacity: k});
        return {
          figure: barChart(420, 180, scores, ["A", "B", "C"]),
          metrics: [
            ["Capacity", String(r.capacity)],
            ["Optimal saving", fmt(r.value)],
            ["Supporting price", fmt(r.price)],
            ["Dual bound", fmt(r.bound)],
          ],
          observation: r.selected.length ? "Selected: " + r.selected.map(i => "ABC"[i]).join(", ") + ". The supporting price is the largest omitted positive score, or zero when nothing positive is omitted." : "No offer is selected; the value and supporting price are zero.",
        };
      },
      rule: "V<sub>k</sub> = k t + Σ<sub>i</sub> (v<sub>i</sub> − t)<sub>+</sub> at a supporting price t",
      why: "For any nonnegative price t the bound holds for every feasible subset and every inclusion vector with Σq_i ≤ k. Selecting the top k positive scores makes each term tight at the largest omitted positive score. Negative offers are never bought.",
      try: "Keep scores 2, 1, 1/2 and raise k from 0 to 3. With k=1 the price is 1 and the gap to k=2 is at most 1. At k=3 the price drops to zero.",
      check: "For scores 2, 1, 1/2 and k=1, choose A: value 2. The largest omitted positive score is 1, so U<sub>1</sub>(1) = 1 + (2−1) + 0 + 0 = 2.",
      owners: [["specs/mathematical-foundations/CapacityReport.lean", "CapacityReport"]],
    },
    {
      id: "mixture", label: "Shared uncertainty", chapter: "Two operating conditions",
      question: "Should the observer randomize before learning the condition?",
      lead: "Two operating conditions reward two offers differently. The observer chooses one offer before learning which condition holds. An informed rival chooses after learning it. Minimax regret may require a genuine lottery.",
      controls: [
        range("A gain in world 1", -4, 8, 4, quarter),
        range("B gain in world 1", -4, 8, 0, quarter),
        range("A gain in world 2", -4, 8, 0, quarter),
        range("B gain in world 2", -4, 8, 2, quarter),
      ],
      view([a0, a1, b0, b1]) {
        const a = [a0 / 4, a1 / 4], b = [b0 / 4, b1 / 4];
        const r = model.mixtureLottery({a, b});
        const bestA = Math.max(0, ...a), bestB = Math.max(0, ...b);
        const regret = (p, best, gains) => best - (p * gains[0] + (1 - p) * gains[1]);
        const pointsA = Array.from({length: 11}, (_, i) => [i / 10, regret(i / 10, bestA, a)]);
        const pointsB = Array.from({length: 11}, (_, i) => [i / 10, regret(i / 10, bestB, b)]);
        return {
          figure: lineChart(420, 180, [
            {points: pointsA, color: "#006e68"},
            {points: pointsB, color: "#a63d20"},
          ], "probability p of offer A", "regret"),
          metrics: [
            ["Optimal p", fmt(r.p)],
            ["Regret in world 1", fmt(r.regretA)],
            ["Regret in world 2", fmt(r.regretB)],
            ["Worst regret", fmt(r.worst)],
          ],
          observation: "The two lines are the regrets in each world. The minimax lottery sits where the larger regret is smallest, at an endpoint or at the intersection.",
        };
      },
      rule: "min<sub>p∈[0,1]</sub> max<sub>world</sub> (best<sub>world</sub> − p v<sub>A</sub> − (1 − p) v<sub>B</sub>)",
      why: "For each world the regret is affine in the lottery probability p. The maximum of two affine functions is convex and piecewise linear, so its minimum is at p=0, p=1, or the unique intersection inside the interval.",
      try: "With world 1 gains (1,0) and world 2 gains (0,1/2), the equalizing probability is p=2/3 and worst regret is 1/3. Set p at either endpoint and watch one regret rise.",
      check: "At p=2/3, world 1 saves 2/3 against its informed value 1, so regret is 1/3. World 2 saves (1/3)(1/2)=1/6 against 1/2, also regret 1/3. No fixed choice beats 1/2.",
      owners: [["specs/mathematical-foundations/MixtureReport.lean", "MixtureReport"]],
    },
  ];
}
