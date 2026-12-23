import {fmt, lineChart, barChart} from "./reader.mjs";

const range = (label, min, max, value, show) => ({label, min, max, value, show});
const reduced = (n, d) => {
  const g = (a, b) => (b === 0 ? a : g(b, a % b));
  const k = g(n, d);
  return k === d ? String(n / d) : `${n / k}/${d / k}`;
};
const quarter = v => reduced(v, 4);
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
    {
      id: "radius", label: "Source uncertainty", chapter: "Source error and replacement",
      question: "How much source error can a safe switch tolerate?",
      lead: "A nominal joint law may be wrong by total-variation radius ρ, and then an adversary may replace a fraction t of the resulting population. A fixed challenger is chosen before both changes. Only the positive nominal saving G matters.",
      controls: [
        range("Nominal saving G", 0, 8, 4, v => reduced(v, 8)),
        range("Replacement budget t", 0, 10, 1, v => reduced(v, 10)),
        range("Source-error radius ρ", 0, 8, 1, v => reduced(v, 8)),
      ],
      view([g, ti, ri]) {
        const G = g / 8, t = ti / 10, rho = ri / 8;
        const r = model.sourceUncertainty({G, t, rho});
        const points = Array.from({length: 21}, (_, i) => {
          const tt = i / 20;
          return [tt, model.sourceUncertainty({G, t: tt, rho}).robust];
        });
        return {
          figure: lineChart(420, 180, [
            {points, color: "#006e68", marks: [[t, r.robust]]},
          ], "replacement budget t", "guaranteed saving"),
          metrics: [
            ["Robust saving", fmt(r.robust)],
            ["Source headroom G − 2ρ", fmt(r.excess)],
            ["Break-even t*", r.feasible ? fmt(r.threshold) : "none"],
            ["Strict improvement", r.strictlyBetter ? "yes" : "no"],
          ],
          observation: r.feasible
            ? `The line is max(0, (1 − t)(G − 2ρ) − t). The point sits at t = ${fmt(t)}; the guarantee is positive exactly below t* = ${fmt(r.threshold)}.`
            : "Because G − 2ρ ≤ 0, the worst-case source leaves no upside for any replacement budget: the best guarantee is zero at every t.",
        };
      },
      rule: "max(0, (1 − t)(G − 2ρ) − t) &nbsp;·&nbsp; strict iff G > 2ρ and t < (G − 2ρ)/(1 + G − 2ρ)",
      why: "Transporting mass to correct predictions within profitable reports keeps every report frequency unchanged and reduces the upside by at most twice the radius. A least-favorable source attains G − 2ρ; the replacement step costs the remaining upside, leaving (1 − t)(G − 2ρ) − t. Reversing at every positive report attains it, and the baseline is optimal when the expression is nonpositive.",
      try: "Set G = 1/2, ρ = 1/8 and t = 1/10. The guarantee is 1/8; raise t to 1/5 and it reaches zero. Raise ρ to 1/4 and the guarantee vanishes for every budget.",
      check: "With G = 1/2, ρ = 1/8 and t = 1/10, G − 2ρ = 1/4, so (9/10)(1/4) − 1/10 = 1/8. At t = 1/5 the same expression is (4/5)(1/4) − 1/5 = 0.",
      owners: [["specs/mathematical-foundations/RadiusReport.lean", "RadiusReport"]],
    },
    {
      id: "marginal", label: "Marginal contamination", chapter: "Fixed report marginals",
      question: "Which reports survive contamination that keeps the report marginal?",
      lead: "At each report the contaminant keeps the nominal report mass and chooses any within-report state law. The balance is the retained nominal edge minus the charged report margin. The nominal flip rule switches on every positive edge, while the maximin switch rule keeps only reports with positive balance.",
      controls: [
        range("Replacement budget t", 0, 8, 3, v => reduced(v, 8)),
        range("Edge at report A", -4, 8, 3, quarter),
        range("Edge at report B", -4, 8, 1, quarter),
        range("Margin at report A", 0, 4, 2, quarter),
        range("Margin at report B", 0, 4, 2, quarter),
      ],
      view([k, a, b, ma, mb]) {
        const t = k / 8, edges = [a / 4, b / 4], margins = [ma / 4, mb / 4];
        const nominalRates = model.safeRevise(edges);
        const r = model.marginalReport({t, edges, margins, rates: nominalRates});
        const xs = [...new Set([
          ...Array.from({length: 17}, (_, i) => i / 16),
          ...r.thresholds.filter(x => x > 1e-12 && x < 1 - 1e-12),
        ])].sort((left, right) => left - right);
        const curves = xs.map(tt => {
          const q = model.marginalReport({t: tt, edges, margins, rates: nominalRates});
          return [tt, q.worst, q.maximin];
        });
        const tied = r.ties.map((isTie, i) => (isTie ? "AB"[i] : null)).filter(Boolean);
        let observation;
        if (r.maximin <= 1e-12) {
          observation = "No report has positive balance; keeping the baseline attains the maximin 0."
            + (tied.length ? ` Report ${tied.join(" and ")} sits on its tie.` : "");
        } else if (tied.length) {
          observation = `Report ${tied.join(" and ")} sits on its tie (balance 0), where the switch rule keeps the baseline. The clipped maximin stays positive below t* = ${fmt(r.threshold)}.`;
        } else {
          observation = `The solid line is the nominal flip rule's exact baseline-attack worst saving; the dashed line clips each report's balance at zero. The clipped maximin stays positive below t* = ${fmt(r.threshold)} and separates from the nominal flip once a row's balance turns negative.`;
        }
        return {
          figure: lineChart(420, 180, [
            {points: curves.map(([tt, worst]) => [tt, worst]), color: "#006e68", marks: [[t, r.worst]]},
            {points: curves.map(([tt, , best]) => [tt, best]), color: "#a63d20", dash: true, marks: [[t, r.maximin]]},
          ], "replacement budget t", "worst / maximin saving"),
          metrics: [
            ["Baseline-attack worst", fmt(r.worst)],
            ["Balances A / B", `${fmt(r.balances[0])} / ${fmt(r.balances[1])}`],
            ["Clipped maximin", fmt(r.maximin)],
            ["Break-even t*", r.threshold > 1e-12 ? fmt(r.threshold) : "none"],
          ],
          observation,
        };
      },
      rule: "worst(q) = (1 − t) Σ r<sub>y</sub> g<sub>y</sub> − t Σ m<sub>y</sub> r<sub>y</sub> &nbsp;·&nbsp; maximin = Σ<sub>y</sub> max((1 − t) g<sub>y</sub> − t m<sub>y</sub>, 0)",
      why: "Each contaminant differs from the baseline state by at least −1 within its report, and putting all replacement mass on the baseline label attains that bound. The worst saving charges each departure at the report margin, leaving the balance (1 − t)g<sub>y</sub> − t m<sub>y</sub> per unit departure. Since every departure rate lies in [0, 1], each row contributes at most its clipped positive balance. Switching exactly where balance is strictly positive attains the sum; equality keeps the baseline and contributes zero.",
      try: "With edges 3/4, 1/4 and margins 1/2, 1/2, raise t from 1/4 to 3/8. Report B's balance turns negative at t = 1/3, so the nominal flip rule falls below the clipped maximin. At t = 3/5 report A reaches its tie and the clipped maximin reaches zero.",
      check: "At t = 3/8, balance A is (5/8)(3/4) − (3/8)(1/2) = 9/32 and balance B is (5/8)(1/4) − (3/8)(1/2) = −1/32. The nominal flip rule's worst saving is 9/32 − 1/32 = 1/4; clipping report B gives maximin 9/32. At t = 1/3, balance B is (2/3)(1/4) − (1/3)(1/2) = 0.",
      owners: [["specs/mathematical-foundations/SafeMarginalReport.lean", "SafeMarginalReport"]],
    },
    {
      id: "asymmetric", label: "Asymmetric costs", chapter: "Unequal mismatch costs",
      question: "How do unequal error costs reshape the safe switch?",
      lead: "A false positive costs c01 and a false negative costs c10. Positive nominal edges split into class profits P0 for reports whose baseline predicts 0 and P1 for reports whose baseline predicts 1. The adversary charges the baseline's own class cost at the largest weighted departure, and the maximin is a maximum of two candidate breakpoints and the baseline.",
      controls: [
        range("False-positive cost c01", 1, 8, 4, quarter),
        range("False-negative cost c10", 1, 8, 8, quarter),
        range("Replacement budget t", 0, 8, 4, v => reduced(v, 8)),
        range("Class 0 profit P0", 0, 8, 4, quarter),
        range("Class 1 profit P1", 0, 8, 4, quarter),
      ],
      view([c01i, c10i, ti, p0i, p1i]) {
        const c01 = c01i / 4, c10 = c10i / 4, t = ti / 8, profits = [p0i / 4, p1i / 4];
        const [P0, P1] = profits;
        const r = model.asymmetricReport({c01, c10, t, profits});
        const a0 = P0 + Math.min(1, c01 / c10) * P1;
        const a1 = P1 + Math.min(1, c10 / c01) * P0;
        const slopes = [a0 + c01, a1 + c10];
        const breaks = [a0 / slopes[0], a1 / slopes[1]];
        if (Math.abs(slopes[0] - slopes[1]) > 1e-12)
          breaks.push((a0 - a1) / (slopes[0] - slopes[1]));
        const xs = [...new Set([
          ...Array.from({length: 17}, (_, i) => i / 16),
          ...breaks.filter(x => x > 1e-12 && x < 1 - 1e-12),
        ])].sort((left, right) => left - right);
        const curves = xs.map(tt => {
          const q = model.asymmetricReport({c01, c10, t: tt, profits});
          return [tt, q.deterministic.worst, q.maximin];
        });
        let observation;
        if (r.maximin <= 1e-12) {
          observation = "Both candidates are nonpositive, so keeping the baseline attains the maximin 0.";
        } else if (r.strictMixedGain) {
          observation = `The witness at m = ${fmt(r.witness.m)} departs with rates (${fmt(r.witness.departures[0])}, ${fmt(r.witness.departures[1])}) and weighted peak ${fmt(r.witness.peak)}. Its worst saving ${fmt(r.witness.worst)} strictly beats deterministic flipping by ${fmt(r.deterministicGain)}.`;
        } else {
          observation = `The witness and deterministic flipping tie at ${fmt(r.deterministic.worst)} on the current budget; the witness departs with rates (${fmt(r.witness.departures[0])}, ${fmt(r.witness.departures[1])}) and weighted peak ${fmt(r.witness.peak)}.`;
        }
        return {
          figure: lineChart(420, 180, [
            {points: curves.map(([tt, det]) => [tt, det]), color: "#006e68", marks: [[t, r.deterministic.worst]]},
            {points: curves.map(([tt, , best]) => [tt, best]), color: "#a63d20", dash: true, marks: [[t, r.maximin]]},
          ], "replacement budget t", "worst / maximin saving"),
          metrics: [
            ["Deterministic flip worst", fmt(r.deterministic.worst)],
            ["Closed-form maximin", fmt(r.maximin)],
            ["Candidates C0 / C1", `${fmt(r.cand0)} / ${fmt(r.cand1)}`],
            ["Witness departures / peak", `${fmt(r.witness.departures[0])}, ${fmt(r.witness.departures[1])} / ${fmt(r.witness.peak)}`],
          ],
          observation,
        };
      },
      rule: "worst(q) = (1 − t) Σ r<sub>y</sub> g<sub>y</sub> − t max<sub>y</sub> k<sub>y</sub> r<sub>y</sub> &nbsp;·&nbsp; maximin = max(0, C<sub>0</sub>, C<sub>1</sub>)",
      why: "The charge at a report is the cost of the baseline's own predicted class, so the adversary puts replacement mass on the state where the baseline is correct at a report of largest weighted departure. Splitting positive edges into P0 and P1 makes the best guarantee over a target peak m the concave profile (1 − t)(P0 min(1, m/c01) + P1 min(1, m/c10)) − t m. Its breakpoints are c01 and c10, giving C0 and C1; the baseline guarantees zero, and the structured kernels at those breakpoints attain the maximum.",
      try: "With c01 = 1, c10 = 2, P0 = P1 = 1 and t = 1/2, deterministic flipping guarantees 0 while the mixed witness at m = 1 departs with rates 1 and 1/2 and guarantees 1/4. Lower t to 1/3 to see the mixed and deterministic values meet; at t = 3/5 the maximin returns to zero.",
      check: "At c01 = 1, c10 = 2, P0 = P1 = 1 and t = 1/2: C0 = (1/2)(1 + (1/2)·1) − 1/2 = 1/4 and C1 = (1/2)(1 + 1) − 1 = 0, so the maximin is 1/4. The witness at m = c01 has departures 1 and 1/2, weighted peak max(1·1, 2·1/2) = 1, and worst saving (1/2)(1 + 1/2) − (1/2)(1) = 1/4.",
      owners: [["specs/mathematical-foundations/SafeAsymmetricReport.lean", "SafeAsymmetricReport"]],
    },
  ];
}
