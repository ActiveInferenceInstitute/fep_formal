// Text, controls and worked examples share the same descriptors in print and on screen.
// The views receive their dependencies explicitly so the builder can pre-render every plate.
const formal = "src/fep_formal/formal/";
const reading = "specs/finite-map-information/MathlibReadingHorizon.lean";
const ticks = (n, f) => Array.from({length: n + 1}, (_, i) => f(i));
const asNumber = x => String(x);
const decimal = (v, d = 4) => !Number.isFinite(v) ? "∞" :
  v === 0 ? "0" : Math.abs(v) < 10 ** -d ? v.toExponential(2) : String(Number(v.toFixed(d)));
const fraction = (k, d) => {
  const gcd = (a, b) => b === 0 ? a : gcd(b, a % b);
  const g = gcd(k, d);
  return g === d ? String(k / d) : (k / g) + "/" + (d / g);
};
const range = (label, min, max, value, show = asNumber) => ({ label, min, max, value, show });
const choice = price => price < 0.5 ? "buy" : price > 0.5 ? "stop" : "buy or stop";
const eighths = v => fraction(v, 8);
const sixteenths = v => fraction(v, 16);
const loss = v => fraction(v*32, 32);

export function lessons(model, figures) {
  return [
    {
      id: "readings", label: "Information", chapter: "04i · Transcript information",
      question: "What does the next report add?",
      lead: "A sensor reads a fair, fixed bit. It either tells the truth or returns a blank. Compare independent attempts with copies of the first report.",
      controls: [range("Blank probability e", 0, 8, 4, eighths), range("Reports n", 1, 8, 3)],
      view([k, n]) {
        const e = k/8, series = ticks(8, i => model.readings(e, i)), s = series[n];
        return {
          figure: figures.informationPlot(series, n),
          metrics: [["Fresh · bits", decimal(s.bits, 6)], ["Copies · bits", decimal(s.copied)], ["Last gain · bits", decimal(s.gain, 6)]],
          observation: (k === 8 ? "All reports are blank." : k === 0 ? "One perfect report resolves the bit." : "A fresh read helps only after an unbroken run of blanks.") +
            " With fresh attempts the best guess is wrong with probability " + decimal(s.risk, 6) + ".",
        };
      },
      rule: "I<sub>n</sub> = 1 − e<sup>n</sup> &nbsp; · &nbsp; ΔI<sub>n</sub> = e<sup>n−1</sup>(1 − e)",
      why: "Only the all-blank transcript leaves one bit of entropy. Its probability is eⁿ. Copying keeps that probability at e for every positive n. Multiply bits by ln 2 for the natural-log convention in Lean.",
      try: "Set e to 0 and ask for two reports. Scoring both at the prior gives two bits. The second conditional gain is zero. With e = 1/2, three fresh reports give 7/8 bit.",
      check: "Enumerate the eight equally likely patterns of blanks and successes at e = 1/2 and n = 3. Just one pattern requires a guess. Half of those guesses fail, giving an overall error probability of 1/16.",
    owners: [[formal+"efe_policy_selection.lean", "history_information_eq_transcript", "repeatBit_second_information"]],
    },
    {
      id: "sensors", label: "Decisions", chapter: "04g · Adaptive prices",
      question: "When is a choice of sensors valuable?",
      lead: "A free report reveals group A or B. Group and target are independent fair bits. Each sensor reveals the target in its group and gives a blank in the other. An error costs one.",
      controls: [range("Price of A", 0, 12, 2, sixteenths), range("Price of B", 0, 12, 4, sixteenths)],
      view([i, j]) {
        const a = i/16, b = j/16, s = model.sensors(a, b);
        return {
          figure: figures.pricePlot(s),
          metrics: [["Adaptive", loss(s.adaptive)], ["Best fixed menu", loss(Math.min(...s.committed))], ["Saving", loss(s.saving)]],
          observation: "In group A, " + choice(a) + ". In group B, " + choice(b) + ". " +
            (s.saving > 0 ? "Each group benefits from its own sensor." : "One fixed menu attains the adaptive value.") +
            (i === 8 || j === 8 ? " Either action is optimal at a price of 1/2." : ""),
        };
      },
      rule: "u = min(a, ½) &nbsp; · &nbsp; v = min(b, ½) &nbsp; · &nbsp; L = (u + v) / 2",
      why: "Stopping costs 1/2 in either group. Choosing one available sensor in advance still allows stopping after the free report. The better fixed menu therefore costs (min(u, v) + 1/2) / 2.",
      try: "At prices 1/8 and 1/4, A alone costs 5/16 and B alone costs 3/8. Choosing after the report costs 3/16. Raise B to 1/2 to find the tie with stopping.",
      check: "Evaluate each policy on sixteen equally weighted trials, eight per group. A alone pays one unit in fees and makes four expected errors. The adaptive rule pays one unit in A, two in B and makes no errors. The difference is two units in sixteen.",
    owners: [[reading, "adaptivity_gap", "price_tie"]],
    },
    {
      id: "geometry", label: "Geometry", chapter: "08b · Categorical refinement",
      question: "Does a split change local length?",
      lead: "Start from masses (p, 1 − p). Keep the first label and give the second two distinguishable sublabels in proportions s and 1 − s. Merging those labels always recovers the original outcome.",
      controls: [range("First mass p", 2, 10, 4, v => fraction(v, 12)), range("Split share s", 2, 6, 4, eighths)],
      view([i, j]) {
        const p = i/12, s = j/8, m = model.refinement(p, s);
        return {
          figure: figures.splitPlot(m),
          metrics: [["Fisher before", decimal(m.before)], ["Fisher after", decimal(m.after)], ["Euclidean² after", decimal(m.squared, 5)]],
          observation: "The direction (1, −1) becomes (1, −" + eighths(j) + ", −" + eighths(8-j) + "). Its squared Euclidean length starts at 2. The bands show probability mass.",
        };
      },
      rule: "g(v,v) = Σ vᵢ² / pᵢ = 1/p + 1/(1 − p)",
      why: "The split terms in the Fisher sum are s/(1 − p) and (1 − s)/(1 − p). Their sum restores the parent term. This is a local metric on zero-sum directions at a strictly positive law.",
      try: "Choose p = 1/3 and s = 1/2. Three equal masses give Fisher energy 9/2 and squared Euclidean length 3/2. A zero child would leave the positive simplex, so the controls exclude it.",
      check: "For three equal masses and direction (1, −1/2, −1/2), add the squares to obtain 1 + 1/4 + 1/4 = 3/2. Dividing each square by its mass multiplies this by three. At the source, 1/(1/3) + 1/(2/3) gives the same 9/2.",
    owners: [[formal+"geometric_optimization.lean", "splitTwoThree_energies", "invariant_iff_scaled_fisher"]],
    },
    {
      id: "bridge", label: "Bridges", chapter: "04h · Endpoint scaling",
      question: "Can both endpoint laws be fitted?",
      lead: "Request start masses (5, 8)/13 and end masses (8, 5)/13. Rescale rows, then columns, and repeat. Each step fits one margin exactly. The trace shows the larger of the two total variation errors.",
      controls: [range("Rescalings", 0, 12, 1), {...range("Reference", 0, 1, 0), options: ["Positive", "Diagonal"]}],
      view([n, diagonal]) {
        const trace = model.scaling(12, diagonal), m = trace[n];
        const fmt = x => x < 1e-14 ? "0" : decimal(x, 6);
        return {
          figure: figures.scalingPlot(trace, n),
          metrics: [["Last fit", n === 0 ? "None" : n%2 ? "Rows" : "Columns"], ["Start TV", fmt(m.errors[0])], ["End TV", fmt(m.errors[1])]],
          observation: diagonal ?
            "The support forces equal endpoint laws. Each adjustment undoes the previous fit. The larger error stays at 3/13 after the first step." :
            "The limiting cells are (4, 1, 4, 4)/13 in row order. Each pair of endpoints keeps its original conditional law for the path between them.",
        };
      },
      rule: "P′ᵢⱼ = Pᵢⱼ aᵢ / Σₖ Pᵢₖ &nbsp; · &nbsp; TV = ½ Σ |μᵢ − νᵢ|",
      why: "The positive reference has rows (2, 1)/6 and (1, 2)/6. The first row fit gives (10, 5, 8, 16)/39. The first end mass is 6/13, so end TV is 2/13. The column fit uses the same formula with indices exchanged.",
      try: "Advance to step 6, then restrict the reference to equal diagonal entries. Zeros stay zero. Return to the positive table to see convergence under the strict support hypothesis.",
      check: "For the positive reference, each fit preserves the cross ratio P₀₀P₁₁ / (P₀₁P₁₀). Check that both the reference and the proposed limit give 4. Then add the rows and columns of the limit to recover the requested laws.",
    owners: [[formal+"variational_duality.lean", "tendsto_tv", "diagonal_cycle"], [formal+"temporal_inference.lean", "middle_given_ends"]],
    },
    {
      id: "current", label: "Currents", chapter: "04i · Path reversal",
      question: "Can a stationary chain have a current?",
      lead: "Start uniformly on a three-state ring. Each step stays put with probability 1/4, moves clockwise with probability p, or moves counterclockwise with probability q = 3/4 − p.",
      controls: [range("Clockwise p", 0, 12, 8, sixteenths), range("Steps n", 0, 12, 4)],
      view([k, n]) {
        const m = model.cycle(k/16, n);
        return {
          figure: figures.cyclePlot(m),
          metrics: [["Current per edge", decimal(m.current)], ["Same rule · nats", decimal(m.cost)], ["Adjoint · nats", "0"]],
          observation: n === 0 ? "At zero steps the two path laws share the same initial draw. Current refers to the kernel." :
            !Number.isFinite(m.cost) ? "A forward path has no reverse under the same rule. Extended path KL is infinite." :
            m.current === 0 ? "Detailed balance holds. The two reverse experiments agree." :
            "The state probabilities stay uniform. Reversing time with the same rule still detects the directed flow.",
        };
      },
      rule: "J = (p − q) / 3 &nbsp; · &nbsp; D = n(p − q) ln(p/q) &nbsp; (p, q &gt; 0)",
      why: "For positive p and q, clockwise and counterclockwise edges contribute opposite log ratios. Holding contributes zero. The stationary adjoint swaps p and q, so reversing its paths recovers the original path law.",
      try: "With p = 1/2 the cost per step is ln(2)/4. Set p to 3/8 for balance, then to 3/4 for missing reverse support. These are discrete steps. A continuous-time rate requires a separate sampling limit.",
      check: "At p = 1/2, four steps give two clockwise moves and one counterclockwise move in expectation. Each forward move contributes ln 2 and each backward move contributes −ln 2. The remaining move has zero cost, giving ln 2 in total.",
    owners: [[formal+"path_thermodynamics.lean", "biasedCycle_entropyProduction_horizon", "entropyProduction_markov_adjoint_split"]],
    },
    observerLesson(model, figures),
  ];
}

function observerLesson(model, figures) {
  const support = ["Positive", "Sparse"];
  const policies = model.observerPolicies.map(([a,b,c]) => a + " → " + b + ", " + c);
  const exact = v => fraction(Math.round(120*v), 120);
  const pair = row => row.map(exact).join(", ");
  const inputs = model.observerModels.flatMap((models, k) => models.map((m, i) =>
    `<tr><th scope="row">${support[k]} ${i ? "Q" : "P"}</th><td>${exact(m.prior)}</td>` +
    [...m.move, ...m.read].map(row => `<td>${pair(row)}</td>`).join("") + "</tr>"
  )).join("");
  return {
    id: "observers", label: "Observers", chapter: "Two observers under feedback",
    question: "How much disagreement do the reports reveal?",
    lead: "Models P and Q move a hidden bit before each reading. Both follow the same policy. In 0 → 0, 1 the first action is 0. After report 0 take action 0, after report 1 take action 1.",
    controls: [
      {...range("Policy", 0, policies.length-1, 1), options: policies},
      {...range("Support", 0, 1, 0), options: support},
    ],
    view([policy, k]) {
      const data = model.observers(policy, k);
      const {initial, transition, sensor, reports, terminal, reverse, branches} = data;
      const total = initial + transition + sensor;
      const cell = value => value === null ?
        '<td aria-label="Zero probability branch">—</td>' : `<td>${decimal(value, 3)}</td>`;
      const rows = branches.map(b =>
        `<tr><th scope="row">${b.history}</th>` +
        [b.weight, b.referenceWeight, b.prior, b.reference].map(cell).join("") + "</tr>"
      ).join("");
      return {
        figure: figures.observerPlot(data),
        metrics: [["Path KL · nats", decimal(total, 5)], ["Share in reports", decimal(100*reports/total, 1) + "%"], ["Hidden · nats", decimal(terminal+reverse, 5)]],
        table: `<table><caption>Final bit given each pair of reports</caption>
          <thead><tr><th rowspan="2" scope="col">Pair</th><th colspan="2" scope="colgroup">Pair mass</th>
          <th colspan="2" scope="colgroup">Pr(bit = 1)</th></tr>
          <tr><th scope="col">P</th><th scope="col">Q</th><th scope="col">P</th><th scope="col">Q</th></tr></thead>
          <tbody>${rows}</tbody></table>`,
        observation: k ? "A dash marks an impossible pair under P. It contributes zero, even if Q expects it." :
          "Each model updates on the same pair. The last two columns give its posterior probability of state 1.",
      };
    },
    rule: "Prior + transitions + sensors = reports + final belief + reverse steps",
    why: "Both bars split the same path KL from P to Q. The reverse steps compare beliefs about the previous state given the next state and earlier reports. All conditional costs use weights from P.",
    try: "Select Sparse and compare 0 → 0, 1 with 0 → 0, 0. P always reports 0 first. Changing the unused action leaves both totals fixed, even though Q changes its predictions.",
    check: "With the default settings, pair 10 has probabilities 917/6000 under P and 113/500 under Q. Divide the mass of that pair ending in state 1 by its pair mass. The two answers are 335/917 and 236/339.",
    sourceTable: `<details><summary>Exact model probabilities</summary>
      <p>Entries give the probability of one. Each pair lists inputs 0 and 1 in order. The transition takes the previous state as input and the sensor takes the new state.</p>
      <table><thead><tr><th scope="col">Model</th><th scope="col">Prior</th>
      <th scope="col">Move 0</th><th scope="col">Move 1</th><th scope="col">Read 0</th><th scope="col">Read 1</th></tr></thead>
      <tbody>${inputs}</tbody></table></details>`,
    owners: [[formal+"perception_action_loop.lean", "pathLaw_KL", "pathLaw_KL_balance", "transcript_KL_eq_iff"]],
  };
}
