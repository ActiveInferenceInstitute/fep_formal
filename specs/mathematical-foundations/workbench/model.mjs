// Numerical mirrors. No DOM, network, proof status or display rounding here.
export function continuousExample(level, extra, precision) {
  // Integrate f_t(x)=1+t(2x-1) exactly on each cell by its midpoint.
  const bins = 2 ** level;
  const information = [0, 0];
  const codingCost = [0, 0];
  for (let side = 0; side < 2; side++) {
    const n = bins * (side ? 2 ** extra : 1);
    const h = 0.5 / n;
    for (let i = 0; i < n; i++) {
      const x = 0.5 * side + (i + 0.5) * h;
      const a = 1 + 0.75 * (2 * x - 1),
        b = 2 - a;
      for (let j = 0; j < 2; j++) {
        const w = j ? 1 / 6 : 5 / 6;
        const m = w * a + (1 - w) * b;
        information[j] += h * (w * a * Math.log(a / m) + (1 - w) * b * Math.log(b / m));
        codingCost[j] -= h * m * Math.log(h);
      }
    }
  }
  // Integral of f log f relative to the unit interval. Reflection exchanges
  // the two policies, so the continuous scores agree.
  const primitive = (x) => x * x * (Math.log(x) - 0.5);
  const entropyCost = (t) => (primitive(1 + t) - primitive(1 - t)) / (4 * t);
  const limit = entropyCost(0.5) - entropyCost(0.75);
  const pair = (left, right) => {
    const odds = Math.log(1.1) - precision * (left - right);
    return { scores: [left, right], odds, p: 1 / (1 + Math.exp(-odds)) };
  };
  const corrected = pair(-information[0], -information[1]);
  const raw = pair(codingCost[0] - information[0], codingCost[1] - information[1]);
  const continuous = pair(limit, limit);
  return {
    bins,
    right: bins * 2 ** extra,
    raw,
    corrected,
    continuous,
    bias: (-precision * extra * Math.LN2) / 4,
    mesh: 0.5 / bins,
    maxError: Math.max(...corrected.scores.map((x) => Math.abs(x - limit))),
  };
}

export function discountedBound(beta, charge, x) {
  // Equivalent to beta * (expm1(x) + 2c) / (expm1(x) + 2(1-beta)).
  // Negative exponentials avoid overflow even when precision is very large.
  const e = Math.exp(-x);
  const delta = -Math.expm1(-x);
  return Math.min(beta, (beta * (delta + 2 * charge * e)) / (delta + 2 * (1 - beta) * e));
}

export function resolutionPlan(beta, charge, target, slope, level) {
  const diameter = 2 ** (-level - 1);
  const bound = discountedBound(beta, charge, slope * diameter);
  const floor = discountedBound(beta, charge, 0);
  const units = 1_000_000;
  const grid = [beta, charge, target].map((x) => Math.round(x * units));
  const [b, c, t] = grid;
  const onGrid = [beta, charge, target].every((x, i) => grid[i] / units === x);
  const remaining = onGrid ? (units - b - c) / units : 1 - beta - charge;
  const sensitivity = (beta * Math.max(0, remaining)) / (2 * (1 - beta) ** 2);
  const common = { bound, diameter, floor, sensitivity, meets: bound <= target };
  if (target >= beta) return { ...common, status: "all", first: 0 };
  const slack = onGrid
    ? (t * (units - b) - b * c) / (units * units)
    : target * (1 - beta) - beta * charge;
  // Resolve equality on the finite UI grid using integer units, even when
  // the floating products are a few ulps apart.
  const scale = Math.max(target * (1 - beta), beta * charge);
  const tiny = onGrid ? slack === 0 : Math.abs(slack) <= 16 * Number.EPSILON * scale;
  if (!tiny && slack < 0) return { ...common, status: "infeasible", first: null, meets: false };
  if (slope === 0) return { ...common, status: "all", first: 0, meets: true };
  if (tiny) return { ...common, status: "limit", first: null, meets: false, maxDiameter: 0 };
  const maxDiameter = Math.log1p((2 * slack) / (beta - target)) / slope;
  const first = Math.max(0, Math.ceil(-Math.log2(maxDiameter) - 1));
  return { ...common, status: "finite", maxDiameter, first, meets: level >= first };
}

export function resetExample(beta, overlap, depth) {
  // The initial loss is measured before the first action. Evaluate the
  // finite prefix independently of the geometric closed form.
  let prefix = 0;
  for (let i = 0; i < depth; i++) prefix += (1 - beta) * beta ** i * (1 - overlap ** i);
  const gap = (beta * (1 - overlap)) / (1 - beta * overlap);
  const survival = overlap ** depth,
    tail = beta ** depth;
  // Compute the omitted part directly. Subtraction loses deep tails.
  const omitted = tail * (1 - survival + survival * gap);
  return { gap, prefix, omitted, tail, survival, horizon: 1 / (1 - beta) };
}

export function calibrationExample(shape, radius, ratio) {
  const square = shape === "square";
  const states = square
    ? [
        [1, 1],
        [1, -1],
        [-1, 1],
        [-1, -1],
      ].map(([u, v]) => [u, -u, v, -v].map((x) => (1 + x * radius) / 4))
    : Array.from({ length: 4 }, (_, i) => Array.from({ length: 4 }, (_, j) => +(i === j)));
  const edges = square
    ? [
        [0, 3],
        [1, 2],
      ]
    : [
        [0, 1],
        [0, 2],
        [0, 3],
        [1, 2],
        [1, 3],
        [2, 3],
      ];
  // A single coordinate (square) or balanced cut (simplex) reaches the
  // upper bound on the increase for this symmetric family of channels.
  const decision = square ? [1, -1, 0, 0] : [1, 1, -1, -1];
  const dot = (p) => p.reduce((s, x, i) => s + x * decision[i], 0);
  let variation = 0,
    risk = 0;
  for (const [a, b] of edges) {
    for (const [left, right] of [
      [a, b],
      [b, a],
    ]) {
      const p = states[left],
        q = states[right];
      const s = 1 / (1 + ratio),
        t = ratio / (1 + ratio);
      // Both distances to a mixture scale with the distance between its
      // endpoints. The Jensen gap of max(0,z) is the smaller opposing mass.
      // These forms avoid subtracting almost equal risks on small squares.
      const distance = p.reduce((sum, x, i) => sum + Math.abs(x - q[i]), 0) / 2;
      variation += 2 * s * t * distance;
      const a = dot(p),
        b = dot(q);
      if (a * b < 0) risk += Math.min(s * Math.abs(a), t * Math.abs(b));
    }
  }
  variation /= 2 * edges.length;
  risk /= 2 * edges.length;
  const collapsed = square && radius === 0;
  return {
    states,
    edges,
    decision,
    variation,
    risk,
    factor: collapsed ? null : variation / risk,
    optimum: collapsed ? null : square ? 4 : 3,
  };
}

export function menuExample(table, budget) {
  const row = table.frontier[Math.min(budget, table.frontier.length - 1)];
  const words = row.menu ?? [];
  const signatures = table.points.map((_, j) => words.map((word) => word[j]).join(""));
  const pairs = [];
  for (let a = 0; a < signatures.length; a++) {
    for (let b = a + 1; b < signatures.length; b++) {
      pairs.push({ a, b, test: words.findIndex((word) => word[a] !== word[b]) });
    }
  }
  return {
    minimum: table.minimum,
    frontier: table.frontier.map((r) => r.margin),
    ceiling: table.ceiling,
    points: table.points,
    menu: row.menu,
    margin: row.margin,
    tests: words.map((word) => ({ word, ...table.cuts[word] })),
    signatures,
    pairs,
  };
}

// Vary both errors as the effective horizon increases by powers of ten.
// Use the exact complement h directly to avoid subtractive cancellation.
export function scalingExample(kappa, eta, a, b, decade) {
  const points = Array.from({ length: 13 }, (_, i) => {
    const h = 10 ** -i;
    const planning = kappa * h ** a;
    const execution = eta * h ** b;
    const x = Math.log1p(2 * planning);
    const bound = (1 - h) * Math.min(1, (planning + execution) / (h + planning));
    const critical = (1 - h) * Math.min(1, (kappa + eta) / (1 + kappa));
    return { horizon: 10 ** i, x, execution, bound, critical };
  });
  const slow = (kappa > 0 && a < 1) || (eta > 0 && b < 1);
  const plan = a === 1 ? kappa : 0;
  const run = b === 1 ? eta : 0;
  return {
    points,
    current: points[decade],
    limit: slow ? 1 : Math.min(1, (plan + run) / (1 + plan)),
  };
}
