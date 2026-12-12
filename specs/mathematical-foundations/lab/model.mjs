// Pure calculations for the finite examples. A step of scaling adjusts one margin.
export function readings(e, n) {
  const blank = e ** n;
  return {
    bits: 1 - blank,
    copied: n === 0 ? 0 : 1 - e,
    gain: n === 0 ? 0 : e ** (n - 1) * (1 - e),
    risk: blank / 2,
  };
}

export function sensors(a, b) {
  const branches = [a, b].map(price => Math.min(price, 1 / 2));
  const committed = branches.map(cost => (cost + 1 / 2) / 2);
  const adaptive = (branches[0] + branches[1]) / 2;
  return { branches, committed, adaptive, saving: Math.min(...committed) - adaptive };
}

export function refinement(p, share) {
  const law = [p, (1 - p) * share, (1 - p) * (1 - share)];
  const tangent = [1, -share, -(1 - share)];
  return {
    law, tangent,
    before: 1 / p + 1 / (1 - p),
    after: tangent.reduce((s, v, i) => s + v * v / law[i], 0),
    squared: tangent.reduce((s, v) => s + v * v, 0),
  };
}

export function scaling(steps, diagonal) {
  // Row-major joint masses. For two atoms, TV is the absolute first-coordinate error.
  const target = [5 / 13, 8 / 13];
  const groups = [[[0, 1], [2, 3]], [[0, 2], [1, 3]]];
  const x = diagonal ? [1 / 2, 0, 0, 1 / 2] : [2 / 6, 1 / 6, 1 / 6, 2 / 6];
  const trace = [];
  for (let k = 0; k <= steps; k++) {
    const errors = groups.map(([[i, j]], axis) => Math.abs(x[i] + x[j] - target[axis]));
    trace.push({ mass: x.slice(), errors, residual: Math.max(...errors) });
    if (k === steps) break;
    const t = target[k % 2];
    groups[k % 2].forEach(([i, j], index) => {
      const factor = (index === 0 ? t : 1 - t) / (x[i] + x[j]);
      x[i] *= factor;
      x[j] *= factor;
    });
  }
  return trace;
}

export function cycle(p, n) {
  const q = 3 / 4 - p;
  // Compute extended KL before taking a log. The zero-step path has no edges.
  const cost = n === 0 ? 0 : p === 0 || q === 0 ? Infinity : n * (p - q) * Math.log(p / q);
  return { p, q, cost, current: (p - q) / 3 };
}

// Prior probability of one, then transition and sensor probabilities of one.
// Rows select an action, columns select the binary input to that kernel.
export const observerModels = [
  [
    {prior: 2/5, move: [[1/4, 4/5], [1/2, 2/3]], read: [[1/6, 3/4], [2/5, 4/5]]},
    {prior: 3/5, move: [[1/3, 3/5], [3/4, 7/8]], read: [[1/3, 4/5], [1/4, 2/3]]},
  ],
  [
    {prior: 0, move: [[0, 0], [1/2, 0]], read: [[0, 1], [1/4, 1]]},
    {prior: 1/3, move: [[1/4, 2/5], [2/3, 1/3]], read: [[1/3, 0], [1/2, 1]]},
  ],
];

export const observerPolicies = Array.from({length: 8}, (_, k) => [k >> 2, (k >> 1) & 1, k & 1]);

// Predict the output and reconstruct the input given either output.
function binaryStep(p, kernel) {
  const one = (1-p)*kernel[0] + p*kernel[1];
  return {
    mass: [1-one, one],
    posterior: [one === 1 ? null : p*(1-kernel[1])/(1-one), one === 0 ? null : p*kernel[1]/one],
  };
}

function logTerm(p, q) {
  if (p === 0) return 0;
  if (!(q > 0)) throw RangeError("The reference misses an occupied atom");
  return p * Math.log(p/q);
}

function meanRowKL(weights, p, q) {
  return weights.reduce((s, w, i) => w === 0 ? s : s + w * (
    logTerm(p[i], q[i]) + logTerm(1-p[i], 1-q[i])
  ), 0);
}

export function observers(policy, support) {
  const [p, q] = observerModels[support], actions = observerPolicies[policy];
  const initial = logTerm(p.prior, q.prior) + logTerm(1-p.prior, 1-q.prior);
  const branches = [];
  let transition = 0, sensor = 0, reverse = 0;
  function visit(history, weight, referenceWeight, prior, reference) {
    if (history.length === 2) {
      branches.push({history, weight, referenceWeight, prior, reference});
      return;
    }
    const a = actions[history === "" ? 0 : 1 + Number(history)];
    // A missing branch has no posterior. Propagate its zero weight separately.
    const next = prior === null ? null : binaryStep(prior, p.move[a]);
    const other = binaryStep(reference, q.move[a]);
    if (weight > 0) {
      transition += weight * meanRowKL([1-prior, prior], p.move[a], q.move[a]);
      sensor += weight * meanRowKL(next.mass, p.read[a], q.read[a]);
      reverse += weight * meanRowKL(next.mass, next.posterior, other.posterior);
    }
    const report = next && binaryStep(next.mass[1], p.read[a]);
    const alternative = binaryStep(other.mass[1], q.read[a]);
    for (const y of [0, 1]) {
      visit(history + y, report ? weight * report.mass[y] : 0,
        referenceWeight * alternative.mass[y], report ? report.posterior[y] : null,
        alternative.posterior[y]);
    }
  }
  visit("", 1, 1, p.prior, q.prior);
  const reports = branches.reduce((s, b) => s + logTerm(b.weight, b.referenceWeight), 0);
  const terminal = meanRowKL(branches.map(b => b.weight),
    branches.map(b => b.prior), branches.map(b => b.reference));
  return {initial, transition, sensor, reports, terminal, reverse, branches};
}
