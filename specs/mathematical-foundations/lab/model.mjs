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
