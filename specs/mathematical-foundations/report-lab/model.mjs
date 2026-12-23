// Pure finite-report calculations shared by the offline lab and its tests.
const EPS = 1e-12;
const sum = xs => xs.reduce((a, b) => a + b, 0);

function finite(name, value) {
  if (!Number.isFinite(value)) throw new RangeError(`invalid ${name}`);
  return value;
}

function probability(name, value) {
  finite(name, value);
  if (value < 0 || value > 1) throw new RangeError(`${name} must lie in [0, 1]`);
  return value;
}

/**
 * Fixed-baseline binary decisions under one common replacement budget t.
 * edges[y] = mu(false,y) - mu(true,y) for the baseline's reversal at report y.
 * rates[y] = probability that the challenger departs from the baseline at y.
 * Worst saving over arbitrary replacement laws:
 *   (1 - t) * sum(r_y * g_y) - t * max(r_y).
 */
export function safeReport({t, edges, rates}) {
  probability("t", t);
  if (!edges.length || edges.length !== rates.length)
    throw new RangeError("edges and rates need one entry per report");
  edges.forEach(edge => finite("edge", edge));
  rates.forEach(rate => probability("rate", rate));
  const nominal = sum(edges.map((edge, i) => edge * rates[i]));
  const peak = Math.max(...rates);
  const worst = (1 - t) * nominal - t * peak;
  const upside = sum(edges.map(edge => Math.max(edge, 0)));
  const best = Math.max(0, (1 - t) * upside - t);
  return {nominal, peak, worst, upside, best, protects: worst >= -EPS};
}

/** Optimal deterministic reversal: depart exactly on strictly profitable rows. */
export function safeRevise(edges) {
  if (!edges.length) throw new RangeError("need at least one report");
  edges.forEach(edge => finite("edge", edge));
  return edges.map(edge => (edge > 0 ? 1 : 0));
}

/**
 * Best saving with a hard limit of k purchases and nonnegative scores.
 * Returns one optimal subset, its value, a supporting price, and the dual bound.
 */
export function capacityReport({scores, capacity}) {
  if (!Array.isArray(scores) || !scores.length)
    throw new RangeError("scores need at least one offer");
  scores.forEach(score => finite("score", score));
  if (!Number.isInteger(capacity) || capacity < 0)
    throw new RangeError("capacity must be a nonnegative integer");
  const k = Math.min(capacity, scores.length);
  const order = scores
    .map((score, index) => ({score, index}))
    .filter(row => row.score > 0)
    .sort((left, right) => right.score - left.score || left.index - right.index);
  const selected = order.slice(0, k).map(row => row.index);
  const used = selected.map(index => scores[index]);
  const omitted = order.slice(k);
  const value = sum(used);
  const price = omitted.length ? Math.max(0, omitted[0].score) : 0;
  const bound = k * price + sum(scores.map(score => Math.max(score - price, 0)));
  if (Math.abs(bound - value) > EPS) throw new RangeError("supporting price failed");
  return {selected, value, price, bound, capacity: k};
}

/**
 * Two operating conditions and one purchased report chosen before the condition.
 * a and b are gain vectors on the same offers. A single report is chosen with
 * probability p for offer 0 and 1 - p for offer 1. An informed observer picks
 * the best option after learning the condition.
 */
export function mixtureLottery({a, b}) {
  if (!Array.isArray(a) || !Array.isArray(b) || !a.length || a.length !== b.length)
    throw new RangeError("a and b need one gain per offer");
  a.forEach(gain => finite("gain", gain));
  b.forEach(gain => finite("gain", gain));
  const bestA = Math.max(0, ...a);
  const bestB = Math.max(0, ...b);
  if (a.length !== 2) throw new RangeError("this lab uses two offers");
  const regret = (p, best, gains) =>
    best - (p * gains[0] + (1 - p) * gains[1]);
  const candidates = [0, 1];
  const slopeA = -(a[0] - a[1]);
  const slopeB = -(b[0] - b[1]);
  const delta = slopeA - slopeB;
  if (Math.abs(delta) > EPS) {
    const root = ((bestB - b[1]) - (bestA - a[1])) / delta;
    if (root > 0 && root < 1) candidates.push(root);
  }
  const value = p => Math.max(regret(p, bestA, a), regret(p, bestB, b));
  let p = candidates[0];
  for (const candidate of candidates) if (value(candidate) < value(p) - EPS) p = candidate;
  return {
    p, regretA: regret(p, bestA, a), regretB: regret(p, bestB, b),
    worst: value(p), candidates,
  };
}

/**
 * Sharp two-budget guarantee for a nominal saving G, replacement budget t and
 * source total-variation radius rho:
 *   max(0, (1 - t) * (G - 2 * rho) - t).
 * Strict improvement holds exactly when G > 2 * rho and
 * t < (G - 2 * rho) / (1 + G - 2 * rho).
 */
export function sourceUncertainty({G, t, rho}) {
  finite("G", G);
  finite("rho", rho);
  probability("t", t);
  if (G < 0) throw new RangeError("G must be nonnegative");
  if (rho < 0) throw new RangeError("rho must be nonnegative");
  const excess = G - 2 * rho;
  const raw = (1 - t) * excess - t;
  const robust = Math.abs(raw) <= EPS ? 0 : Math.max(0, raw);
  const feasible = excess > EPS;
  const threshold = feasible ? excess / (1 + excess) : 0;
  const strictlyBetter = feasible && (1 - t) * excess - t > EPS;
  return {
    G, t, rho, excess, raw, robust, feasible,
    rhoThreshold: G / 2, threshold, strictlyBetter,
  };
}

/**
 * RadiusReport.deficit: mass that must leave the nominal-retained table
 * (1 - t) * mu before the replacement step can reach nu.
 */
export function radiusDeficit({mu, nu, t}) {
  probability("t", t);
  if (!Array.isArray(mu) || !Array.isArray(nu) || !mu.length || mu.length !== nu.length)
    throw new RangeError("mu and nu need one mass per cell");
  mu.forEach(mass => probability("mu", mass));
  nu.forEach(mass => probability("nu", mass));
  if (Math.abs(sum(mu) - 1) > EPS) throw new RangeError("mu must sum to 1");
  if (Math.abs(sum(nu) - 1) > EPS) throw new RangeError("nu must sum to 1");
  return sum(mu.map((mass, i) => Math.max((1 - t) * mass - nu[i], 0)));
}

/** RadiusReport.possible_iff: a final law is attainable iff deficit <= (1 - t) * rho. */
export function sourceAttainable({mu, nu, t, rho}) {
  finite("rho", rho);
  if (rho < 0) throw new RangeError("rho must be nonnegative");
  const deficit = radiusDeficit({mu, nu, t});
  const budget = (1 - t) * rho;
  return {deficit, budget, attainable: deficit <= budget + EPS};
}
