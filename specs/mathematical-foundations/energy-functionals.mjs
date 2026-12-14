// Finite probabilities, natural logarithms and one future step.
// Rows of likelihood are indexed by state, then by outcome.
const sum = xs => xs.reduce((a, b) => a + b, 0);

function vector(xs, size) {
  if (!Array.isArray(xs) || !size || xs.length !== size ||
      !Array.from(xs).every(Number.isFinite)) throw new RangeError("invalid vector");
}

function law(xs, size, positive = false) {
  vector(xs, size);
  if (xs.some(x => x < 0 || x > 1 || (positive && x === 0)) ||
      Math.abs(sum(xs) - 1) > 1e-12) throw new RangeError("invalid probability law or support");
}

function relativeEntropy(p, q) {
  return sum(p.map((x, i) => {
    if (x === 0) return 0;
    if (q[i] === 0) throw new RangeError("incompatible support");
    return x * (Math.log(x) - Math.log(q[i]));
  }));
}

// F(q,o). joint[s] = P(s,o) with o already observed, hence subnormalized.
export function variational(recognition, joint) {
  law(recognition, recognition.length);
  vector(joint, recognition.length);
  if (joint.some(x => x < 0) || sum(joint) <= 0 || sum(joint) > 1 + 1e-12)
    throw new RangeError("invalid evidence");
  return relativeEntropy(recognition, joint);
}

function outcomes({forecast, likelihood, preference}, states) {
  law(forecast, forecast.length, true);
  law(states, forecast.length);
  law(preference, preference.length, true);
  if (!Array.isArray(likelihood) || likelihood.length !== forecast.length)
    throw new RangeError("state axis");
  for (const row of likelihood) law(row, preference.length);
  return preference.map((_, o) => sum(states.map((p, s) => p * likelihood[s][o])));
}

// G(pi). Compute pragmatic cost minus mutual information directly.
export function expected(model) {
  const {forecast, likelihood, preference} = model;
  const predicted = outcomes(model, forecast);
  const cost = -sum(predicted.map((p, o) => p * Math.log(preference[o])));
  // A positive product r[s] A[s,o] can round to zero. Work in the log
  // domain for subnormal marginals. An unreachable column contributes zero.
  const logOutcome = predicted.map((mass, o) => {
    if (mass >= 2 ** -1022) return Math.log(mass);
    const logs = forecast.map((p, s) => Math.log(p) + Math.log(likelihood[s][o]));
    const peak = logs.reduce((a, b) => Math.max(a, b), -Infinity);
    return peak === -Infinity ? peak : peak + Math.log(sum(logs.map(x => Math.exp(x - peak))));
  });
  const information = sum(forecast.map((p, s) => p * sum(likelihood[s].map(
    (x, o) => x === 0 ? 0 : x * (Math.log(x) - logOutcome[o])))));
  return cost - information;
}

// Generalized objective. Each policy owns its observed VFE terms and a
// candidate future state law. Its outcome law must be recomputed from that law.
export function generalized(weights, prior, policies) {
  law(weights, policies.length);
  law(prior, policies.length, true);
  const value = relativeEntropy(weights, prior) + sum(weights.map((w, i) => {
    const {model, belief, observed} = policies[i];
    if (!Array.isArray(observed) || Array.from(observed).some(x => !Number.isFinite(x) || x < -1e-12))
      throw new RangeError("invalid observed terms");
    const predicted = outcomes(model, belief);
    const complexity = relativeEntropy(belief, model.forecast);
    const risk = relativeEntropy(predicted, model.preference);
    const ambiguity = -sum(belief.map((p, s) => p * sum(model.likelihood[s].map(
      x => x === 0 ? 0 : x * Math.log(x)))));
    return w * (sum(observed) + complexity + risk + ambiguity);
  }));
  if (!Number.isFinite(value)) throw new RangeError("nonfinite generalized score");
  return value;
}

// An interval containing every row score bounds the possible improvement.
// The real-valued theorem requires positive states and induced outcomes.
export function stateScores(model, candidate) {
  const {forecast, likelihood, preference} = model;
  const marginal = outcomes(model, candidate);
  if (candidate.includes(0) || marginal.includes(0))
    throw new RangeError("positive candidate and outcome support required");
  return candidate.map((z, s) => Math.log(z) - Math.log(forecast[s]) +
    sum(likelihood[s].map((x, o) => x === 0 ? 0 :
      x * (Math.log(marginal[o]) - Math.log(preference[o]) - Math.log(x)))));
}
