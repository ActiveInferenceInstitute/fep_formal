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
  const information = sum(forecast.map((p, s) => p * relativeEntropy(likelihood[s], predicted)));
  return cost - information;
}

// Generalized objective. Each policy owns its observed VFE terms and a
// candidate future state law. Its outcome law must be recomputed from that law.
export function generalized(weights, prior, policies) {
  law(weights, policies.length);
  law(prior, policies.length, true);
  return relativeEntropy(weights, prior) + sum(weights.map((w, i) => {
    const {model, belief, observed} = policies[i];
    if (!Array.isArray(observed) || !Array.from(observed).every(Number.isFinite))
      throw new RangeError("invalid observed terms");
    const predicted = outcomes(model, belief);
    const complexity = relativeEntropy(belief, model.forecast);
    const risk = relativeEntropy(predicted, model.preference);
    const ambiguity = -sum(belief.map((p, s) => p * sum(model.likelihood[s].map(
      x => x === 0 ? 0 : x * Math.log(x)))));
    return w * (sum(observed) + complexity + risk + ambiguity);
  }));
}
