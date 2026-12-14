import test from "node:test";
import assert from "node:assert/strict";
import { variational, expected, generalized, stateScores } from "./energy-functionals.mjs";

const fair = [0.5, 0.5];
const certain = [1, 0];
const blind = { forecast: fair, likelihood: [fair, fair], preference: fair };
const reveal = { ...blind, likelihood: [[1, 0], [0, 1]], preference: [0.75, 0.25] };
const future = (model, belief) => generalized([1], [1], [{model, belief, observed: []}]);
const close = (x, y) => assert.ok(Math.abs(x - y) < 1e-12, [x, y].join(" vs "));

test("observed free energy is minimized by the posterior", () => {
  // Unnormalized joint masses at one specific observation.
  close(variational([0.8, 0.2], [0.4, 0.1]), Math.log(2));
  close(variational(certain, [0.4, 0.1]), -Math.log(0.4));
  assert.throws(() => variational(fair, [0, 0]), /evidence/);
  assert.throws(() => variational(fair, [0.5, 0]), /support/);
});

test("the same observable law can hide a strict state-complexity gap", () => {
  close(expected(blind), Math.log(2));
  close(future(blind, fair), Math.log(2));
  close(future(blind, certain), 2 * Math.log(2));
});

test("a changed candidate can also lower the future term with a revealing sensor", () => {
  close(expected(reveal), 0.5 * Math.log(4 / 3));
  close(future(reveal, reveal.preference), 0.75 * Math.log(1.5) - 0.25 * Math.log(2));
  assert.ok(future(reveal, reveal.preference) < expected(reveal));
});

test("predictive specialization holds across asymmetric rectangular sensors", () => {
  for (let i = 1; i < 20; i++) {
    const model = { forecast: [i / 20, 1 - i / 20],
      likelihood: [[0.8, 0.2, 0], [0.1, 0.2, 0.7]], preference: [0.2, 0.5, 0.3] };
    close(future(model, model.forecast), expected(model));
  }
});

test("policy KL and all observed terms survive the predictive reduction", () => {
  const w = [0.75, 0.25];
  const past = variational(fair, [0.25, 0.25]);
  const total = generalized(w, fair, [
    {model: blind, belief: fair, observed: [past, past]},
    {model: reveal, belief: fair, observed: [past]},
  ]);
  close(total, 0.75 * Math.log(1.5) - 0.25 * Math.log(2) +
    0.75 * (2 * past + expected(blind)) + 0.25 * (past + expected(reveal)));
});

test("invalid probabilities, unsupported laws and wrong axes fail explicitly", () => {
  for (const preference of [[0.7, 0.7], [1.1, -0.1], [NaN, 0], [0, 1], [1], []])
    assert.throws(() => expected({...blind, preference}));
  assert.throws(() => expected({...blind, likelihood: [fair]}));
  assert.throws(() => future(blind, [0, 0]));
  assert.throws(() => generalized(fair, fair, []));
  assert.throws(() => generalized([1], [1], [{model: blind, belief: fair, observed: [NaN]}]));
});

test("rare outcomes do not turn an underflowed product into disjoint support", () => {
  const tiny = {forecast: [1e-200, 1], likelihood: [[1e-200, 1], [0, 1]], preference: fair};
  close(expected(tiny), Math.log(2));
  close(future(tiny, tiny.forecast), expected(tiny));
});

test("observed discrete costs must be nonnegative and the total must be finite", () => {
  for (const observed of [[-2], [Number.MAX_VALUE, Number.MAX_VALUE]]) {
    assert.throws(() => generalized([1], [1], [{model: blind, belief: fair, observed}]),
      RangeError);
  }
});

test("a revealing sensor is optimized by the normalized geometric mean", () => {
  for (const n of [2, 3, 5]) {
    const forecast = Array.from({length:n}, (_, i) => 2*(i+1)/(n*(n+1)));
    const preference = forecast.toReversed();
    const likelihood = forecast.map((_,i) => forecast.map((_,j) => Number(i === j)));
    const model = {forecast, preference, likelihood};
    const roots = forecast.map((r,i) => Math.sqrt(r * preference[i]));
    const z = roots.reduce((a,b) => a+b);
    const optimum = roots.map(x => x/z);
    const minimum = future(model, optimum);
    close(minimum, -2*Math.log(z));
    assert.ok(minimum < expected(model));
    for (const candidate of [forecast, preference, likelihood[0]]) {
      close(future(model, candidate), minimum + 2*variational(candidate, optimum));
    }
  }
});

test("state scores decompose excess cost and bound possible improvement", () => {
  const model = {forecast:[0.2,0.3,0.5],preference:[0.4,0.6],
    likelihood:[[1,0],[0.7,0.3],[0.1,0.9]]};
  const marginal = b => model.preference.map((_,o) =>
    b.reduce((s,v,i) => s + v*model.likelihood[i][o],0));
  const z = [0.4,0.2,0.4];
  const scores = stateScores(model,z);
  for (const b of [[0.25,0.25,0.5],[0,1,0],z]) {
    const tilt = scores.reduce((s,x,i) => s+(b[i]-z[i])*x,0);
    const excess = future(model,b) - future(model,z);
    close(excess, variational(b,z) + variational(marginal(b),marginal(z)) + tilt);
    assert.ok(-excess <= Math.max(...scores)-Math.min(...scores)+1e-12);
  }
  const r = Math.sqrt(3)/(1+Math.sqrt(3));
  const [left,right] = stateScores(reveal,[r,1-r]);
  close(left,right);
});

test("the interval bound requires positive reference state and outcome masses", () => {
  assert.throws(() => stateScores(blind, certain), RangeError);
  assert.throws(() => stateScores({...blind, likelihood:[certain,certain]}, fair), RangeError);
});

test("unreachable outcomes still enter the preference normalizer", () => {
  // The manuscript's three-outcome example. Both likelihood rows have
  // binary entropy H(0.2), while their marginal has entropy H(0.32).
  const binary = p => -p * Math.log(p) - (1-p) * Math.log(1-p);
  const forecast = [0.8, 0.2];
  const likelihood = [[0, 0.2, 0.8], [0, 0.8, 0.2]];
  const information = binary(0.32) - binary(0.2);
  const utility = 0.68 - 0.32;
  const score = utility + information;
  const weights = [1, Math.exp(-1), Math.exp(1)];
  const z = weights.reduce((x, y) => x + y);
  const model = {forecast, likelihood, preference: weights.map(x => x / z)};
  const cost = expected(model);
  close(cost, Math.log(z) - score);
  close(cost, future(model, forecast));
  assert.equal(cost.toFixed(6), "0.921139");
  const restricted = expected({
    forecast, likelihood: likelihood.map(row => row.slice(1)),
    preference: weights.slice(1).map(x => x / (z - 1)),
  });
  close(cost - restricted, Math.log(z / (z - 1)));
});
