import test from "node:test";
import assert from "node:assert/strict";
import { variational, expected, generalized } from "./energy-functionals.mjs";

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
