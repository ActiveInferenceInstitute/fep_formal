import test from "node:test";
import assert from "node:assert/strict";
import {cycle, readings, refinement, scaling, sensors} from "./model.mjs";
import * as model from "./model.mjs";
import * as figures from "./figures.mjs";
import {lessons} from "./lessons.mjs";
import {results} from "./reader.mjs";

const near = (x, y) => assert.ok(Math.abs(x - y) < 1e-12, x + " differs from " + y);

test("enumerate all blank patterns, including zero and one erasure probability", () => {
  for (let i = 0; i <= 8; i++) {
    const e = i / 8;
    let paths = [[false, 1]], total = 0;
    for (let n = 1; n <= 8; n++) {
      paths = paths.flatMap(([known, p]) => [[known, p * e], [true, p * (1 - e)]]);
      const revealed = paths.reduce((s, [known, p]) => known ? s + p : s, 0);
      const r = readings(e, n);
      near(r.bits, revealed);
      near(r.gain, revealed - total);
      near(r.risk, (1 - revealed) / 2);
      near(r.copied, readings(e, 1).bits);
      total = revealed;
    }
  }
});

test("enumerate legal actions in each group, including mismatched purchases and stops", () => {
  for (let i = 0; i <= 12; i++) for (let j = 0; j <= 12; j++) {
    const a = i/16, b = j/16, r = sensors(a, b);
    const cost = (g, action) => action === -1 ? 1/2 :
      [a, b][action] + (action === g ? 0 : 1/2);
    const best = menu => Math.min(...menu.flatMap(x =>
      menu.map(y => (cost(0, x) + cost(1, y))/2)));
    near(r.adaptive, best([-1, 0, 1]));
    near(r.committed[0], best([-1, 0]));
    near(r.committed[1], best([-1, 1]));
    near(r.saving, Math.max(0, 1/2 - Math.max(a, b))/2);
  }
  assert.equal(sensors(1/8, 1/4).adaptive, 3/16);
  assert.equal(sensors(1/8, 1/2).saving, 0);
});

test("the split preserves mass, tangency and Fisher energy throughout the controls", () => {
  for (let i = 2; i <= 10; i++) for (let j = 2; j <= 6; j++) {
    const r = refinement(i/12, j/8);
    near(r.law.reduce((a,b) => a+b), 1);
    near(r.tangent.reduce((a,b) => a+b), 0);
    near(r.before, r.after);
    assert.ok(r.squared < 2);
  }
  near(refinement(1/3, 1/2).after, 9/2);
});

test("each positive half-step fits one margin and preserves the cross ratio", () => {
  const trace = scaling(12, false);
  for (const [step, {mass, errors}] of trace.entries()) {
    const [a,b,c,d] = mass;
    near(a+b+c+d, 1);
    near(a*d/(b*c), 4);
    if (step !== 0) near(errors[(step-1)%2], 0);
    if (step === 1) [10,5,8,16].forEach((k, i) => near(mass[i], k/39));
    if (step === 12) [4,1,4,4].forEach((k,i) => assert.ok(Math.abs(mass[i] - k/13) < 1e-6));
  }
  near(trace[1].residual, 2/13);
  for (const [i, row] of scaling(12, true).entries()) {
    if (i === 0) continue;
    near(row.mass[0], (i%2 ? 5 : 8)/13);
    near(row.mass[1]+row.mass[2], 0);
    near(row.residual, 3/13);
  }
});

test("direct forward and reversed path probabilities reproduce path KL", () => {
  for (let i = 0; i <= 12; i++) {
    const p = i/16, q = 3/4-p;
    let paths = [[1,1]];
    for (let n = 0; n <= 5; n++) {
      const kl = paths.reduce((s,[a,b]) => a === 0 ? s : s + a * Math.log(a/b), 0);
      const value = cycle(p, n).cost;
      if (kl === Infinity) assert.equal(value, Infinity);
      else near(value, kl);
      paths = paths.flatMap(([a,b]) => [[a*p,b*q], [a*q,b*p], [a/4,b/4]]);
    }
  }
  near(cycle(1/2, 4).cost, Math.LN2);
});

test("all selectable settings render complete figures with finite coordinates", () => {
  let count = 0;
  for (const {controls: [a,b], view} of lessons(model, figures)) {
    for (let i = a.min; i <= a.max; i++) for (let j = b.min; j <= b.max; j++) {
      const result = view([i,j]);
      assert.match(result.figure, /^<svg .*role="img".*aria-label=/);
      assert.doesNotMatch(JSON.stringify(result), /NaN|undefined|Infinity/);
      assert.equal(result.metrics.length, 3);
      count++;
    }
  }
  assert.equal(count, 497);
});

test("two observers agree with direct enumeration of the 32 paths for every policy and support", () => {
  const mass = (p, x) => x ? p : 1-p;
  for (const [i, [a,b,c]] of model.observerPolicies.entries()) {
    for (const [k, pair] of model.observerModels.entries()) {
      const data = model.observers(i, k);
      let total = 0;
      for (const {history, weight, referenceWeight, prior, reference} of data.branches) {
        const [y,z] = Array.from(history, Number), action = y ? c : b;
        const probabilities = [0,0], ones = [0,0];
        for (const x of [0,1]) for (const u of [0,1]) for (const v of [0,1]) {
          const [p,q] = pair.map((m, j) => {
            const path = mass(m.prior, x) * mass(m.move[a][x], u) * mass(m.read[a][u], y)
              * mass(m.move[action][u], v) * mass(m.read[action][v], z);
            probabilities[j] += path;
            ones[j] += v*path;
            return path;
          });
          if (p > 0) total += p * Math.log(p/q);
        }
        near(weight, probabilities[0]);
        near(referenceWeight, probabilities[1]);
        if (weight === 0) assert.equal(prior, null);
        else near(prior, ones[0]/weight);
        near(reference, ones[1]/referenceWeight);
      }
      near(data.initial + data.transition + data.sensor, total);
      near(data.reports + data.terminal + data.reverse, total);
    }
  }
});

test("the switching observer example matches the independent rational filters and all six KL terms", () => {
  const m = model.observers(1, 0);
  assert.deepEqual(model.observerPolicies[1], [0,0,1]);
  const branch = m.branches.find(b => b.history === "10");
  near(branch.weight, 917/6000);
  near(branch.referenceWeight, 113/500);
  near(branch.prior, 335/917);
  near(branch.reference, 236/339);
  near(m.initial, 0.08109302162163282);
  near(m.transition, 0.12850940733615687);
  near(m.sensor, 0.08823612188524044);
  near(m.reports, 0.054224400865771225);
  near(m.terminal, 0.07801082920591487);
  near(m.reverse, 0.16560332077134415);
});

test("sparse observers leave null posteriors blank and ignore the unused continuation", () => {
  const page = lessons(model, figures).find(p => p.id === "observers");
  const active = model.observers(1, 1), other = model.observers(0, 1);
  assert.deepEqual(active.branches.map(b => b.weight), [1,0,0,0]);
  assert.notEqual(active.branches[2].referenceWeight, other.branches[2].referenceWeight);
  for (const key of ["initial","transition","sensor","reports","terminal","reverse"]) {
    near(active[key], other[key]);
  }
  const html = results(page.view([1,1]));
  assert.match(html, /<caption>Final bit/);
  assert.equal(html.match(/Zero probability branch/g).length, 3);
  assert.match(results(page.view([1,0])), /<th scope="row">10<\/th><td>0.153<\/td><td>0.226<\/td><td>0.365<\/td><td>0.696<\/td>/);
});
