/** Check the integer decision tree embedded in the offline experiment. */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import vm from "node:vm";

const html = readFileSync(new URL("sensing.html", import.meta.url), "utf8");
const model = html.match(/<script id="model">([\s\S]*?)<\/script>/)[1];
const plan = vm.runInNewContext(model + "\nplan");

function close(actual, expected) {
  assert.ok(Math.abs(actual - expected) < 1e-11, actual + " versus " + expected);
}

test("A second chance changes the first decision", () => {
  const one = plan(25, 75, 50, 1);
  assert.equal(one.move, "Stop");
  close(one.cost, .25);
  close(one.sense, .30);
  const two = plan(25, 75, 50, 2);
  assert.equal(two.move, "Read");
  close(two.cost, .225);
  close(two.count, 1.375);
  const [low, high] = two.branches;
  close(low.probability, .625);
  close(low.belief, .1);
  assert.equal(low.move, "Stop");
  assert.equal(low.guess, "0");
  close(high.probability, .375);
  close(high.belief, .5);
  assert.equal(high.move, "Read");
  close(high.cost, .3);
});

test("Exact ties stop, including zero cost and certain priors", () => {
  for (const n of [1, 2, 10]) {
    const fair = plan(50, 75, 250, n);
    assert.equal(fair.move, "Tie");
    assert.equal(fair.guess, "either");
    assert.equal(fair.count, 0);
    assert.equal(fair.sense, fair.stop);
    for (const b of [0, 100]) {
      const certain = plan(b, 99, 0, n);
      assert.equal(certain.move, "Tie");
      assert.equal(certain.cost, 0);
      assert.equal(certain.count, 0);
    }
  }
  assert.equal(plan(50, 75, 249, 1).move, "Read");
  assert.equal(plan(50, 75, 251, 1).move, "Stop");
  const terminal = plan(50, 75, 1, 0);
  assert.equal(terminal.move, "Stop");
  assert.equal(terminal.sense, null);
  assert.equal(terminal.branches.length, 0);
});

// Independent replay using normalized Bayes updates and no state sharing.
// Evaluate the two possible hidden states via error probability plus fees.
function replay(b, p, c, n) {
  const loss = Math.min(b, 1 - b);
  const stop = {error:loss, count:0};
  if (!n) return stop;
  const yes = b * p + (1 - b) * (1 - p);
  const left = replay(b * (1 - p) / (1 - yes), p, c, n - 1);
  const right = replay(b * p / yes, p, c, n - 1);
  const error = (1 - yes) * left.error + yes * right.error;
  const count = 1 + (1 - yes) * left.count + yes * right.count;
  return loss <= error + c * count + 1e-13 ? stop : {error, count};
}

test("Values and reading counts agree with full binary trees and mirrored beliefs", () => {
  for (const b of [1, 15, 25, 50, 61, 88])
    for (const p of [51, 65, 75, 93, 99])
      for (const fee of [5, 30, 50, 250, 500]) {
        let previous = 1;
        for (let n = 0; n <= 10; n++) {
          const row = plan(b, p, fee, n);
          const other = plan(100-b, p, fee, n);
          const check = replay(b/100, p/100, fee/1000, n);
          close(row.cost, check.error + fee/1000 * check.count);
          close(row.count, check.count);
          close(row.cost, other.cost);
          close(row.count, other.count);
          assert.equal(row.move, other.move);
          assert.ok(row.cost <= previous + 1e-14);
          assert.ok(row.count >= 0 && row.count <= n);
          previous = row.cost;
          if (n) {
            const [low, high] = row.branches;
            close(low.probability + high.probability, 1);
            close(low.probability * low.belief + high.probability * high.belief, b/100);
          }
        }
      }
});

test("Prior grid has a single strict reading interval, expanding with budget", () => {
  for (const [p,fee] of [[75,50],[75,250],[65,15],[99,0],[51,5]]) {
    let before = [];
    for (let n = 0; n <= 10; n++) {
      const read = [];
      for (let b = 0; b <= 100; b++)
        if (plan(b,p,fee,n).move === "Read") read.push(b);
      if (read.length) assert.equal(read.at(-1) - read[0] + 1, read.length);
      for (const b of before) assert.ok(read.includes(b));
      before = read;
    }
  }
});

test("Reject invalid input grids", () => {
  for (const args of [[-1,75,5,0],[101,75,5,0],[10,50,5,0],[10,100,5,0],
    [10,75,-1,0],[10,75,5,1.5],[10,75,5,11],[10,75,5,-1]])
    assert.throws(() => plan(...args), {name:"RangeError"});
});

test("The quarter prior gives the exact paired-horizon gap", () => {
  for (let n = 0; n <= 10; n++) {
    const row = plan(25, 75, 50, n);
    close(row.cost, .21 + .04 * (.375 ** Math.floor(n/2)));
    assert.equal(row.future, n < 2 ? "unknown" : "read");
  }
});

test("Longer budgets respect the integer stopping and reading certificates", () => {
  let counts = {stop:0, read:0, unknown:0};
  for (const b of [0, 1, 10, 15, 25, 42, 50, 60, 85, 99])
    for (const p of [51, 65, 75, 93, 99])
      for (const fee of [0, 5, 30, 50, 100, 245, 250, 495]) {
        const rows = Array.from({length:11}, (_, n) => plan(b, p, fee, n));
        rows.forEach((r,n) => {
          const c = fee/1000, u = p/100, t = b/100;
          const charge = 2*c*(n-1);
          const lower = n ? Math.max(
            (c + charge*r.sense)/(1 + charge),
            r.sense - Math.sqrt(t*(1-t)) * (2*Math.sqrt(u*(1-u)))**n
          ) : c;
          const stop = c + 1e-12 >= u - .5 || lower + 1e-12 >= r.stop;
          assert.equal(r.future, r.move === "Read" ? "read" : stop ? "stop" : "unknown");
          counts[r.future]++;
          for (const later of rows.slice(n+1)) {
            if (r.future === "stop") assert.notEqual(later.move, "Read");
            if (r.future === "read") assert.equal(later.move, "Read");
          }
        });
      }
  for (const count of Object.values(counts)) assert.ok(count > 0);
});
