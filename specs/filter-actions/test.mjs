/** Check the model embedded in the offline experiment without a browser. */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import vm from "node:vm";

const html = readFileSync(new URL("lab.html", import.meta.url), "utf8");
const source = html.match(/<script id="model">([\s\S]*?)<\/script>/)[1];
const { simulate, meanTotal } = vm.runInNewContext(source + "\n({ simulate, meanTotal })");

function close(actual, expected) {
  assert.ok(Number.isFinite(actual));
  assert.ok(Math.abs(actual - expected) < 1e-9 * Math.max(1, Math.abs(expected)),
    `${actual} differs from ${expected}`);
}

test("Hit prefixes agree with the reciprocal solution and the full-tree mean", () => {
  for (const d of [0.01, 0.25, 0.5, 0.75, 0.99]) {
    for (const e of [0.01, 0.25, 0.5, 0.75, 0.99]) {
      for (const x0 of [1 / 300, 1 / 3, 2 / 3, 1]) {
        const rows = simulate(d, e, x0, 100);
        assert.equal(rows.length, 101);
        let total = 0, mean = 0;
        for (const { k, x, regret, log10P, log10X } of rows) {
          const ratio = e / d;
          const series = d === e ? k : (1 - ratio ** k) / (1 - ratio);
          const live = 1 / (ratio ** k / x0 + (1 - e) * series);
          total += live;
          mean += x0 * d ** k;
          close(x, live);
          close(log10X, Math.log10(live));
          close(log10P, Math.log10(x0) + k * Math.log10(d / 2) - Math.log10(live));
          close(regret, total);
          close(meanTotal(d, x0, k), mean);
        }
      }
    }
  }
});

test("Long records preserve log probabilities and the nonzero fixed point", () => {
  const fixed = simulate(0.5, 0.25, 2 / 3, 10000).at(-1);
  close(fixed.regret, 10001 * 2 / 3);
  close(fixed.log10P, 10000 * Math.log10(0.25));
  const tiny = simulate(0.01, 0.99, 1, 10000).at(-1);
  assert.ok(tiny.log10X < -19000);
  close(tiny.log10P + tiny.log10X, 10000 * Math.log10(0.005));
});

test("Reject invalid rates, empty live support and fractional horizons", () => {
  for (const args of [[0, .5, 1, 2], [.5, 1, 1, 2], [.5, .5, 0, 2], [.5, .5, 1, .5]]) {
    assert.throws(() => simulate(...args), { name: "RangeError" });
  }
});
