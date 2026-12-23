import test from "node:test";
import assert from "node:assert/strict";
import {safeReport, safeRevise, capacityReport, mixtureLottery} from "./model.mjs";

const close = (a, b) => assert.ok(Math.abs(a - b) < 1e-12, `${a} != ${b}`);

test("safeReport matches the exact maximin formula on a rational grid", () => {
  let checked = 0;
  for (let ti = 0; ti <= 8; ti++) {
    const t = ti / 8;
    for (let e0 = -4; e0 <= 8; e0++) for (let e1 = -4; e1 <= 8; e1++) {
      const edges = [e0 / 4, e1 / 4];
      const best = safeReport({t, edges, rates: safeRevise(edges)});
      const upside = Math.max(edges[0], 0) + Math.max(edges[1], 0);
      close(best.best, Math.max(0, (1 - t) * upside - t));
      if (upside > 0) close(best.worst, (1 - t) * upside - t);
      else close(best.worst, 0);
      assert.ok(best.worst <= best.best + 1e-12);
      for (let r0 = 0; r0 <= 4; r0++) for (let r1 = 0; r1 <= 4; r1++) {
        const rates = [r0 / 4, r1 / 4];
        const candidate = safeReport({t, edges, rates});
        const expected = (1 - t) * (rates[0] * edges[0] + rates[1] * edges[1])
          - t * Math.max(...rates);
        close(candidate.worst, expected);
        assert.ok(candidate.worst <= best.best + 1e-12);
      }
      checked++;
    }
  }
  assert.equal(checked, 9 * 13 * 13);
});

test("safeReport exposes zero budget and singular boundaries", () => {
  const edges = [1 / 4, 1 / 4];
  assert.equal(safeReport({t: 0, edges, rates: [1, 1]}).worst, 1 / 2);
  assert.equal(safeReport({t: 1, edges, rates: [0, 0]}).worst, 0);
  assert.equal(safeReport({t: 1, edges, rates: [1, 1]}).worst, -1);
  close(safeReport({t: 1 / 3, edges, rates: [1, 1]}).best, 0);
  assert.throws(() => safeReport({t: 2, edges, rates: [1, 1]}), RangeError);
  assert.throws(() => safeReport({t: 0, edges, rates: [1]}), RangeError);
});

test("capacityReport matches exhaustive subsets and supporting prices", () => {
  for (let a = -2; a <= 6; a++) for (let b = -2; b <= 6; b++) for (let c = -2; c <= 6; c++) {
    const scores = [a / 2, b / 2, c / 2];
    for (let k = 0; k <= 4; k++) {
      const r = capacityReport({scores, capacity: k});
      let best = -Infinity;
      for (let mask = 0; mask < 8; mask++) {
        const idx = [0, 1, 2].filter(i => mask & (1 << i));
        if (idx.length > k) continue;
        best = Math.max(best, idx.reduce((s, i) => s + scores[i], 0));
      }
      close(r.value, best);
      assert.ok(r.selected.length <= k);
      close(r.selected.reduce((s, i) => s + scores[i], 0), r.value);
      const price = r.price;
      const bound = k * price + scores.reduce((s, v) => s + Math.max(v - price, 0), 0);
      close(bound, r.value);
      for (let mask = 0; mask < 8; mask++) {
        const idx = [0, 1, 2].filter(i => mask & (1 << i));
        if (idx.length > k) continue;
        assert.ok(idx.reduce((s, i) => s + scores[i], 0) <= bound + 1e-12);
      }
    }
  }
});

test("capacityReport selects top positive scores and handles empty capacity", () => {
  const a = capacityReport({scores: [2, 1, 1 / 2], capacity: 1});
  assert.deepEqual(a.selected, [0]);
  assert.equal(a.value, 2);
  assert.equal(a.price, 1);
  const b = capacityReport({scores: [2, 1, 1 / 2], capacity: 0});
  assert.equal(b.value, 0);
  assert.equal(b.price, 2);
  const c = capacityReport({scores: [2, 1, 1 / 2], capacity: 3});
  assert.equal(c.value, 3.5);
  assert.equal(c.price, 0);
  assert.throws(() => capacityReport({scores: [], capacity: 1}), RangeError);
  assert.throws(() => capacityReport({scores: [1], capacity: -1}), RangeError);
});

test("mixtureLottery attains the documented minimax value and agrees with a grid", () => {
  const example = mixtureLottery({a: [1, 0], b: [0, 1 / 2]});
  close(example.p, 2 / 3);
  close(example.worst, 1 / 3);
  close(example.regretA, 1 / 3);
  close(example.regretB, 1 / 3);
  for (let a0 = -4; a0 <= 8; a0++) for (let a1 = -4; a1 <= 8; a1++)
    for (let b0 = -4; b0 <= 8; b0++) for (let b1 = -4; b1 <= 8; b1++) {
      const a = [a0 / 4, a1 / 4], b = [b0 / 4, b1 / 4];
      const r = mixtureLottery({a, b});
      const regret = (p, best, g) => best - (p * g[0] + (1 - p) * g[1]);
      const bestA = Math.max(0, ...a), bestB = Math.max(0, ...b);
      const value = p => Math.max(regret(p, bestA, a), regret(p, bestB, b));
      close(r.worst, value(r.p));
      for (let i = 0; i <= 10; i++) assert.ok(value(i / 10) >= r.worst - 1e-12);
      assert.ok(r.p >= 0 && r.p <= 1);
    }
});

test("invalid mixture and lottery inputs fail closed", () => {
  assert.throws(() => mixtureLottery({a: [1], b: [0]}), RangeError);
  assert.throws(() => mixtureLottery({a: [1, 0], b: [0, NaN]}), RangeError);
  assert.throws(() => safeRevise([]), RangeError);
});
