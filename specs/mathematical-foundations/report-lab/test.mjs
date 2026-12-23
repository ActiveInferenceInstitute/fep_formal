import test from "node:test";
import assert from "node:assert/strict";
import {
  safeReport, safeRevise, capacityReport, mixtureLottery,
  sourceUncertainty, radiusDeficit, sourceAttainable,
  marginalReport, asymmetricReport, asymmetricWorst,
} from "./model.mjs";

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

test("sourceUncertainty matches the exact two-budget formula on a rational grid", () => {
  let checked = 0;
  for (let gi = 0; gi <= 8; gi++) for (let ri = 0; ri <= 8; ri++)
    for (let ti = 0; ti <= 10; ti++) {
      const G = gi / 8, rho = ri / 8, t = ti / 10;
      const r = sourceUncertainty({G, t, rho});
      const excess = G - 2 * rho;
      close(r.robust, Math.max(0, (1 - t) * excess - t));
      close(r.excess, excess);
      const feasible = gi > 2 * ri;
      const strict = feasible && ti * (8 + gi - 2 * ri) < 10 * (gi - 2 * ri);
      assert.equal(r.feasible, feasible);
      assert.equal(r.strictlyBetter, strict);
      close(r.rhoThreshold, G / 2);
      if (feasible) close(r.threshold, excess / (1 + excess));
      else assert.equal(r.threshold, 0);
      assert.equal(r.robust > 0, strict);
      checked++;
    }
  assert.equal(checked, 9 * 9 * 11);
});

test("sourceUncertainty reproduces the opening example and break-even budget", () => {
  const base = {G: 1 / 2, rho: 1 / 8};
  const r = sourceUncertainty({...base, t: 1 / 10});
  close(r.robust, 1 / 8);
  close(r.excess, 1 / 4);
  close(r.threshold, 1 / 5);
  assert.equal(r.strictlyBetter, true);
  const zero = sourceUncertainty({...base, t: 1 / 5});
  close(zero.robust, 0);
  assert.equal(zero.strictlyBetter, false);
  const dead = sourceUncertainty({G: 1 / 2, rho: 1 / 4, t: 0});
  close(dead.robust, 0);
  assert.equal(dead.feasible, false);
  close(sourceUncertainty({G: 1 / 2, rho: 3 / 8, t: 0}).robust, 0);
  close(sourceUncertainty({G: 1 / 2, rho: 0, t: 1}).robust, 0);
});

test("sourceAttainable matches direct enumeration of attainable binary laws", () => {
  let checked = 0, attainableCount = 0;
  for (const muTrue of [0, 1 / 4, 1 / 2, 3 / 4, 1])
    for (const rho of [0, 1 / 8, 1 / 4, 3 / 8, 1 / 2])
      for (const t of [0, 1 / 10, 1 / 4, 1 / 2, 3 / 4, 1]) {
        const mu = [1 - muTrue, muTrue];
        const lo = (1 - t) * Math.max(0, muTrue - rho);
        const hi = Math.min(1, (1 - t) * Math.min(1, muTrue + rho) + t);
        for (let qi = 0; qi <= 16; qi++) {
          const q = qi / 16;
          const r = sourceAttainable({mu, nu: [1 - q, q], t, rho});
          const direct = q >= lo - 1e-12 && q <= hi + 1e-12;
          assert.equal(r.attainable, direct, `mu=${muTrue} rho=${rho} t=${t} q=${q}`);
          close(r.budget, (1 - t) * rho);
          if (direct) attainableCount++; else assert.ok(r.deficit > r.budget + 1e-12);
          checked++;
        }
      }
  assert.equal(checked, 5 * 5 * 6 * 17);
  assert.ok(attainableCount > 0 && attainableCount < checked);
});

test("sourceAttainable matches the documented impossible target at half replacement", () => {
  const target = {mu: [1 / 4, 3 / 4], nu: [0, 1], t: 1 / 2};
  const fail = sourceAttainable({...target, rho: 1 / 8});
  close(fail.deficit, 1 / 8);
  close(fail.budget, 1 / 16);
  assert.equal(fail.attainable, false);
  assert.equal(sourceAttainable({...target, rho: 1 / 4}).attainable, true);
  assert.equal(sourceAttainable({mu: [1 / 4, 3 / 4], nu: [0, 1], t: 1, rho: 0}).attainable, true);
  close(radiusDeficit({mu: [1 / 4, 3 / 4], nu: [1 / 4, 3 / 4], t: 0}), 0);
});

test("source uncertainty inputs fail closed", () => {
  assert.throws(() => sourceUncertainty({G: -1, t: 0, rho: 0}), RangeError);
  assert.throws(() => sourceUncertainty({G: 1, t: 2, rho: 0}), RangeError);
  assert.throws(() => sourceUncertainty({G: 1, t: 0, rho: -1}), RangeError);
  assert.throws(() => sourceUncertainty({G: NaN, t: 0, rho: 0}), RangeError);
  assert.throws(() => radiusDeficit({mu: [1, 0], nu: [1], t: 0}), RangeError);
  assert.throws(() => radiusDeficit({mu: [1 / 2, 1 / 2], nu: [0, 1 / 2], t: 0}), RangeError);
  assert.throws(() => radiusDeficit({mu: [1, 0], nu: [1, 0], t: 1.5}), RangeError);
  assert.throws(() => sourceAttainable({mu: [1, 0], nu: [1, 0], t: 0, rho: -1}), RangeError);
});

test("marginalReport matches direct enumeration of contaminant laws and challengers", () => {
  const tables = [];
  for (let a = 0; a <= 4; a++) for (let b = 0; b <= 4 - a; b++)
    for (let c = 0; c <= 4 - a - b; c++) tables.push([a, b, c, 4 - a - b - c]);
  assert.equal(tables.length, 35);
  const rhos = [];
  for (let r0 = 0; r0 <= 4; r0++) for (let r1 = 0; r1 <= 4; r1++) rhos.push([r0, r1]);
  assert.equal(rhos.length, 25);
  let games = 0, directCases = 0, formulaCases = 0, tieGames = 0, maxIdentityError = 0;
  for (const m of tables) {
    const marg = [m[0] + m[2], m[1] + m[3]];
    const margins = marg.map(x => x / 4);
    for (let bi = 0; bi < 4; bi++) {
      const baselines = [bi & 1, (bi >> 1) & 1];
      const edges = baselines.map((b, y) =>
        (b === 0 ? m[2 + y] - m[y] : m[y] - m[2 + y]) / 4);
      const pointIndex = rhos.findIndex(([r0, r1]) =>
        r0 === (baselines[0] === 1 ? 4 : 0) && r1 === (baselines[1] === 1 ? 4 : 0));
      for (let k = 0; k <= 4; k++) {
        const t = k / 4;
        const nu = rhos.map(([r0, r1]) => {
          const rho = [r0, r1];
          const table = new Array(4);
          for (let y = 0; y < 2; y++) for (let x = 0; x < 2; x++) {
            const rhoMass = x === 1 ? rho[y] : 4 - rho[y];
            table[x * 2 + y] = 4 * (4 - k) * m[x * 2 + y] + k * marg[y] * rhoMass;
          }
          return table;
        });
        const worstByQ = [];
        for (let r0 = 0; r0 <= 4; r0++) for (let r1 = 0; r1 <= 4; r1++) {
          const rc = [r0, r1];
          const rates = [r0 / 4, r1 / 4];
          const result = marginalReport({t, edges, margins, rates});
          let directMin = Infinity;
          for (let ri = 0; ri < nu.length; ri++) {
            const table = nu[ri], rho = rhos[ri];
            let saving = 0;
            for (let y = 0; y < 2; y++) {
              const b = baselines[y];
              saving += rc[y] * (table[(1 - b) * 2 + y] - table[b * 2 + y]);
            }
            if (saving < directMin) directMin = saving;
            directCases++;
            let raw = 0;
            for (let y = 0; y < 2; y++) {
              const b = baselines[y];
              const diff = b === 0 ? (rho[y] - 2) / 2 : (2 - rho[y]) / 2;
              raw += margins[y] * rates[y] * diff;
            }
            const expected = (1 - t) * result.nominal + t * raw;
            const error = Math.abs(expected - saving / 256);
            if (error > maxIdentityError) maxIdentityError = error;
            formulaCases++;
          }
          close(result.worst, directMin / 256);
          const point = nu[pointIndex];
          let pointSaving = 0;
          for (let y = 0; y < 2; y++) {
            const b = baselines[y];
            pointSaving += rc[y] * (point[(1 - b) * 2 + y] - point[b * 2 + y]);
          }
          close(pointSaving / 256, result.worst);
          worstByQ.push(result.worst);
        }
        const probe = marginalReport({t, edges, margins, rates: [0, 0]});
        const predicted = probe.maximin;
        close(Math.max(...worstByQ), predicted);
        close(marginalReport({t, edges, margins, rates: probe.switchRates}).worst, predicted);
        if (probe.ties.some(Boolean)) tieGames++;
        games++;
      }
    }
  }
  assert.equal(games, 700);
  assert.equal(directCases, 437500);
  assert.equal(formulaCases, 437500);
  assert.ok(maxIdentityError < 1e-12, `margin identity error ${maxIdentityError}`);
  assert.ok(tieGames > 0 && tieGames < games);
});

test("marginalReport exposes boundaries, ties, and break-even budgets", () => {
  const edges = [3 / 4, 1 / 4], margins = [1 / 2, 1 / 2];
  const r = marginalReport({t: 3 / 8, edges, margins, rates: safeRevise(edges)});
  close(r.balances[0], 9 / 32);
  close(r.balances[1], -1 / 32);
  close(r.worst, 1 / 4);
  close(r.maximin, 9 / 32);
  close(r.threshold, 3 / 5);
  assert.deepEqual(r.switchRates, [1, 0]);
  assert.deepEqual(r.ties, [false, false]);

  const tieB = marginalReport({t: 1 / 3, edges, margins, rates: [1, 1]});
  close(tieB.balances[1], 0);
  assert.deepEqual(tieB.switchRates, [1, 0]);
  assert.deepEqual(tieB.ties, [false, true]);
  close(tieB.maximin, 1 / 3);

  const tieA = marginalReport({t: 3 / 5, edges, margins, rates: [1, 1]});
  assert.equal(tieA.maximin, 0);
  assert.deepEqual(tieA.ties, [true, false]);
  close(tieA.worst, -1 / 5);

  const zero = marginalReport({t: 0, edges, margins, rates: [1, 1]});
  close(zero.worst, 1);
  close(zero.maximin, 1);
  const full = marginalReport({t: 1, edges, margins, rates: [1, 1]});
  close(full.worst, -1);
  assert.equal(full.maximin, 0);
  const zeroMargin = marginalReport({
    t: 1 / 4, edges: [1 / 2, -1], margins: [0, 1 / 2], rates: [1, 0],
  });
  close(zeroMargin.balances[0], 3 / 8);
  close(zeroMargin.maximin, 3 / 8);
  close(zeroMargin.threshold, 1);
  assert.deepEqual(zeroMargin.ties, [false, false]);

  assert.throws(() => marginalReport({t: 2, edges, margins, rates: [1, 1]}), RangeError);
  assert.throws(() => marginalReport({t: 0, edges, margins: [1], rates: [1, 1]}), RangeError);
  assert.throws(() => marginalReport({t: 0, edges, margins: [-1 / 2, 1], rates: [1, 1]}), RangeError);
  assert.throws(() => marginalReport({t: 0, edges, margins, rates: [1, 1.5]}), RangeError);
  assert.throws(() => marginalReport({t: 0, edges: [NaN, 0], margins, rates: [1, 0]}), RangeError);
  assert.throws(() => marginalReport({t: 0, edges: [], margins: [], rates: []}), RangeError);
});

test("asymmetricReport and asymmetricWorst match direct finite enumeration", () => {
  const sources = [];
  for (let a = 0; a <= 4; a++) for (let b = 0; b <= 4 - a; b++)
    for (let c = 0; c <= 4 - a - b; c++) sources.push([a, b, c, 4 - a - b - c]);
  assert.equal(sources.length, 35);
  const noises = [];
  for (let a = 0; a <= 2; a++) for (let b = 0; b <= 2 - a; b++)
    for (let c = 0; c <= 2 - a - b; c++) noises.push([a, b, c, 2 - a - b - c]);
  assert.equal(noises.length, 10);
  const costs = [[1, 1], [1, 2], [2, 1], [1, 4], [4, 1]];
  const counts = {mixed: 0, zeroCand: 0, positive: 0, shifted: 0, scans: 0, comparisons: 0};
  for (const m of sources) {
    for (let bi = 0; bi < 4; bi++) {
      const baselines = [bi & 1, (bi >> 1) & 1];
      for (const [c01, c10] of costs) {
        const loss = (x, a) => (x === a ? 0 : (x === 0 ? c01 : c10));
        const diff = (x, y) => loss(x, baselines[y]) - loss(x, 1 - baselines[y]);
        const edgeCount = [0, 1].map(y => {
          let total = 0;
          for (let x = 0; x < 2; x++) total += m[x * 2 + y] * diff(x, y);
          return total;
        });
        const edges = edgeCount.map(x => x / 4);
        for (let k = 0; k <= 4; k++) {
          const t = k / 4;
          const targets = noises.map(noise => {
            const table = new Array(4);
            for (let i = 0; i < 4; i++) table[i] = (4 - k) * m[i] + 2 * k * noise[i];
            return table;
          });
          const deltas = targets.map(table => [0, 1].map(y => {
            let total = 0;
            for (let x = 0; x < 2; x++) total += table[x * 2 + y] * diff(x, y);
            return total;
          }));
          const observed = new Array(25);
          let bestObserved = -Infinity;
          for (let r0 = 0; r0 <= 4; r0++) for (let r1 = 0; r1 <= 4; r1++) {
            const rc = [r0, r1];
            let directMin = Infinity;
            for (const [d0, d1] of deltas) {
              const saving = rc[0] * d0 + rc[1] * d1;
              if (saving < directMin) directMin = saving;
              counts.comparisons++;
            }
            const model = asymmetricWorst({
              c01, c10, t, edges, baselines, rates: [r0 / 4, r1 / 4],
            });
            close(model.worst, directMin / 64);
            const value = directMin / 64;
            observed[r0 * 5 + r1] = value;
            if (value > bestObserved) bestObserved = value;
            counts.scans++;
          }
          let bestDeterministic = -Infinity;
          for (const r0 of [0, 4]) for (const r1 of [0, 4])
            bestDeterministic = Math.max(bestDeterministic, observed[r0 * 5 + r1]);

          const P0 = [0, 1].reduce((sum, y) =>
            sum + (baselines[y] === 0 ? Math.max(edgeCount[y], 0) : 0), 0) / 4;
          const P1 = [0, 1].reduce((sum, y) =>
            sum + (baselines[y] === 1 ? Math.max(edgeCount[y], 0) : 0), 0) / 4;
          const report = asymmetricReport({c01, c10, t, profits: [P0, P1]});
          close(report.maximin, bestObserved);
          close(report.witness.worst, report.maximin);
          assert.ok(report.deterministic.worst <= report.maximin + 1e-12);
          assert.ok(report.mixed0.worst >= report.cand0 - 1e-12);
          assert.ok(report.mixed1.worst >= report.cand1 - 1e-12);

          const ruleCounts = rule => [0, 1].map(y => {
            const cls = baselines[y];
            const rate = edgeCount[y] > 0 ? rule.departures[cls] : 0;
            assert.ok(Math.abs(rate * 4 - Math.round(rate * 4)) < 1e-9);
            return Math.round(rate * 4);
          });
          const lookup = rule => {
            const rc = ruleCounts(rule);
            return observed[rc[0] * 5 + rc[1]];
          };
          close(report.witness.worst, lookup(report.witness));
          close(report.deterministic.worst, lookup(report.deterministic));
          close(report.mixed0.worst, lookup(report.mixed0));
          close(report.mixed1.worst, lookup(report.mixed1));

          const symEdgeCount = [0, 1].map(y =>
            baselines[y] === 0 ? m[2 + y] - m[y] : m[y] - m[2 + y]);
          const symProfits = [0, 1].map(cls => [0, 1].reduce((sum, y) =>
            sum + (baselines[y] === cls ? Math.max(symEdgeCount[y], 0) : 0), 0) / 4);
          const sym = asymmetricReport({c01: 1, c10: 1, t, profits: symProfits});

          if (Math.abs(report.cand0) < 1e-12 && Math.abs(report.cand1) < 1e-12)
            counts.zeroCand++;
          if (report.maximin > 1e-12) counts.positive++;
          if (c01 !== c10 && (sym.maximin > 1e-12) !== (report.maximin > 1e-12))
            counts.shifted++;
          if (bestDeterministic < report.maximin - 1e-12) counts.mixed++;
        }
      }
    }
  }
  assert.deepEqual(counts, {
    mixed: 68, zeroCand: 264, positive: 930, shifted: 398,
    scans: 87500, comparisons: 875000,
  });
});

test("asymmetricReport exposes mixed witnesses, break-even, and equal costs", () => {
  const base = {c01: 1, c10: 2, profits: [1, 1]};
  const r = asymmetricReport({...base, t: 1 / 2});
  close(r.cand0, 1 / 4);
  close(r.cand1, 0);
  close(r.maximin, 1 / 4);
  close(r.deterministic.worst, 0);
  close(r.deterministicGain, 1 / 4);
  assert.equal(r.strictMixedGain, true);
  assert.equal(r.witness.kind, "mixed");
  close(r.witness.m, 1);
  assert.deepEqual(r.witness.departures, [1, 1 / 2]);
  close(r.witness.peak, 1);
  close(r.witness.worst, 1 / 4);
  close(r.mixed0.worst, 1 / 4);
  close(r.mixed1.worst, 0);

  const tie = asymmetricReport({...base, t: 1 / 3});
  close(tie.cand0, 2 / 3);
  close(tie.cand1, 2 / 3);
  close(tie.maximin, 2 / 3);
  close(tie.deterministic.worst, 2 / 3);
  assert.equal(tie.strictMixedGain, false);

  const zero = asymmetricReport({...base, t: 3 / 4});
  close(zero.cand0, -3 / 8);
  close(zero.cand1, -1);
  assert.equal(zero.maximin, 0);
  assert.equal(zero.witness.kind, "baseline");
  assert.deepEqual(zero.witness.departures, [0, 0]);

  const nominal = asymmetricReport({...base, t: 0});
  close(nominal.cand0, 3 / 2);
  close(nominal.cand1, 2);
  close(nominal.maximin, 2);
  close(nominal.deterministic.worst, 2);
  assert.equal(nominal.strictMixedGain, false);

  const oneSided = asymmetricReport({c01: 1, c10: 2, t: 1 / 4, profits: [0, 1]});
  close(oneSided.cand0, 1 / 8);
  close(oneSided.cand1, 1 / 4);
  close(oneSided.maximin, 1 / 4);
  assert.deepEqual(oneSided.witness.departures, [0, 1]);

  for (let c = 1; c <= 4; c++) for (let ti = 0; ti <= 8; ti++) for (let p0 = 0; p0 <= 4; p0++)
    for (let p1 = 0; p1 <= 4; p1++) {
      const t = ti / 8, profits = [p0 / 4, p1 / 4];
      const scaled = asymmetricReport({c01: c, c10: c, t, profits});
      close(scaled.cand0, (1 - t) * (p0 + p1) / 4 - t * c);
      close(scaled.cand1, scaled.cand0);
      close(scaled.maximin, Math.max(0, (1 - t) * (p0 + p1) / 4 - t * c));
    }

  assert.throws(() => asymmetricReport({c01: 0, c10: 1, t: 0, profits: [1, 1]}), RangeError);
  assert.throws(() => asymmetricReport({c01: 1, c10: NaN, t: 0, profits: [1, 1]}), RangeError);
  assert.throws(() => asymmetricReport({c01: 1, c10: 2, t: 1.5, profits: [1, 1]}), RangeError);
  assert.throws(() => asymmetricReport({c01: 1, c10: 2, t: 0, profits: [-1, 1]}), RangeError);
  assert.throws(() => asymmetricReport({c01: 1, c10: 2, t: 0, profits: [1]}), RangeError);
  const rows = {c01: 1, c10: 2, t: 1 / 4, edges: [1 / 2, -1 / 4], baselines: [0, 1], rates: [1, 1]};
  const w = asymmetricWorst(rows);
  close(w.nominal, 1 / 4);
  close(w.peak, 2);
  close(w.worst, (3 / 4) * (1 / 4) - (1 / 4) * 2);
  assert.equal(w.peakIndex, 1);
  assert.throws(() => asymmetricWorst({...rows, c01: -1}), RangeError);
  assert.throws(() => asymmetricWorst({...rows, baselines: [0, 2]}), RangeError);
  assert.throws(() => asymmetricWorst({...rows, edges: [1]}), RangeError);
  assert.throws(() => asymmetricWorst({...rows, rates: [1, -1]}), RangeError);
  assert.throws(() => asymmetricWorst({...rows, t: -0.1}), RangeError);
});
