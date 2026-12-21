import test from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, writeFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { tmpdir } from "node:os";
import { spawnSync } from "node:child_process";
import * as model from "./model.mjs";
import { inputs, here } from "./source.mjs";
import { studies, parameters, snapshot, checkCase } from "./study.mjs";
import { figures } from "./figures.mjs";

const { edition, inventory, tables } = inputs();
const catalog = studies(model, tables);
const views = figures(model);
const run = (id, opts = {}) => snapshot(catalog, id, opts, edition);
const check = (saved) => checkCase(catalog, saved, edition);
const close = (x, y, tol = 1e-12) => assert.ok(Math.abs(x - y) < tol, `${x} vs ${y}`);

test("affine reflection, grid bias and convergence under refinement", () => {
  for (const extra of [0, 1, 2]) {
    let last = Infinity;
    for (let level = 0; level <= 14; level++) {
      const r = model.continuousExample(level, extra, 1);
      assert.ok(r.maxError < last && r.maxError <= 12 * r.mesh);
      last = r.maxError;
      close(r.raw.odds - r.corrected.odds, (-extra * Math.log(2)) / 4);
      close(r.continuous.p, 11 / 21);
      if (!extra) close(r.corrected.p, 11 / 21);
      // Independent entropy decomposition for the two predictive laws.
      for (const j of [0, 1])
        close(
          r.raw.scores[j] - r.corrected.scores[j],
          Math.log(2 * r.bins) + ((j ? 3 : 5) * extra * Math.log(2)) / 8,
        );
    }
    assert.ok(last < 1e-9);
  }
  const defaultCase = run("observations").result;
  close(defaultCase.raw.odds, -0.07797663, 1e-8);
  close(defaultCase.corrected.odds, 0.09531016, 1e-8);
  close(model.continuousExample(1, 2, 0).raw.p, 11 / 21);
});

test("first certified grid agrees with a forward scan and the sharp sensitivity bound", () => {
  for (const beta of [0, 0.01, 0.5, 0.9, 0.99, 0.999])
    for (const charge of [0, 0.00001, 0.00052, 0.001, 0.002, 0.01])
      for (const target of [0, 0.001, 0.01, 0.03, 0.05, 0.49, 0.99, 1])
        for (const slope of [0, 0.6, 12, 48]) {
          const r = model.resolutionPlan(beta, charge, target, slope, 9);
          let first = null;
          for (let level = 0; level <= 36; level++) {
            const d = 2 ** (-level - 1),
              y = Math.expm1(slope * d);
            const forward = beta * Math.min(1, (y + 2 * charge) / (y + 2 * (1 - beta)));
            if (level === 9) close(forward, r.bound);
            if (first === null && forward <= target + 1e-14) first = level;
            assert.ok(forward - r.floor <= slope * d * r.sensitivity + 1e-13);
          }
          assert.equal(r.first, first);
          assert.equal(r.meets, first !== null && first <= 9);
        }
  assert.equal(run("resolution").result.first, 13);
  assert.equal(model.resolutionPlan(0.999, 0.001, 0.1, 1, 0).sensitivity, 0);
  assert.equal(model.discountedBound(0.99, 0.1, 1e10), 0.99);
});

test("inverse distinguishes tight allowance, zero slope, infeasibility and the trivial cap", () => {
  const opts = { beta: 0.5, charge: 0.01, target: 0.01 };
  assert.equal(run("resolution", opts).result.status, "limit");
  assert.equal(run("resolution", { ...opts, target: 0.009 }).result.status, "infeasible");
  const flat = run("resolution", { ...opts, precision: 0 });
  assert.equal(flat.result.first, 0);
  assert.match(flat.theorem, /zero_slope_iff$/);
  const cap = run("resolution", { ...opts, target: 0.5 });
  assert.equal(cap.result.first, 0);
  assert.match(cap.theorem, /certificate_range$/);
});

test("slow, critical and fast exponents include zero amplitudes and a cap", () => {
  for (const [k, e, a, b, limit] of [
    [0.25, 0.1, 1, 1, 0.28],
    [0.25, 0.1, 0.75, 2, 1],
    [0.25, 0.1, 2, 0.75, 1],
    [0.25, 0.1, 2, 2, 0],
    [0, 0.1, 0, 1, 0.1],
    [0.25, 0, 1, 0, 0.2],
    [0, 0, 0, 0, 0],
    [1, 1, 1, 1, 1],
  ]) {
    const r = model.scalingExample(k, e, a, b, 12);
    close(r.limit, limit);
    for (const [i, row] of r.points.entries()) {
      const h = 10 ** -i;
      close(row.critical, (1 - h) * Math.min(1, (k + e) / (1 + k)));
      if (i <= 5) close(row.bound, model.discountedBound(1 - h, row.execution, row.x), 1e-11);
    }
    assert.equal(r.current.horizon, 1e12);
  }
});

test("reset prefix, omitted gap and geometric tail agree even when subtraction loses precision", () => {
  for (const beta of [0, 0.1, 0.5, 0.9, 0.99, 0.999])
    for (const rho of [0, 0.5, 0.87, 0.99, 1]) {
      let prev = 0;
      for (const n of [0, 1, 2, 5, 10, 50, 100, 500]) {
        const r = model.resetExample(beta, rho, n);
        assert.ok(r.prefix >= prev && r.omitted >= 0 && r.omitted <= r.tail);
        close(r.prefix + r.omitted, r.gap);
        close(r.gap, 1 - (1 - beta) / (1 - beta * rho));
        prev = r.prefix;
      }
    }
  const r = model.resetExample(0.9, 0.99, 500);
  assert.ok(r.omitted > 0 && r.omitted < 1.4e-23);
  assert.match(
    views.feedback({ beta: 0.9, overlap: 0.5, depth: 100 }, model.resetExample(0.9, 0.5, 100))
      .details,
    /7\.889e-31/,
  );
});

test("direct column sums recover both exact calibration factors on every control setting", () => {
  for (let ratio = 1; ratio <= 100; ratio++) {
    close(model.calibrationExample("simplex", 0, ratio).factor, (3 * ratio) / (1 + ratio));
    for (let i = 0; i <= 100; i++) {
      const r = model.calibrationExample("square", i / 100, ratio);
      for (const row of r.states)
        close(
          row.reduce((a, b) => a + b),
          1,
        );
      if (i) close(r.factor, (4 * ratio) / (1 + ratio));
      else assert.deepEqual([r.risk, r.variation, r.factor], [0, 0, null]);
    }
  }
});

test("every displayed budget is attainable exactly when codes separate all rows", () => {
  assert.equal(Object.keys(tables).length, 8);
  for (const [example, table] of Object.entries(tables)) {
    for (let budget = 0; budget <= 7; budget++) {
      const record = run("design", { example, budget });
      const r = record.result;
      assert.equal(new Set(r.signatures).size === r.points.length, budget >= table.minimum);
      assert.equal(
        r.pairs.every((pair) => pair.test >= 0),
        budget >= table.minimum,
      );
      assert.ok(r.tests.length <= budget);
      assert.equal(r.margin === r.ceiling.margin, budget >= table.ceiling.budget);
      assert.ok(table.ceiling.budget <= table.points.length - 1);
      check(record);
    }
  }
  assert.equal(run("design").result.margin, "1/2999999999995");
  assert.equal(run("design", { budget: 4 }).result.margin, "41666666667/458333333333");
  assert.equal(run("design", { example: "line" }).result.menu, null);
});

test("preset, control endpoints, figure, proof and round trip agree", () => {
  const names = new Set(inventory.theorems.map((t) => t.name));
  assert.deepEqual(Object.keys(views), Object.keys(catalog));
  for (const [id, study] of Object.entries(catalog)) {
    const cases = [{}, ...Object.values(study.presets)];
    for (const [key, c] of Object.entries(study.controls)) {
      for (const value of c.options ? Object.keys(c.options) : [c.min, c.max])
        cases.push({ [key]: value });
    }
    for (const opts of cases) {
      const doc = run(id, opts);
      assert.ok(names.has(doc.theorem), doc.theorem);
      const body = views[id](doc.parameters, doc.result);
      assert.doesNotMatch(JSON.stringify(body), /NaN|Infinity|undefined/);
      assert.deepEqual(check(JSON.parse(JSON.stringify(doc))), doc);
    }
  }
});

test("near-grid values, wrong types, inherited names, nonfinite numbers and extra keys fail closed", () => {
  for (const [id, key, bad] of [
    ["design", "budget", 3.000000001],
    ["observations", "level", 9.000000001],
    ["scaling", "a", 1 + Number.EPSILON],
    ["scaling", "a", 0.01],
    ["design", "example", "constructor"],
    ["feedback", "depth", "10"],
    ["resolution", "charge", 0.01001],
    ["resolution", "beta", 1],
    ["resolution", "beta", NaN],
    ["geometry", "radius", Infinity],
    ["geometry", "__proto__", {}],
  ]) {
    assert.throws(() => parameters(catalog[id], { [key]: bad }));
  }
  assert.throws(() => run("constructor"));
  assert.throws(() => run(["resolution"]));
  assert.throws(() => run("resolution", []));
});

test("a case is bound to its edition, settings, evidence type, exact fields and computed results", () => {
  for (const mutate of [
    (x) => (x.edition = "stale"),
    (x) => (x.schema = "unknown"),
    (x) => (x.extra = 1),
    (x) => (x.evidence = "proof"),
    (x) => (x.theorem = "?"),
    (x) => delete x.parameters.beta,
    (x) => (x.result.bound += 1e-6),
    (x) => (x.result.first += 1e-11),
    (x) => delete x.result.floor,
    (x) => (x.parameters.target = 0.07),
  ]) {
    const r = run("resolution");
    mutate(r);
    assert.throws(() => check(r));
  }
  const s = run("scaling", { decade: 12, a: 2, b: 2 });
  s.result.current.execution = -1e-12;
  assert.throws(() => check(s));
  const d = run("design");
  d.result.margin = "1/2999999999996";
  assert.throws(() => check(d));
});

test("the command-line reader accepts a saved case and rejects an altered case", () => {
  const dir = mkdtempSync(join(tmpdir(), "fep-case-"));
  try {
    const file = join(dir, "case.json");
    const doc = run("scaling");
    for (const code of [0, 1]) {
      writeFileSync(file, JSON.stringify(doc));
      const result = spawnSync(process.execPath, [join(here, "check-case.mjs"), file], {
        encoding: "utf8",
      });
      assert.equal(result.status, code, result.stderr);
      doc.result.limit = 0.32;
    }
  } finally {
    rmSync(dir, { recursive: true });
  }
});
