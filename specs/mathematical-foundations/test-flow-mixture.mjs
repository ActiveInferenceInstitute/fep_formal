// Small exact controls for the two proofs. Run with node --test.
import assert from "node:assert/strict";
import test from "node:test";

// Bernoulli row probabilities in quarters. Compare all four joint cells.
// Count numerator units of 1/(16 W²) where W is total weight.
function residuals(rows) {
  const W = rows.reduce((s, [w]) => s + w, 0);
  assert.ok(W > 0, "Conditioning requires positive mass");
  return [0, 1].flatMap(x => [0, 1].map(y => {
    const weight = (n, bit) => bit ? n : 4 - n;
    let left = 0, right = 0, both = 0;
    for (const [w, p, q] of rows) {
      const l = weight(p, x), r = weight(q, y);
      left += w * l;
      right += w * r;
      both += w * l * r;
    }
    return W * both - left * right;
  }));
}

test("a common cause can disappear, persist, or cancel without a shared marginal", () => {
  const zero = [0, 0, 0, 0];
  assert.deepEqual(residuals([[1, 0, 0], [1, 4, 4]]), [16, -16, -16, 16]);
  assert.deepEqual(residuals([[3, 1, 2], [2, 3, 2], [0, 0, 0]]), zero);
  assert.deepEqual(residuals([[1, 0, 0], [1, 2, 4], [1, 4, 0]]), zero);
  assert.throws(() => residuals([[0, 1, 3]]), /positive mass/);
});

test("two components with positive weights require a shared marginal", () => {
  for (let i = 0; i < 625; i++) {
    const [p, q, r, s] = [1, 5, 25, 125].map(d => Math.floor(i / d) % 5);
    for (const w of [1, 2, 3]) {
      const rows = [[w, p, q], [4 - w, r, s]];
      assert.equal(residuals(rows).every(n => n === 0), p === r || q === s);
    }
  }
});

test("Euler descent on a quarter-step grid, including negative steps and the fixed point", () => {
  for (let m = -4; m <= 4; m++) {
    for (let a = -4; a <= 4; a++) {
      for (let k = -4; k <= 12; k++) {
        const next = 4 * m - k * (m - a);
        const gap = (next - 4 * a) ** 2;
        assert.equal(gap < 16 * (m - a) ** 2, m !== a && 0 < k && k < 8);
        if (k === 8) assert.equal(next, 4 * (2 * a - m));
        if (k === 12) assert.equal(gap, 64 * (m - a) ** 2);
      }
    }
  }
});
