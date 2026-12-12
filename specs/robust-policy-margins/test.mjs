/** Recheck the exact model embedded in the offline lab using only Node. */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import vm from "node:vm";

const html = readFileSync(new URL("lab.html", import.meta.url), "utf8");
const source = html.match(/<script id="model">([\s\S]*?)<\/script>/)[1];
const { solve, beliefs, polygon } = vm.runInNewContext(
  source + "\n({ solve, beliefs, polygon })"
);
const gap = ([l,m,h]) => -l+m+3*h;
const tv = (p,q) => p.reduce((a,x,i) => a+Math.abs(x-q[i]),0)/2;

for (const [name,p] of Object.entries(beliefs)) {
  test(name + " · enumerate all 5,151 grid beliefs for each radius", () => {
    let firstTie;
    for (let r=0;r<=100;r++) {
      const result = solve(p,r);
      let best = Infinity;
      for (let l=0;l<=100;l++) for (let m=0;m<=100-l;m++) {
        const q = [l,m,100-l-m];
        if (tv(p,q)<=r) best = Math.min(best,gap(q));
      }
      if (best<=0) firstTie ??= r;
      assert.equal(best,result.gap);
      assert.equal(gap(result.q),best);
      assert.equal(result.q.reduce((a,b)=>a+b,0),100);
      assert.ok(result.q.every(t => t>=0));
      assert.equal(tv(p,result.q),result.used);
      assert.ok(result.used<=r && result.margin<=best);
      assert.equal(result.margin===best,r<=p[2]);
      const vertices = polygon(p,r);
      assert.ok(vertices.length>0);
      for (const v of vertices) {
        assert.ok(tv(p,v)<=r+1e-9);
        assert.ok(v.every(x=>x>=-1e-9));
        assert.ok(Math.abs(v.reduce((a,b)=>a+b,0)-100)<1e-9);
      }
      assert.ok(Math.abs(Math.min(...vertices.map(gap))-best)<1e-9);
    }
    assert.equal(solve(p,0).tie,firstTie);
    assert.equal(solve(p,firstTie).gap,0);
  });
}
test("Manuscript values and strict ties", () => {
  const q = solve(beliefs.limited,20);
  assert.equal(q.g,80);
  assert.equal(q.margin,0);
  assert.equal(q.gap,20);
  assert.deepEqual(Array.from(q.q),[40,60,0]);
  assert.equal(q.tie,30);
  assert.equal(solve(beliefs.ample,20).gap,0);
  assert.equal(solve(beliefs.ample,21).gap,-4);
});
