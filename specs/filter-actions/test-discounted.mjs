/** Independent checks of the model embedded in the standalone HTML. */
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import test from "node:test";
import vm from "node:vm";

const html=readFileSync(new URL("discounted.html",import.meta.url),"utf8");
const code=html.match(/<script id="model">([\s\S]*?)<\/script>/)[1];
const run=vm.runInNewContext(code+"\nexperiment");
const close=(x,y,tol=1e-10)=>assert.ok(Math.abs(x-y)<tol,x+" vs "+y);

test("The reference curve matches independent 70-digit results",()=>{
  const {path,limit,lo}=run(.9,.5,.5,.5,30);
  close(path[0].u[0],.373432269954);
  close(path[1].u[0],.681882460529);
  close(path[1].u[1],.572576515429);
  close(limit.u[0],.671880804224);
  close(limit.u[1],.570223184534);
  close(limit.value[0],2.322407073593);
  close(limit.value[1],1.932278270626);
  close(lo,.510228272278);
  assert.ok(path.slice(0,30).every(r=>r.u[0]-18*r.residual<=.5));
  assert.ok(path.slice(1).every(r=>r.u.every(u=>u>.5+1/320)));
});

// Sum the four observed branches explicitly. Rebuild the objective without
// the analytic minimizer or the policy evaluator used by the browser.
function score(s,u,v,beta,p,c,w) {
  let cost=c*(u-w)**2;
  for (const i of [0,1]) {
    const hit=[[.10,.95],[.40,.60]][s][i];
    for (const y of [0,1]) {
      const prob=y?hit:1-hit;
      cost+=(i?u:1-u)*prob*(Math.log(prob)-Math.log(y?p:1-p)+beta*v[y]);
    }
  }
  return cost;
}

test("Every tested policy satisfies the Bellman equation and quadratic gap",()=>{
  const seen=new Set();
  for(const beta of [0,.4,.9,.98]) for(const p of [.05,.5,.85,.95])
    for(const c of [.05,.5,2]) for(const w of [0,.5,1]) {
      const {path,limit,trial,lo,hi}=run(beta,p,c,w,31);
      assert.ok(lo<=limit.u[0]+1e-10 && limit.u[0]<=hi+1e-10);
      assert.equal(trial,path[31]);
      for(const s of [0,1]) {
        seen.add(limit.u[s]===0?"left":limit.u[s]===1?"right":"interior");
        for(const [row,v] of [[limit,limit.value],[path[0],[0,0]],[path[1],path[0].value]]) {
          const chosen=row.u[s];
          close(score(s,chosen,v,beta,p,c,w),row.value[s]);
          for(let k=0;k<=40;k++) {
            const u=k/40;
            assert.ok(score(s,u,v,beta,p,c,w)+1e-10>=row.value[s]+c*(chosen-u)**2);
          }
        }
        if(!beta) close(limit.u[s],path[0].u[s]);
      }
    }
  assert.equal(seen.size,3);
});

test("The numerical controls reject unsupported horizons, prices and preferences",()=>{
  for (const a of [[1,.5,1,.5,30],[.8,0,1,.5,2],[.8,1,1,.5,2],
      [.8,.5,0,.5,2],[.8,.5,1,.5,-1],[.8,.5,1,.5,.5]]) {
    assert.throws(()=>run(...a),/domain/);
  }
  assert.doesNotMatch(html,/<script.*src=|https?:\/\/|fetch\(|localStorage/);
});

test("The interface responds to new horizons and restores the example",()=>{
  const dom={};
  for(const [,tag,id] of html.matchAll(/<(\w+)[^>]*? id="(\w+)"/g)) {
    dom[id]={tag,setAttribute(){},events:{},addEventListener(k,f){this.events[k]=f},style:{}};
  }
  for(const [,id,val] of html.matchAll(/<input id="(\w+)"[^>]*value="(\d+)"/g))
    dom[id].value=dom[id].defaultValue=val;
  const document={getElementById:id=>dom[id],querySelectorAll:()=>Object.values(dom).filter(e=>e.tag==="input")};
  const window={addEventListener(){}};
  vm.runInNewContext(code+html.match(/<script>([\s\S]*?)<\/script>/)[1],{document,window});
  assert.equal(dom.limit.textContent,"67.19%");
  assert.match(dom.status.textContent,/favors intervening/);
  dom.now.events.click();
  assert.equal(dom.stepsOut.textContent,0);
  assert.match(dom.status.textContent,/cannot separate/);
  dom.beta.value="0";
  dom.beta.events.input();
  assert.equal(dom.limit.textContent,dom.first.textContent);
  dom.reset.events.click();
  assert.equal(dom.stepsOut.textContent,30);
  assert.match(dom.callout.textContent,/reverses/);
});
