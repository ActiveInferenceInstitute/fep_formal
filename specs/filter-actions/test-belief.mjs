/** Offline replay of the standalone guide with independent latent-state sums. */
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import test from "node:test";
import vm from "node:vm";

const html=readFileSync(new URL("belief.html",import.meta.url),"utf8");
const model=html.match(/<script id="model">([\s\S]*?)<\/script>/)[1];
const ui=html.match(/<script>([\s\S]*?)<\/script>/)[1];
const {floor,band,command,reading,forecast,pricePoint,priced}=vm.runInNewContext(
  model+"\n({floor,band,command,reading,forecast,pricePoint,priced})"
);
const close=(x,y,tol=2e-13)=>assert.ok(Math.abs(x-y)<tol,x+" vs "+y);
const noise=2*Math.log(2)-.75*Math.log(3);

// Sum every (old bit, new bit, sensor report) atom. Compute EFE from
// preference surprise minus mutual information rather than the KL formula.
function independent(x,u) {
  const joint=[[0,0],[0,0]];
  for(const old of [0,1]) for(const next of [0,1]) for(const y of [0,1]) {
    const t=(1+2*old+u**2)/5;
    joint[next][y]+=(old?x:1-x)*(next?t:1-t)*(next===y?.75:.25);
  }
  const state=joint.map(([a,b])=>a+b);
  const report=[0,1].map(y=>joint[0][y]+joint[1][y]);
  let info=0;
  for(const next of [0,1]) for(const y of [0,1]) {
    const p=joint[next][y];
    info+=p*Math.log(p/(state[next]*report[y]));
  }
  return {p:state[1],report,after:report.map((q,y)=>joint[1][y]/q),cost:Math.log(2)-info};
}

test("Bayes, information and band distance agree with 10,201 complete joint laws",()=>{
  close(floor,noise);
  for(let i=0;i<=100;i++) {
    const x=i/100, u=command(x), best=reading(x,u);
    close(Math.abs(best.p-.5),.4*band(x));
    close(best.nextDistance,.15*band(x));
    for(let j=0;j<=100;j++) {
      const m=reading(x,j/100), ref=independent(x,j/100);
      close(m.p,ref.p);
      close(m.cost,ref.cost);
      close(m.extra,ref.cost-noise);
      close(m.nextDistance,3/8*Math.abs(ref.p-.5));
      close(m.after[0]*m.chance[0]+m.after[1]*m.chance[1],ref.p);
      for(const y of [0,1]) {
        close(m.chance[y],ref.report[y]);
        close(m.after[y],ref.after[y]);
      }
      assert.ok(.35-1e-14<=m.r && m.r<=.65+1e-14);
      assert.ok(m.extra>=0 && best.cost<=ref.cost+1e-13);
    }
  }
});

// Enumerate both children even after reaching the target band. The
// browser instead propagates only one surviving tail and its weight.
function tree(x,n) {
  if(n===0) return 0;
  const u=x<=.25?1:x>=.75?0:Math.sqrt((3-4*x)/2);
  const m=independent(x,u);
  return m.cost-noise+m.report.reduce((a,q,y)=>a+q*tree(m.after[y],n-1),0);
}

test("All-path expectations match complete report trees through depth 10",()=>{
  for(const x of [0,.03,.104,.249,.25,.42,.5,.75,.751,.9,.99,1]) {
    for(let n=1;n<=10;n++) {
      const f=forecast(x,n), brute=tree(x,n);
      close(f.total,brute);
      close(f.mean,noise+brute/n);
      close(f.bound,(4/85)*Math.max(0,.25-x,x-.75));
      close(f.perStep,f.bound/n);
      assert.ok(0<=f.total && f.total<=f.bound);
    }
  }
});

test("The finite-time bound stays valid at the edges and across long horizons",()=>{
  for(let i=0;i<=1000;i++) {
    const x=i/1000, d=band(x);
    let previous=0;
    for(const n of [1,2,10,100,1000,10000]) {
      const f=forecast(x,n);
      close(f.total,forecast(1-x,n).total);
      assert.ok(previous<=f.total && f.total<=f.bound);
      assert.ok(f.mean<=floor+f.perStep+1e-15);
      if(d===0) assert.equal(f.total,0);
      previous=f.total;
    }
  }
  assert.ok(forecast(.750000001,10).total>0);
  close(command(.5),Math.SQRT1_2);
  close(command(.75),0);
  close(command(.25),1);
});

test("The model rejects invalid domains and uses no remote or persistent state",()=>{
  for(const x of [-.1,1.01,NaN,Infinity,"0",null]) {
    assert.throws(()=>reading(x,.2),/domain/);
    assert.throws(()=>reading(.5,x),/domain/);
    assert.throws(()=>forecast(x,1),/domain/);
  }
  for(const n of [-1,0,1.2,10001,Infinity,NaN]) assert.throws(()=>forecast(.1,n),/domain/);
  for(const w of [-1,2.1,Infinity,NaN,"1"]) assert.throws(()=>priced(.5,w),/domain/);
  assert.doesNotMatch(html,/<script[^>]*src=|https?:\/\/|fetch\(|localStorage|sessionStorage|@import/);
  for(const [,ref] of html.matchAll(/<a href="([^"]+)"/g)) {
    assert.ok(readFileSync(new URL(ref,import.meta.url)).length>0,ref);
  }
});

function mount(width) {
  const dom={};
  for(const [,id] of html.matchAll(/\bid="(\w+)"/g)) {
    assert.ok(!dom[id],"Duplicate id "+id);
    dom[id]={clientWidth:width,checked:false,events:{},attrs:{},
      setAttribute(k,v){this.attrs[k]=v},addEventListener(k,f){this.events[k]=f}};
  }
  for(const [,id,value] of html.matchAll(/<input [^>]*id="(\w+)"[^>]*value="([0-9.]+)"/g))
    dom[id].value=value;
  dom.horizon.value="10";
  const document={getElementById:id=>dom[id]};
  const window={addEventListener(k,f){this[k]=f}};
  vm.runInNewContext(model+"\n"+ui,{document,window});
  return {dom,window};
}

test("Manual commands, two reports, rewind, feedback, horizon and reset compose",()=>{
  const {dom:d}=mount(590);
  assert.equal(d.best.textContent,"0.0000");
  assert.ok(d.undo.disabled);
  d.action.value=".5";
  d.action.events.input();
  const first=independent(.9,.5);
  d.one.events.click();
  close(Number(d.prior.value),first.after[1]);
  const second=independent(first.after[1],.5);
  d.zero.events.click();
  assert.equal(d.word.textContent,"10");
  close(Number(d.prior.value),second.after[0]);
  close(parseFloat(d.sum.textContent),first.cost+second.cost,1e-6);
  close(parseFloat(d.probability.textContent),100*first.report[1]*second.report[0],.00051);
  d.undo.events.click();
  close(Number(d.prior.value),first.after[1]);
  assert.equal(d.word.textContent,"1");
  d.prior.value="1";
  d.prior.events.input();
  assert.ok(d.undo.disabled);
  d.auto.checked=true;
  d.auto.events.change();
  assert.equal(d.action.value,0);
  assert.ok(d.action.disabled);
  d.horizon.value="10000";
  d.horizon.events.change();
  close(Number(d.perStep.textContent),1/850000,1e-9);
  d.middle.events.click();
  d.one.events.click();
  close(Number(d.prior.value),.75);
  assert.equal(d.action.value,0);
  d.zero.events.click();
  close(Number(d.prior.value),.25);
  assert.equal(d.action.value,1);
  assert.equal(d.expected.textContent,"0");
  d.reset.events.click();
  assert.equal(d.horizon.value,"10");
  assert.equal(d.action.value,.85);
  assert.ok(!d.action.disabled && d.undo.disabled);
});

test("All three SVGs adapt to phone and desktop content widths and long histories",()=>{
  const {dom:d,window}=mount(270);
  for(let i=0;i<45;i++) d.one.events.click();
  assert.match(d.probability.textContent,/^10\^\(-/);
  assert.equal(d.word.textContent,"1".repeat(45));
  for(const width of [262,270,320,360,484,700]) {
    d.branches.clientWidth=width;
    d.trace.clientWidth=width;
    d.residual.clientWidth=width;
    window.resize();
    for(const node of [d.trace,d.branches,d.residual]) {
      const [,,w,h]=node.attrs.viewBox.split(" ").map(Number);
      assert.equal(w,width);
      assert.doesNotMatch(node.innerHTML,/NaN|Infinity|undefined/);
      assert.ok(node.attrs["aria-label"].length>25);
      for(const [,x,y] of node.innerHTML.matchAll(/<circle cx="([^"]+)" cy="([^"]+)"/g)) {
        assert.ok(0<Number(x) && Number(x)<w && 0<Number(y) && Number(y)<h);
      }
    }
  }
  assert.match(html,/@media\(max-width:550px\)/);
});

test("Forecast residuals agree with explicit posterior variances and charged costs",()=>{
  const prices=[0,.75,41/50,.83,417/500,.84,106/125,.85,8/9,.9,.99,1,1.5,2];
  for(let i=0;i<=100;i++) for(let j=0;j<=100;j++) {
    const x=i/100, u=j/100, ref=independent(x,u);
    const next=ref.report.reduce((sum,q,y)=>sum+q*ref.after[y]*(1-ref.after[y]),0);
    const distance=t=>Math.max(0,.25-t,t-.75);
    const nextD=ref.report.reduce((sum,q,y)=>sum+q*distance(ref.after[y]),0);
    for(const w of prices) {
      const point=pricePoint(x,w,u);
      const relative=w*x*(1-x), stage=ref.cost+relative;
      close(point.variance,next);
      close(point.residual,stage+w*next-(noise+3*w/16)-relative);
      close(point.corrected,stage+w*next-(noise+3*w/16)-relative+(distance(x)-nextD)/175);
      if(w<=41/50) assert.ok(point.residual>=-1e-15);
    }
  }
});

test("One report confines every later prediction to the narrower residual range",()=>{
  const w=417/500;
  // The stronger lower endpoint really needs the transient argument.
  assert.ok(pricePoint(0,w,0).residual<0);
  for(const x of [0,1/13,.25,.5,.75,12/13,1]) for(let i=0;i<=40;i++) {
    for(const next of independent(x,i/40).after) {
      assert.ok(1/13-1e-14<=next && next<=12/13+1e-14);
      for(let j=0;j<=40;j++) {
        const u=j/40;
        assert.ok(Math.abs(independent(next,u).p-.5)<=7/26+1e-14);
        assert.ok(pricePoint(next,w,u).residual>=-1e-15);
      }
    }
  }
});

test("The raw and corrected residuals can have opposite signs under push",()=>{
  const m=priced(.5,106/125);
  assert.ok(m.push.residual>0);
  assert.ok(m.push.corrected<=-1/400000);
  close(m.push.corrected,m.push.residual-3/14000);
});

test("The policy certificates have distinct scopes, including the half-belief tie",()=>{
  const prices=[0,.81,41/50,41/50+1e-12,417/500,417/500+1e-12,.84,
    106/125-1e-12,106/125,.85,8/9-1e-12,8/9,.9,1-1e-12,1,2];
  for(let i=0;i<=1000;i++) for(const w of prices) {
    const x=i/1000, m=priced(x,w);
    assert.equal(m.push.u,x<=.5?0:1);
    close(m.root.u,command(x));
    close(m.baseline,noise+3*w/16);
    close(m.charge,w*x*(1-x));
    if(w>=106/125) {
      const margin=w>=1?1/1600:w>=8/9?1/40000:1/400000;
      assert.equal(m.regime,w>=1?"heavy":w>=8/9?"strict":"corrected");
      assert.equal(m.margin,margin);
      assert.ok(m.push.corrected<=-1/400000);
      if(w>=8/9) assert.ok(m.push.residual<=-margin);
      close(m.ceiling,noise+3*w/16-margin);
    } else {
      assert.equal(m.ceiling,null);
      assert.equal(m.margin,null);
      assert.equal(m.regime,w<=417/500?"light":"gap");
    }
  }
});

test("Exact branching for the push policy respects the finite-horizon charge bound",()=>{
  function total(x,w,n) {
    if(!n) return 0;
    const p=independent(x,x>.5?1:0);
    return p.cost+w*x*(1-x)+p.report.reduce((a,q,y)=>a+q*total(p.after[y],w,n-1),0);
  }
  for(const x of [0,.12,.5,.51,.9,1]) for(const w of [106/125,.86,8/9,.95,1,1.4,2]) {
    const margin=w>=1?1/1600:w>=8/9?1/40000:1/400000;
    const potential=w*x*(1-x)+(w>=8/9?0:(.25-band(x))/175);
    for(const n of [1,3,5,9]) {
      assert.ok(total(x,w,n)<=n*(noise+3*w/16-margin)+potential+1e-13);
    }
  }
});

test("Changing prior and price updates the residual chart without altering the sequence",()=>{
  const {dom:d}=mount(270);
  d.one.events.click();
  const sequence=d.word.textContent, cost=d.cost.textContent;
  assert.match(d.regime.textContent,/Push beats/);
  assert.match(d.ceiling.textContent,/≤/);
  assert.equal(d.pushU.textContent,"0.000");
  const first=d.residual.innerHTML;
  d.pricedX.value=".501";
  d.pricedX.events.input();
  assert.equal(d.pushU.textContent,"1.000");
  assert.notEqual(d.residual.innerHTML,first);
  d.light.events.click();
  assert.equal(d.weightOut.textContent,"0.834");
  assert.match(d.regime.textContent,/stays optimal/);
  assert.match(d.proof.textContent,/first report/);
  d.gap.events.click();
  assert.match(d.regime.textContent,/open/);
  assert.equal(d.ceiling.textContent,"Uncertified");
  assert.match(d.proof.textContent,/cutoff/);
  d.strict.events.click();
  assert.equal(d.weightOut.textContent,"0.848");
  assert.match(d.regime.textContent,/Push beats/);
  assert.match(d.proof.textContent,/1\/400000/);
  assert.match(d.pushR.textContent,/^\+/);
  assert.match(d.adjusted.textContent,/^−/);
  close(Number(d.ceiling.textContent.slice(2)),noise+3*.848/16-1/400000,1e-8);
  d.weight.value=String(8/9);
  d.weight.events.input();
  assert.equal(d.weightOut.textContent,"8/9");
  assert.match(d.regime.textContent,/Push beats/);
  assert.match(d.proof.textContent,/1\/40000/);
  close(Number(d.ceiling.textContent.slice(2)),noise+1/6-1/40000,1e-8);
  d.heavy.events.click();
  assert.match(d.regime.textContent,/Push beats/);
  assert.match(d.proof.textContent,/1\/1600/);
  close(Number(d.ceiling.textContent.slice(2)),noise+3/16-1/1600,1e-8);
  assert.equal(d.word.textContent,sequence);
  assert.equal(d.cost.textContent,cost);
});
