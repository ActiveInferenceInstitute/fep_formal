/** Independent checks of the offline exposure, inference and report guide. */
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import test from "node:test";
import vm from "node:vm";

const html=readFileSync(new URL("market.html",import.meta.url),"utf8");
const model=html.match(/<script id="model">([\s\S]*?)<\/script>/)[1];
const ui=html.match(/<script>([\s\S]*?)<\/script>/)[1];
const {quote,sensor,combined,initial,receive,streamID,policy,theta}=vm.runInNewContext(
  model+"\n({quote,sensor,combined,initial,receive,streamID,policy,theta})"
);
const close=(x,y,tol=2e-13)=>assert.ok(Math.abs(x-y)<tol,x+" vs "+y);

// Start with two explicit cash flows. Inventory is a separate loss term.
function branch(q,f,move) {
  const paid=q*10, recovered=q*(10+move), feeEach=Math.abs(q)*f/2;
  const net=(recovered-feeEach)-(paid+feeEach);
  return {gross:recovered-paid,net,loss:q*q-net};
}
function expected(x,q,f) {
  return x*branch(q,f,1).loss+(1-x)*branch(q,f,-1).loss;
}

test("Two cash-flow legs reproduce all 21,525 signed exposure cases and regret gaps",()=>{
  for(let i=0;i<=20;i++) for(let j=0;j<=24;j++) for(let k=-20;k<=20;k++) {
    const x=i/20,f=j/20,q=k/20,m=quote(x,q,f), optimum=expected(x,m.best,f);
    close(m.loss,expected(x,q,f));
    close(m.minimum,optimum);
    close(m.regret,m.loss-optimum);
    close(m.regret,m.distance+m.penalty);
    assert.ok(m.regret+1e-14>=(q-m.best)**2);
    assert.ok(m.penalty>=0 && m.regret>=0 && Math.abs(m.best)<=.5);
    for(const bit of [0,1]) {
      const outcome=m.outcomes[bit], move=bit?1:-1, ref=branch(q,f,move);
      assert.equal(outcome.move,move);
      close(outcome.prob,bit?x:1-x);
      close(outcome.gross,ref.gross);
      close(outcome.net,ref.net);
      close(outcome.loss,ref.loss);
    }
  }
});

test("The closed no-trade band includes both endpoints and expands to all beliefs",()=>{
  for(let i=0;i<=120;i++) {
    const f=i/100,lo=Math.max(0,(1-f)/2),hi=Math.min(1,(1+f)/2);
    for(const x of [lo,.5,hi]) {
      assert.equal(quote(x,.5,f).best,0);
      assert.equal(quote(x,0,f).regret,0);
    }
    if(f<1) {
      assert.ok(quote(lo-.001,0,f).best<0);
      assert.ok(quote(hi+.001,0,f).best>0);
    }
    for(let j=0;j<=100;j++) {
      const x=j/100, a=2*x-1, m=quote(x,0,f);
      close(m.best,(Math.max(0,a-f)-Math.max(0,-a-f))/2);
      close(quote(x,m.best,f).regret,0);
      close(quote(1-x,0,f).best,-m.best);
      if(f>=1) assert.equal(m.best,0);
    }
  }
  assert.ok(quote(.8,-.2,.1).penalty>0);
  close(quote(.8,.2,.1).penalty,0);
  close(quote(.75,.45,.2).regret,.09);
});

// Expand the current bit, the next bit and the noisy report separately.
// Unnormalized input weights permit a complete chronological replay.
function atoms(current,u) {
  const joint=[[0,0],[0,0]];
  for(const s of [0,1]) for(const next of [0,1]) for(const bit of [0,1]) {
    const upper=(1+2*s+u*u)/5;
    joint[next][bit]+=current[s]*(next?upper:1-upper)*(next===bit?.75:.25);
  }
  return joint;
}
function sums(joint) {
  const state=joint.map(([a,b])=>a+b);
  const report=[0,1].map(y=>joint[0][y]+joint[1][y]);
  let info=0;
  for(const next of [0,1]) for(const bit of [0,1]) {
    const mass=joint[next][bit];
    info+=mass*Math.log(mass/(state[next]*report[bit]));
  }
  return {state,report,efe:Math.log(2)-info};
}

test("All 10,201 sensor cases agree with latent enumeration and mutual information",()=>{
  for(let i=0;i<=100;i++) for(let j=0;j<=100;j++) {
    const x=i/100,u=j/100,m=sensor(x,u);
    const joint=atoms([1-x,x],u), ref=sums(joint);
    close(m.p,ref.state[1]);
    close(m.efe,ref.efe);
    close(m.chance[0]*m.after[0]+m.chance[1]*m.after[1],m.p);
    for(const bit of [0,1]) {
      close(m.chance[bit],ref.report[bit]);
      close(m.chance[bit]*m.after[bit],joint[1][bit]);
    }
  }
});

test("The constant price shift holds at zero fees and cutoff guidance stays scoped",()=>{
  const prices=[0,.5,417/500,.84,106/125,1,2];
  for(const w of prices) for(const x of [0,.1,.25,.5,.71,1]) for(const u of [0,.4,.75,1]) {
    const efe=sums(atoms([1-x,x],u)).efe, free=combined(x,0,u,w);
    close(free.stage,efe+w*x*(1-x)-w/4);
    assert.equal(free.regime,w<=.834?"root":w<.848?"open":"strict");
    for(const f of [1e-10,.2,.6,1,1.2]) {
      const m=combined(x,f,u,w);
      close(m.stage,efe+w*expected(x,quote(x,0,f).best,f));
      assert.notEqual(m.reason,"push");
    }
  }
});

test("The rule’s limiting average matches the recurrent beliefs and both explicit payoffs",()=>{
  for(const x of [.25,.75]) {
    const u=x===.25?1:0, joint=atoms([1-x,x],u), {report,efe}=sums(joint);
    close(joint[1][0]/report[0],.25);
    close(joint[1][1]/report[1],.75);
    for(let i=0;i<=1200;i++) for(const w of [0,.84,1,16/9,10]) {
      const f=i/1000, q=quote(x,0,f).best, m=combined(x,f,u,w);
      close(m.limit,efe+w*expected(x,q,f));
      close(m.limit,m.stage);
    }
  }
});

test("The half-fee jump respects both exact rational thresholds and their strict sides",()=>{
  const eps=Number.EPSILON;
  for(const f of [0,.001,.25,.499,.5-eps]) {
    assert.equal(policy(f,.834),"inherit");
    assert.equal(policy(f,8/9),f===0?"push":"probe");
    assert.equal(policy(f,1),f===0?"push":"probe");
  }
  assert.equal(policy(.499,8/9-eps),"gap");
  assert.equal(policy(.499,.888),"quadratic");
  assert.equal(policy(.425,.88),"quadratic");
  assert.equal(policy(.425,.881),"gap");
  assert.equal(policy(.5,8/9),"half");
  assert.equal(policy(.5,16/9),"half");
  assert.equal(policy(.5,16/9+eps),"halfLoss");
  assert.equal(policy(.5+eps,16/9),"bound");
  assert.equal(policy(.5+eps,2),"gap");
  assert.equal(policy(0,.848-eps),"gap");
  assert.equal(policy(0,.848),"push");
  assert.equal(policy(eps,.848),"gap");
});

test("At each small fee the quadratic condition and strict probe bracket the undecided prices",()=>{
  for(let i=1;i<500;i++) for(let j=834;j<=889;j++) {
    // With fee i/1000 and price j/1000 clear denominators after expanding the square.
    const holds=81*j*1000<=40000000+128*i*(1000-i);
    const verdict=policy(i/1000,j/1000);
    assert.equal(verdict,j===834?"inherit":j===889?"probe":holds?"quadratic":"gap");
  }
});

test("Reachable-belief bound contains the simpler idle guarantee and respects the all-weight threshold",()=>{
  close((4*theta+7)**2,105);
  assert.ok(.811<theta && theta<.812);
  for(let i=501;i<=811;i++) {
    const f=i/1000;
    for(const w of [1,16/9,2,4,10,20,100,1e6]) {
      // Invert the sufficient weight bound to test a minimum fee independently.
      const required=theta-(theta-.5)*4/(3*Math.sqrt(w));
      assert.equal(policy(f,w),f>=required?"bound":"gap");
      if(w*(22-26*f)**2<=144) assert.equal(policy(f,w),"bound");
    }
  }
  assert.equal(policy(.6,3.75),"bound");
  assert.equal(policy(.6,10),"gap");
  assert.equal(policy(theta-1e-10,1e22),"gap");
  for(const f of [theta,.812,1,1.2,100]) for(const w of [0,2,10,1e22])
    assert.equal(policy(f,w),"all");
  assert.ok(quote(1,0,.812).best>0);
});

const packet=(sequence,bit=1)=>({stream:streamID,sequence,verified:true,bit});
const decision={q:.45,f:.2,u:.5};

test("Only the expected stream, exact next sequence and external valid verdict advance state",()=>{
  const first=receive(initial(.75),packet(1),decision);
  assert.equal(first.ok,true);
  const state=Object.freeze(first.state);
  Object.freeze(state.history);
  const before=JSON.stringify(state);
  for(const fields of [{verified:false},{verified:1},{verified:"true"},{stream:"SIM-B"},
      {sequence:1},{sequence:3},{sequence:2.1},{sequence:"2"},{sequence:NaN},{bit:2},{bit:null}]) {
    const result=receive(state,{...packet(2),...fields},decision);
    assert.equal(result.ok,false);
    assert.equal(result.state,state);
    assert.equal(JSON.stringify(state),before);
  }
  const accepted=receive(state,packet(2,0),decision);
  assert.equal(accepted.ok,true);
  assert.equal(accepted.state.next,3);
  assert.equal(state.next,2);
});

test("All 256 eight-report paths match unnormalized weights without settlement feedback",()=>{
  let total=0;
  for(let word=0;word<256;word++) {
    let a=initial(.61), b=initial(.61), weights=[.39,.61];
    for(let k=0;k<8;k++) {
      const bit=(word>>k)&1, u=(k%4)/3, msg=packet(k+1,bit);
      const previous=a.x, signed=previous-.5;
      a=receive(a,msg,{q:signed,f:.2,u}).state;
      b=receive(b,msg,{q:-1,f:1.1,u}).state;
      const joint=atoms(weights,u);
      weights=joint.map(r=>r[bit]);
      const mass=weights[0]+weights[1];
      close(a.x,weights[1]/mass);
      close(a.x,b.x);
      close(a.logP,Math.log10(mass));
      close(a.logP,b.logP);
      assert.equal(a.history[k].q,signed);
      assert.equal(a.history[k].x,previous);
      assert.equal(a.history[k].after,a.x);
    }
    total+=weights[0]+weights[1];
  }
  close(total,1);
});

test("Domain checks reject non-numeric and unsupported controls",()=>{
  for(const bad of [-.01,1.01,"0",NaN,null,Infinity]) {
    assert.throws(()=>initial(bad),/domain/);
    assert.throws(()=>sensor(.5,bad),/domain/);
    assert.throws(()=>quote(bad,.2,.1),/domain/);
  }
  for(const bad of [NaN,Infinity,"0",null,1.1,-1.1]) assert.throws(()=>quote(.5,bad,.1),/domain/);
  for(const bad of [NaN,Infinity,"0",null,-.1,1.21]) assert.throws(()=>quote(.5,0,bad),/domain/);
  for(const bad of [NaN,Infinity,"0",null,-.1]) {
    assert.throws(()=>combined(.5,.1,.5,bad),/domain/);
    assert.throws(()=>policy(bad,1),/domain/);
  }
});

function mount(width=600) {
  const dom={};
  for(const [,tag,id,attrs] of html.matchAll(/<(\w+)\b[^>]*?\bid="(\w+)"([^>]*)>/g)) {
    assert.ok(!dom[id],"Duplicate id "+id);
    dom[id]={tag,value:attrs.match(/value="([^"]*)"/)?.[1]??"",checked:attrs.includes("checked"),
      clientWidth:width,events:{},attrs:{},style:{},
      addEventListener(k,f){this.events[k]=f},setAttribute(k,v){this.attrs[k]=v}};
  }
  const document={getElementById:id=>dom[id]};
  const window={addEventListener(k,f){this[k]=f}};
  vm.runInNewContext(model+"\n"+ui,{window,document});
  return {dom,window};
}

test("UI choices are recorded before the report and rejected packets preserve every step",()=>{
  const {dom:d}=mount();
  close(Number(d.regret.textContent),.09);
  close(Number(d.loss.textContent),.0675);
  assert.equal(d.best.textContent,"+0.1500");
  assert.equal(d.history.hidden,true);
  assert.match(d.outcomes.innerHTML,/Down −1/);
  assert.match(d.outcomes.innerHTML,/Up \+1/);
  d.stream.value="SIM-B";
  d.one.events.click();
  assert.equal(d.status.attrs["data-rejected"],"true");
  assert.match(d.status.textContent,/stream/);
  assert.equal(d.step.textContent,"Step 1");
  d.restore.events.click();
  d.seq.value="2";
  d.zero.events.click();
  assert.match(d.status.textContent,/Expected sequence 1/);
  d.restore.events.click();
  d.valid.checked=false;
  d.zero.events.click();
  assert.match(d.status.textContent,/verdict/);
  assert.equal(d.records.innerHTML,"");
  assert.equal(d.prior.value,.75);
  d.restore.events.click();
  d.follow.checked=true;
  d.follow.events.change();
  assert.ok(d.exposure.disabled);
  close(d.exposure.value,.15);
  d.one.events.click();
  assert.equal(d.step.textContent,"Step 2");
  assert.equal(d.seq.value,2);
  assert.equal(d.history.hidden,false);
  assert.match(d.records.innerHTML,/75.0%.*\+0.15/);
  const x=Number(d.prior.value), row=d.records.innerHTML;
  close(x,sensor(.75,.5).after[1]);
  close(d.exposure.value,quote(x,0,.2).best);
  d.seq.value="1";
  d.one.events.click();
  assert.equal(d.prior.value,x);
  assert.equal(d.records.innerHTML,row);
  assert.equal(d.step.textContent,"Step 2");
  d.restore.events.click();
  d.zero.events.click();
  assert.equal(d.records.innerHTML.match(/<tr>/g).length,2);
  d.restart.events.click();
  assert.equal(d.history.hidden,true);
  assert.equal(d.seq.value,1);
  close(d.prior.value,sensor(x,.5).after[0]);
});

test("Fee controls, both zero-fee endpoints, no-trade band and reset remain synchronized",()=>{
  const {dom:d}=mount();
  assert.match(d.conclusion.textContent,/Strictly worse/);
  d.flat.events.click();
  assert.equal(d.best.textContent,"0");
  d.short.events.click();
  assert.equal(d.best.textContent,"−0.2000");
  d.fee.value="1.2";
  d.fee.events.input();
  assert.equal(d.band.style.width,"100.00000%");
  d.zeroFee.events.click();
  assert.equal(d.band.style.width,"0.00000%");
  for(const [price,pattern] of [[.834,/minimizes/],[.84,/unresolved/],[.848,/push rule beats/]]) {
    d.weight.value=String(price);
    d.weight.events.input();
    assert.match(d.conclusion.textContent,pattern);
    close(Number(d.stage.textContent),combined(.2,0,.5,price).stage,1e-6);
  }
  d.priced.events.click();
  assert.match(d.conclusion.textContent,/unresolved/);
  d.one.events.click();
  d.prior.value=".6";
  d.prior.events.input();
  assert.equal(d.history.hidden,true);
  d.reset.events.click();
  assert.equal(d.step.textContent,"Step 1");
  close(d.prior.value,.75);
  close(d.exposure.value,.45);
  close(Number(d.regret.textContent),.09);
});

test("The fee and price presets switch certificates without changing recorded decisions",()=>{
  const {dom:d}=mount(260);
  const choose=(id,state)=>{
    d[id].events.click();
    assert.equal(d.conclusion.attrs["data-state"],state,id);
    assert.equal(Number(d.fee.value),Number(d.phaseFee.value));
    assert.match(d.policyMap.attrs["aria-label"],/cutoff jumps/);
    close(Number(d.ruleCost.textContent),combined(.5,Number(d.fee.value),0,Number(d.weight.value)).limit,1e-6);
  };
  choose("feeBelow","strict");
  assert.equal(d.feeOut.textContent,"0.499");
  d.one.events.click();
  assert.match(d.records.innerHTML,/0\.499/);
  const record=d.records.innerHTML;
  choose("lowWeight","root");
  choose("probeWeight","strict");
  assert.equal(d.weightOut.textContent,"8/9");
  choose("unitWeight","strict");
  choose("feeHalf","root");
  choose("halfWeight","root");
  assert.equal(d.weightOut.textContent,"16/9");
  d.weight.value="1.77777777777778";
  d.actuator.events.input();
  assert.equal(d.conclusion.attrs["data-state"],"root");
  assert.equal(d.weightOut.textContent,"16/9");
  choose("highWeight","strict");
  choose("feeHigh","open");
  choose("feeAll","root");
  assert.match(d.conclusion.textContent,/every nonnegative/);
  d.phaseFee.value=".425";
  d.phaseFee.events.input();
  d.weight.value=".88";
  d.weight.events.input();
  assert.match(d.conclusion.textContent,/quadratic/);
  assert.equal(Number(d.fee.value),.425);
  assert.equal(d.records.innerHTML,record);
});

test("Both chart views, the filter and a long accepted record adapt to narrow content",()=>{
  const {dom:d,window}=mount(260);
  for(let i=0;i<60;i++) (i%2?d.one:d.zero).events.click();
  assert.equal(d.records.innerHTML.match(/<tr>/g).length,12);
  assert.match(d.historySummary.textContent,/60 accepted/);
  assert.match(d.historySummary.textContent,/10\^\(-/);
  for(const width of [250,270,310,360,484,700]) {
    d.plot.clientWidth=d.branches.clientWidth=d.policyMap.clientWidth=width;
    for(const mode of ["ruleView","lossView"]) {
      d[mode].events.click();
      assert.equal(d[mode].attrs["aria-pressed"],"true");
      for(const prior of [0,.5,1]) {
        d.prior.value=prior;
        d.prior.events.input();
        d.exposure.value=2*prior-1;
        d.exposure.events.input();
        window.resize();
        for(const node of [d.plot,d.branches,d.policyMap]) {
          const [,,w,h]=node.attrs.viewBox.split(" ").map(Number);
          assert.equal(w,width);
          assert.doesNotMatch(node.innerHTML,/NaN|Infinity|undefined/);
          assert.ok(node.attrs["aria-label"].length>30);
          for(const [,x,y] of node.innerHTML.matchAll(/<circle cx="([^"]+)" cy="([^"]+)"/g))
            assert.ok(0<Number(x) && Number(x)<w && 0<Number(y) && Number(y)<h);
        }
      }
    }
  }
  assert.match(html,/@media\(max-width:370px\)/);
});

test("The offline example uses local references and a simulated external verdict",()=>{
  assert.doesNotMatch(html,/<script[^>]*src=|https?:\/\/|fetch\(|WebSocket|XMLHttpRequest|localStorage|sessionStorage|@import|crypto\./);
  assert.match(html,/page performs no signature verification/);
  const refs=Array.from(html.matchAll(/<a href="([^"]+)"/g),match=>match[1]);
  for(const file of ["../../docs/research/market-control.md","belief.html","test-market.mjs",
    ...["Light","Probe","Idle","Phase","Ceiling","Approach","Reach"].map(k=>"integration/Market"+k+".lean")])
    assert.ok(refs.includes(file),file);
  for(const file of refs) assert.doesNotMatch(file,/^(?:[a-z]+:|\/\/)/i);
});
