/** Offline consistency checks for the embedded panel, forecast scores and order ledger. */
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {existsSync,readFileSync} from "node:fs";
import test from "node:test";
import {fileURLToPath} from "node:url";
import vm from "node:vm";

const local=file=>fileURLToPath(new URL(file,import.meta.url));
const read=file=>readFileSync(local(file),"utf8");
const html=read("portfolio.html");
const csv=html.match(/<script type="text\/plain" id="panel">([\s\S]*?)<\/script>/)[1];
const core=html.match(/<script id="model">([\s\S]*?)<\/script>/)[1];
const ui=html.match(/<script>([\s\S]*?)<\/script>/)[1];
const {parsePanel,study,opening,execute,value,bestEntry}=vm.runInNewContext(
  core+"\n({parsePanel,study,opening,execute,value,bestEntry})"
);
const panel=parsePanel(csv);
function near(a,b,tol=2e-13) {
  assert.ok(Math.abs(a-Number(b))<tol,String(a)+" vs "+String(b));
}

test("The embedded panel matches the ECB projection byte for byte",()=>{
  assert.equal(csv,read("ecb-2024.csv"));
  assert.equal(panel.length,256);
  assert.equal(panel[0].day,"2024-01-02");
  assert.equal(panel.at(-1).day,"2024-12-31");
  assert.equal(panel[0].values[1],.86645);
  const [header,first,second]=csv.split("\n");
  for(const bad of [first,"2024-01-03,NaN,1","2024-01-04,2,0","2024-01-04,1"]){
    assert.throws(()=>parsePanel([header,first,bad].join("\n")),/row/);
  }
  assert.throws(()=>parsePanel([header,second,first].join("\n")),/row/);
  for(const n of [0,1,4.5,254]) assert.throws(()=>study(panel,n),/split|lag/);
});

test("Both assets agree with independent Python rational estimates for five chronological splits",()=>{
  const pinned=local("../../.venv/bin/python");
  const python=existsSync(pinned)?pinned:"python3";
  for(const n of [40,95,160,203,234]) {
    const ref=JSON.parse(execFileSync(python,["-IB",local("calibrate_portfolio.py"),
      "--csv",local("ecb-2024.csv"),"--train",String(n)],{encoding:"utf8"}));
    const actual=study(panel,n), model=actual.model, trained=ref.training;
    assert.equal(actual.test[0].origin.day,ref.split.training_end);
    assert.equal(actual.test[0].end.day,ref.split.first_test_target);
    assert.equal(actual.test.length,ref.split.heldout);
    for(const [m,r] of [[model.higher,trained.lag_a_up],[model.other,trained.lag_a_flat_or_down],
                        [model.all,trained.unconditional]]) {
      assert.equal(m.n,r.n);
      for(const i of [0,1]) {
        near(m.mu[i],r.mean[i],2e-16);
        near(m.prob[i],r.up_probability[i]);
        for(const j of [0,1]) near(m.covariance[i][j],r.covariance[i][j],2e-18);
      }
    }
    for(const i of [0,1]) {
      for(const j of [0,1]) {
        near(model.within[i][j],trained.within_covariance[i][j],2e-18);
        near(model.between[i][j],trained.between_covariance[i][j],2e-18);
      }
      const s=actual.scores[i], r=ref.heldout[i?"asset_b":"asset_a"];
      for(const [a,b] of [[s.conditional,r.conditional],[s.baseline,r.unconditional]]) {
        near(a.sse,b.return_sse,2e-16);
        near(a.brier,b.brier.mse);
        near(a.log,b.log_loss_nats);
        near(a.laplace,b.laplace_log_loss_nats);
        for(const k of ["reliability","resolution","uncertainty"]) near(a[k],b.brier[k]);
        assert.equal(a.bins.length,b.brier.bins.length);
        for(const [index,bin] of a.bins.entries()) {
          const target=b.brier.bins[index];
          assert.equal(bin.n,target.n);
          near(bin.p,target.forecast);
          near(bin.observed,target.observed_mean);
        }
      }
    }
  }
});

test("Every selectable split satisfies total covariance and the empirical Brier identity",()=>{
  for(let train=40;train<=234;train++) {
    const {model:m,scores,test:rows}=study(panel,train);
    assert.equal(m.higher.n+m.other.n,train);
    assert.equal(rows.length,254-train);
    for(const i of [0,1]) {
      for(const j of [0,1]) near(m.within[i][j]+m.between[i][j],m.all.covariance[i][j],1e-18);
      for(const s of [scores[i].conditional,scores[i].baseline]) {
        near(s.uncertainty-s.resolution+s.reliability,s.brier);
        assert.ok([s.sse,s.brier,s.log,s.laplace].every(Number.isFinite));
      }
    }
  }
});

test("Changing each future price leaves earlier predictions and fitted laws fixed",()=>{
  const {model,test:original}=study(panel,160);
  for(let i=162;i<panel.length;i++) {
    const changed=panel.slice();
    changed[i]={...panel[i],values:[panel[i].values[0]*1.2,panel[i].values[1]*.9]};
    const fresh=study(changed,160);
    assert.deepEqual(fresh.model,model);
    for(let j=0;j<=i-162;j++) assert.deepEqual(fresh.test[j].prediction,original[j].prediction);
    assert.notEqual(fresh.test[i-162].returns[1],original[i-162].returns[1]);
  }
});

test("Midpoint execution posts signed cash flows and restores marks on a closed path",()=>{
  const first=execute(opening,[1.2,-.4],[0,0],.6);
  near(first.quotes[0],10.21);
  near(first.quotes[1],8.09);
  near(first.after.cash,13.856);
  near(first.after.marks[1],8.18);
  near(first.change,.216);
  const undo=execute(first.after,opening.units,[0,0],.6);
  near(undo.after.marks[0],10);
  near(undo.after.marks[1],8);
  near(undo.after.cash,19.928);
  near(value(undo.after)-value(opening),-.072);
  const neutral=execute(opening,[.3,.2],[0,0],.6);
  near(neutral.shift[0],0);
  near(neutral.shift[1],0);
  assert.ok(neutral.change<0);
  assert.throws(()=>execute(opening,[1,0],[0,0],-1),/order/);
  assert.throws(()=>execute(opening,[1],[0,0],1),/order/);
});

test("All two-step paths on a signed grid satisfy direct wealth and endpoint decompositions",()=>{
  const grid=[-1,0,.5,1], moves=[[0,0],[.12,-.08]];
  let count=0;
  for(const gamma of [0,.6,1.5]) for(const a of grid) for(const b of grid)
    for(const c of grid) for(const d of grid) for(const r of moves) for(const s of moves) {
      const first=execute(opening,[a,b],r,gamma);
      const second=execute(first.after,[c,d],s,gamma);
      const delta=c-.6+(d+.4)/2;
      near(second.after.marks[0],10+gamma*delta+r[0]+s[0]);
      near(second.after.marks[1],8+gamma*delta/2+r[1]+s[1]);
      const cost=(x,y)=>.03*Math.abs(x)+.02*Math.abs(y)+.05*x*x+.08*y*y;
      const friction=cost(a-.6,b+.4)+cost(c-a,d-b);
      const gross=a*r[0]+b*r[1]+c*s[0]+d*s[1];
      const impact=gamma/2*((c+d/2)**2-.4**2);
      near(value(second.after)-value(opening),gross-friction+impact);
      near(first.change+second.change,gross-friction+impact);
      near(first.potential+second.potential,impact);
      count++;
    }
  assert.equal(count,3072);
});

function mount(width=620) {
  const dom={};
  for(const [,id,attrs] of html.matchAll(/<\w+\b[^>]*?\bid="(\w+)"([^>]*)>/g)) {
    assert.ok(!dom[id],"Duplicate id "+id);
    dom[id]={value:attrs.match(/value="([^"]+)"/)?.[1],clientWidth:width,attrs:{},events:{},style:{},
      addEventListener(k,fn){this.events[k]=fn},setAttribute(k,v){this.attrs[k]=v}};
  }
  dom.panel.textContent=csv;
  const window={addEventListener(k,fn){this[k]=fn}};
  const document={getElementById:key=>dom[key]};
  vm.runInNewContext(core+"\n"+ui,{document,window});
  return {d:dom,window};
}
test("Held-out date selection and score tabs are synchronized at narrow and wide widths",()=>{
  const {d,window}=mount(255);
  assert.match(d.trainingDates.textContent,/2024-08-19/);
  assert.equal(d.target.textContent,"1 / 94");
  assert.match(d.lag.textContent,/2024-08-19 → 2024-08-20/);
  assert.match(d.summary.textContent,/higher by 0.009884/);
  assert.match(d.scores.innerHTML,/0.729150/);
  d.gbp.events.click();
  assert.match(d.summary.textContent,/lower by 0.000653/);
  assert.equal(d.gbp.attrs["aria-pressed"],"true");
  d.next.events.click();
  assert.equal(d.target.textContent,"2 / 94");
  d.previous.events.click();
  assert.ok(d.previous.disabled);
  for(const n of [40,160,234]) {
    d.train.value=n; d.train.events.input();
    assert.equal(d.cursor.max,253-n);
    d.cursor.value=d.cursor.max;
    d.cursor.events.input();
    assert.ok(d.next.disabled);
    assert.match(d.lag.textContent,/2024-12-31/);
    for(const w of [250,320,475,800]) {
      d.series.clientWidth=w;
      window.resize();
      assert.equal(d.series.attrs.viewBox,"0 0 "+w+" 225");
      assert.doesNotMatch(d.series.innerHTML,/NaN|undefined|Infinity/);
      assert.match(d.series.attrs["aria-label"],/2024-12-31/);
    }
  }
  d.reset.events.click();
  assert.equal(d.target.textContent,"1 / 94");
  assert.equal(d.asset.textContent,"USD");
});
test("The independent synthetic ledger survives a refit and locks its impact parameter",()=>{
  const {d}=mount();
  assert.ok(d.close.disabled);
  assert.equal(d.cost.textContent,"0.0360");
  d.book.events.click();
  assert.ok(d.impact.disabled && d.book.disabled);
  const history=d.history.innerHTML;
  d.train.value=95; d.train.events.input();
  assert.equal(d.history.innerHTML,history);
  d.close.events.click();
  assert.match(d.history.innerHTML,/19.928/);
  assert.match(d.ledgerIdentity.textContent,/−?0.0720/);
  d.clear.events.click();
  assert.ok(!d.impact.disabled);
  d.move.checked=true; d.move.events.change();
  d.book.events.click();
  d.close.events.click();
  assert.match(d.history.innerHTML,/10.120.*7.920/);
  assert.equal(d.count.textContent,95);
});
test("Only the attribution link points off-site and the page makes no external requests",()=>{
  const links=[...html.matchAll(/href="([^"]+)"/g)].map(m=>m[1]);
  assert.equal(links.filter(x=>x.startsWith("https://")).length,1);
  assert.ok(links.some(x=>x.startsWith("https://www.ecb.europa.eu/")));
  assert.match(html,/© European Central Bank/);
  assert.doesNotMatch(html,/<script[^>]*src=|@import|fetch\(|WebSocket|XMLHttpRequest|localStorage/);
  for(const x of ["ecb-2024.csv","extract_ecb.py","calibrate_portfolio.py",
                  "../../docs/research/portfolio-control.md"]) assert.ok(links.includes(x));
});

test("The horizon entry satisfies the fee slopes and the quadratic gap in all forty periods",()=>{
  for(const bad of [0,41,2.5,NaN,"2"]) assert.throws(()=>bestEntry(bad),/horizon/);
  for(let n=1;n<=40;n++) {
    const {x,y,saving,full,gain}=bestEntry(n);
    const bill=(a,b)=>n*(a*a+b*b+(a-b)**2-1.5*a)+2*(Math.abs(a)+Math.abs(b));
    near(-bill(x,y),saving);
    near(-bill(.5,.25),full);
    near(bill(.5,.25)-bill(x,y),gain);
    assert.equal(saving>0,n>=2);
    assert.equal(full===0,n===4);
    assert.equal(full>0,n>=5);
    assert.equal(x>0,n>=2);
    assert.equal(y>0,n>=5);
    assert.ok(x>=0 && y>=0 && x<.5 && y<.25);
    if(n>4) near(gain,2/n);
    // Use the common denominator 8n to test both supporting slopes with integers.
    const scale=8*n, a=Math.round(x*scale), b=Math.round(y*scale);
    near(a/scale,x); near(b/scale,y);
    const sx=n*(3*scale/2-4*a+2*b), sy=n*(2*a-4*b);
    assert.ok(Math.abs(sx)<=2*scale && Math.abs(sy)<=2*scale);
    assert.equal(sx*a,2*scale*Math.abs(a));
    assert.equal(sy*b,2*scale*Math.abs(b));
    assert.equal(sy===2*scale,n>=4);
    for(let i=-8;i<=8;i++) for(let j=-8;j<=8;j++) {
      const da=i/8-x, db=j/8-y;
      const floor=n*(da*da+db*db+(da-db)**2);
      assert.ok(bill(i/8,j/8)-bill(x,y)+2e-13>=floor);
    }
  }
});
test("The horizon controls show the entry, break-even and second-asset switches independently",()=>{
  const {d}=mount(260);
  assert.equal(d.holdingA.textContent,"A = 0.1250");
  assert.equal(d.entrySaving.textContent,"0.0625");
  assert.equal(d.fullSaving.textContent,"-0.7500");
  assert.equal(d.targetGain.textContent,"0.8125");
  assert.equal(d.sizeA.style.width,"25.00%");
  const before=d.orders.innerHTML;
  d.onePeriod.events.click();
  assert.equal(d.entrySaving.textContent,"0.0000");
  d.fourPeriods.events.click();
  assert.equal(d.fullSaving.textContent,"0.0000");
  assert.equal(d.sizeB.style.width,"0.00%");
  d.fivePeriods.events.click();
  assert.equal(d.holdingB.textContent,"B = 0.0500");
  assert.equal(d.targetGain.textContent,"0.4000");
  d.horizon.value=40;
  d.horizon.events.input();
  assert.equal(d.fortyPeriods.attrs["aria-pressed"],"true");
  assert.equal(d.targetGain.textContent,"0.0500");
  assert.equal(d.orders.innerHTML,before);
  d.book.events.click();
  assert.equal(d.periods.textContent,"40");
  assert.match(html,/arbitrary positions.*long-run controller theorem/);
});
