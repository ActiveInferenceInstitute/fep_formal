// Reproduce the examples independently of Lean. Integer products decide
// equality of likelihood ratios. Floating point only measures the losses.
import test from 'node:test'
import assert from 'node:assert/strict'

const sum = xs => xs.reduce((a, b) => a+b, 0)
const dot = (a,b) => sum(a.map((x,i) => x*b[i]))
const close = (x,y) => assert.ok(Math.abs(x-y) < 2e-12, [x,y].join(' versus '))
const push = (p,k) => k[0].map((_,j) => dot(p,k.map(row => row[j])))
const comp = (k,g) => k.map(row => push(row,g))
function kl(p,q) {
  return sum(p.map((v,i) => v ? v*Math.log(v/q[i]) : 0))
}
function fisher(p,q) {
  return sum(p.map((v,i) => q[i] ? (v-q[i])**2/q[i] : 0))
}
function lost(p,q,k) {
  const a=push(p,k), b=push(q,k)
  return sum(a.map((v,j) => v ? v*kl(p.map((x,i) => x*k[i][j]/v),
    q.map((x,i) => x*k[i][j]/b[j])) : 0))
}
function decoder(p,q,k) {
  const a=push(p,k), b=push(q,k)
  return q.map((x,i) => sum(a.map((v,j) => b[j] ? v*x*k[i][j]/b[j] : 0)))
}
test('KL, mixture Fisher and reference-posterior recovery agree on sparse experiments', () => {
  const weights=[]
  for(let a=0;a<=4;a++) for(let b=0;b<=4-a;b++) weights.push([a,b,4-a-b])
  const grid=[0,.5,1]
  let checked=0, exact=0, strict=0
  for(const u of weights) for(const w of weights) {
    if(u.some((v,i)=>v && !w[i])) continue
    const p=u.map(x=>x/4), q=w.map(x=>x/4)
    for(const i of grid) for(const j of grid) for(const l of grid) {
      const k=[i,j,l].map(x=>[x,1-x]), a=push(p,k), b=push(q,k)
      // On every common occupied output, the input likelihood ratio is constant.
      const ok=k.every((row,x)=>row.every((v,y)=>!v || !w[x] || u[x]*b[y]===w[x]*a[y]))
      const gap=kl(p,q)-kl(a,b), delta=fisher(p,q)-fisher(a,b)
      const reconstruction=decoder(p,q,k)
      close(gap,lost(p,q,k))
      const variance=sum(k.map((row,x)=>sum(row.map((v,y)=>
        v && q[x] ? q[x]*v*(p[x]/q[x]-a[y]/b[y])**2 : 0))))
      close(delta,variance)
      assert.equal(gap<1e-12,ok)
      assert.equal(delta<1e-12,ok)
      assert.equal(reconstruction.every((v,x)=>Math.abs(v-p[x])<1e-12),ok)
      const g=[[.75,.25],[.25,.75]]
      close(lost(p,q,comp(k,g)),gap+lost(a,b,g))
      if(ok) exact++; else strict++
      checked++
    }
  }
  assert.ok(exact>0 && strict>0)
  console.log({checked,exact,strict})
})
test('an unrelated score direction cannot certify recovery', () => {
  const q=[.25,.25,.25,.25], k=[[1,0],[1,0],[0,1],[0,1]]
  const u=[.375,.375,.125,.125], p=[.375,.125,.375,.125]
  close(fisher(u,q),fisher(push(u,k),push(q,k)))
  close(kl(push(p,k),push(q,k)),0)
  assert.ok(kl(p,q)>0)
})
test('a deterministic report reverses a strict expected free energy ranking', () => {
  const c=[.45,.05,.5], p=[.75,.05,.2], q=[.05,.45,.5]
  const g=[[1,0],[1,0],[0,1]]
  // Identity likelihood and deterministic grouping have zero ambiguity.
  const fine=kl(q,c)-kl(p,c)
  const coarse=kl(push(q,g),push(c,g))-kl(push(p,g),push(c,g))
  assert.ok(fine>0 && coarse<0)
  close(fine-coarse,lost(q,c,g)-lost(p,c,g))
  console.log({fine,coarse})
})
test('a fair report independent of state can increase expected free energy', () => {
  const p=[.5,.5],g=[[.5,.5],[.5,.5]]
  const expected=kl(push(p,g),push(p,g))+dot(p,g.map(row=>-dot(row,row.map(Math.log))))
  close(expected,Math.log(2))
  close(lost(p,p,g),0)
})
test('reflection erases path direction even though all edges have nonzero current', () => {
  const p=[],q=[],k=[]
  function visit(s,n,f,r,b) {
    if(n===0) {
      p.push(f);q.push(r)
      k.push(Array.from({length:64},(_,j)=>Number(b===j)))
      return
    }
    for(const [d,w,z] of [[0,1,1],[1,4,1],[2,1,4]]) {
      const t=(s+d)%3
      visit(t,n-1,f*w/6,r*z/6,2*b+Number(t===0))
    }
  }
  for(let s=0;s<3;s++) visit(s,5,1/3,1/3,Number(s===0))
  close(sum(p),1);close(sum(q),1)
  close(kl(p,q),5*Math.log(2))
  const a=push(p,k),b=push(q,k)
  a.forEach((v,j)=>close(v,b[j]))
  close(lost(p,q,k),kl(p,q))
})
