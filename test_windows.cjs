// SPDX-License-Identifier: 0BSD
// Compare the actual instrument solver with direct triangular evaluation.
const fs = require('node:fs')
const assert = require('node:assert/strict')
const html = fs.readFileSync('docs/windows/index.html', 'utf8')
const solve = require('node:vm').runInNewContext('('+html.split('function solve')[1].split('function render')[0].replace(/^/,'function solve')+')')
function clip(x,L,s){return Math.round(Math.min(L,Math.max(-L,x))/s)*s}
let cases=0,stops=0
for(const L of [0,100,150])for(const s of [100,200]){
 const alphabet=[...new Set(Array.from({length:2*L+1},(_,i)=>clip(i-L,L,s)))]
 for(let seed=0;seed<90;seed++){
  const stages=Array.from({length:1+seed%4},(_,i)=>[
    100*((seed+2*i)%5-2),100*((Math.floor(seed/5)+i)%3-1),100*(1+(seed+i)%3),100*(1+i%2)])
  function value(y){
   for(const [a,b,l,t] of stages)y=y.slice(1).map((v,i)=>clip((a*y[i]+b*v)/100,l,t))
   return y[0]
  }
  const {peak,trace,sizes,tables,outputs}=solve(L,s,stages,false)
  const profiles=sizes.map(()=>new Set())
  function check(w,id){
   const depth=w.length
   let values
   if(depth===stages.length+1){
    const result=value(w)
    assert.ok(outputs[id]===result)
    values=[result]
   }else{
    values=alphabet.flatMap((x,i)=>check([x,...w],tables[depth][id][i]))
   }
   if(depth)profiles[depth-1].add(JSON.stringify(values))
   return values
  }
  const direct=check([],0)
  profiles.forEach((p,i)=>assert.equal(sizes[i],p.size))
  assert.equal(peak,Math.max(...direct.map(Math.abs)))
  assert.ok(trace[0].every(v=>Math.abs(v)<=L))
  assert.equal(peak,Math.abs(value(trace[0].map(v=>clip(v,L,s)))))
  const fast=solve(L,s,stages,true)
  assert.equal(fast.peak,peak)
  assert.ok(fast.trace[0].every(v=>Math.abs(v)<=L))
  assert.equal(peak,Math.abs(value(fast.trace[0].map(v=>clip(v,L,s)))))
  assert.equal(fast.corner,solve(L,s,stages,false).corner)
  const adaptive=solve(L,s,stages,'adaptive')
  assert.equal(adaptive.peak,peak)
  assert.equal(adaptive.corner,fast.corner)
  assert.ok(adaptive.trace[0].every(v=>Math.abs(v)<=L))
  assert.equal(peak,Math.abs(value(adaptive.trace[0].map(v=>clip(v,L,s)))))
  assert.ok(adaptive.limits.every((x,i,a)=>x<=peak && (!i||x>=a[i-1])))
  for(const budget of [0,1,3,9,27,81,500000])for(const eps of [0,100]){
   const a=solve(L,s,stages,'anytime',budget,eps)
   assert.ok(a.peak<=peak&&peak<=a.cap&&a.work<=budget)
   assert.equal(a.peak,Math.abs(value(a.trace[0].map(v=>clip(v,L,s)))))
   assert.ok(a.trace[0].every(v=>Math.abs(v)<=L))
   assert.equal(a.reason==='Exact',a.peak===a.cap)
   if(a.reason==='Within tolerance')assert.ok(peak-a.peak<=eps)
   if(!eps&&budget===500000)assert.equal(a.peak,a.cap)
   a.history.forEach(([,b,u,w],i,h)=>{
    assert.ok(b<=peak&&peak<=u&&w<=budget)
    if(i)assert.ok(h[i-1][1]<=b&&h[i-1][2]>=u)
   })
   stops++
  }
  cases++
 }
}
console.log(cases,'signed response tables, minimal widths, fixed and adaptive raw witnesses passed')
console.log(stops,'anytime certificates passed')
