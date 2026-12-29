// SPDX-License-Identifier: 0BSD
// Compare the actual instrument solver with direct triangular evaluation.
const fs = require('node:fs')
const assert = require('node:assert/strict')
const html = fs.readFileSync('docs/windows/index.html', 'utf8')
const solve = require('node:vm').runInNewContext('('+html.split('function solve')[1].split('function render')[0].replace(/^/,'function solve')+')')
function clip(x,L,s){return Math.round(Math.min(L,Math.max(-L,x))/s)*s}
let cases=0
for(const L of [0,100,150])for(const s of [100,200]){
 const alphabet=[...new Set(Array.from({length:2*L+1},(_,i)=>clip(i-L,L,s)))]
 for(let seed=0;seed<90;seed++){
  const stages=Array.from({length:1+seed%4},(_,i)=>[
    100*((seed+2*i)%5-2),100*((Math.floor(seed/5)+i)%3-1),100*(1+(seed+i)%3),100*(1+i%2)])
  function value(y){
   for(const [a,b,l,t] of stages)y=y.slice(1).map((v,i)=>clip((a*y[i]+b*v)/100,l,t))
   return Math.abs(y[0])
  }
  function exhaustive(w){return w.length===stages.length+1?value(w):Math.max(...alphabet.map(k=>exhaustive([...w,k])))}
  const {peak,trace}=solve(L,s,stages)
  assert.equal(peak,exhaustive([]))
  assert.ok(trace[0].every(v=>Math.abs(v)<=L))
  assert.equal(peak,value(trace[0].map(v=>clip(v,L,s))))
  cases++
 }
}
console.log(cases,'exhaustive comparisons and raw witnesses passed')