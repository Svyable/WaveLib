// SPDX-License-Identifier: 0BSD
import test from "node:test";
import assert from "node:assert/strict";
import {compute} from "./model.mjs";
test("reference envelope and first samples",()=>{
 const r=compute();
 assert.ok(Math.abs(r.bound-.5)<1e-12);
 assert.equal(r.safe,true);
 assert.equal(r.y[0],0);
 assert.ok(Math.abs(r.y[1]-.1)<1e-12);
 assert.ok(Math.abs(r.y[2]-.18)<1e-12);
 assert.ok(r.peak<=1+1e-12);
});
test("all four shapes respect envelope on signed coefficient samples",()=>{
 for(const a100 of [-95,-80,-1,0,1,80,95])for(const shape of ["step","impulse","alternating","sine"]){
  const r=compute({a100,shape,m100:35,g100:150});
  assert.ok(r.y.every(v=>Math.abs(v)<=r.bound+1e-12));
  assert.ok(r.output.every(v=>Math.abs(v)<=r.scaled+1e-12));
 }
});
test("sufficient bound is exact in integer hundredths, not floating point",()=>{
 assert.equal(compute({a100:80,m100:10,g100:200}).safe,true);
 assert.equal(compute({a100:80,m100:10,g100:201}).safe,false);
 assert.equal(compute({a100:-80,m100:10,g100:200}).safe,true);
 assert.equal(compute({a100:95,m100:0,g100:400}).safe,true);
 assert.throws(()=>compute({a100:100}),RangeError);
});
