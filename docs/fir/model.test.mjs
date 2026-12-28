// SPDX-License-Identifier: 0BSD
import test from "node:test";
import assert from "node:assert/strict";
import {compute,certified,DEFAULTS} from "./model.mjs";

test("default high-pass values, bound and startup gap",()=>{
  const r=compute();
  assert.deepEqual(DEFAULTS.taps100,[100,-100]);
  assert.equal(DEFAULTS.b100,50);
  assert.equal(DEFAULTS.g100,100);
  assert.ok(Math.abs(r.budget-2)<1e-12);
  assert.ok(Math.abs(r.dc-0)<1e-12);
  assert.ok(Math.abs(r.bound-1)<1e-12);
  assert.ok(Math.abs(r.scaled-1)<1e-12);
  assert.equal(r.safe,true);
  assert.equal(r.startup,1);
  assert.ok(Math.abs(r.y[0])<=0.5+1e-12);
  assert.ok(Math.abs(r.y[0])<r.bound-1e-12);
  assert.ok(Math.abs(r.output[r.samples-1]-1)<1e-12);
});

test("empty taps produce the zero filter",()=>{
  const r=compute({taps100:[],b100:100,g100:400,shape:"step"});
  assert.equal(r.K,0);
  assert.equal(r.budget,0);
  assert.equal(r.bound,0);
  assert.equal(r.scaled,0);
  assert.equal(r.safe,true);
  assert.ok(r.y.every(v=>v===0));
  assert.equal(r.latencyMs,0);
});

test("B = 0 forces every output sample to zero",()=>{
  const r=compute({taps100:[100,-100],b100:0,g100:400,shape:"alternating"});
  assert.equal(r.B,0);
  assert.equal(r.bound,0);
  assert.ok(r.x.every(v=>v===0));
  assert.ok(r.y.every(v=>v===0));
  assert.equal(r.safe,true);
});

test("startup gap at n = 0: high-pass peak stays ≤ B while the envelope is 2B",()=>{
  for(const shape of ["sign-aligned","step","impulse","alternating","sine"]){
    const r=compute({shape,b100:50,g100:100});
    assert.ok(Math.abs(r.y[0])<=0.5+1e-12);
    assert.ok(0.5<r.bound);
  }
});

test("DC-gain trap: high-pass DC gain is 0 yet alternating input reaches the tap budget",()=>{
  const r=compute({shape:"alternating",b100:50,g100:100});
  assert.ok(Math.abs(r.dc)<1e-12);
  assert.ok(Math.abs(Math.abs(r.y[1])-1)<1e-12);
  assert.ok(Math.abs(r.bound-1)<1e-12);
});

test("exact integer boundary comparison, not floating point",()=>{
  assert.equal(certified({taps100:[100,-100],b100:50,g100:100}),true);
  assert.equal(certified({taps100:[100,-100],b100:50,g100:101}),false);
  assert.equal(certified({taps100:[100,-100],b100:51,g100:100}),false);
  assert.equal(certified({taps100:[],b100:100,g100:400}),true);
  assert.equal(certified({taps100:[200],b100:50,g100:100}),true);
  assert.equal(certified({taps100:[200],b100:50,g100:101}),false);
  assert.throws(()=>compute({taps100:[201]}),RangeError);
  assert.throws(()=>compute({b100:101}),RangeError);
});
