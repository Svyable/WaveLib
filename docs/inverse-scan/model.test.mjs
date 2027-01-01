// SPDX-License-Identifier: 0BSD
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {calculate,presets,parse,fmt} from './model.mjs';
test('exact sharp bound and reconstruction',()=>{
 const r=calculate(presets.sharp);assert.deepEqual(r.q,['2','1']);assert.equal(r.margin,'4');assert.equal(r.c,'2');assert.equal(r.lowerBound,'2');assert.equal(r.witnesses[0].regionTotal,'2');assert.ok(r.witnesses[0].compatible);assert.deepEqual(calculate(r.inputs),r);
});
test('identical columns and strict extra probe',()=>{
 const r=calculate(presets.ambiguity);assert.equal(r.result,'inconclusive');assert.ok(r.witnesses.every(x=>x.compatible));assert.notEqual(r.witnesses[0].regionTotal,r.witnesses[1].regionTotal);assert.ok(r.probe.separates);
 assert.equal(calculate({...presets.ambiguity,probe:{a:['1','0'],eps:'1/2'}}).probe.separates,false);
 const s=calculate(presets.separated);assert.equal(s.lowerBound,'3/4');assert.equal(s.witnesses[1].compatible,false);
});
test('zero cap contradiction, empty region, signed weights',()=>{
 assert.equal(calculate(presets.contradiction).result,'no-admissible-model');
 assert.equal(calculate({...presets.sharp,R:[]}).result,'inconclusive');
 const r=calculate({classification:'illustrative',A:[['-2','1']],w:['-1'],y:['-4'],eps:['0'],U:['4','1'],R:[0],witnesses:[['2','0']]});
 assert.deepEqual(r.q,['2','-1']);assert.equal(r.outside,'0');assert.equal(r.lowerBound,'2');
});
test('strict rational parser and fail-closed input',()=>{
 assert.equal(fmt(parse('-0.125')),'-1/8');
 for(const s of [1,'1e3',' 1','NaN','1/0','1/-2','1.' ,''])assert.throws(()=>parse(s));
 const p=presets.sharp;
 for(const change of [{U:['-1','3']},{eps:['-1']},{A:[['1'],['2','3']]},{R:[0,0]},{R:[2]},{w:[]},{y:[8]},{classification:'verified'},{R:['0']}])assert.throws(()=>calculate({...p,...change}));
});
test('deterministic integer controls over compatible synthetic observations',()=>{
 let n=0;
 for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let w=-2;w<=2;w++)for(let u=0;u<=3;u++)for(let v=0;v<=3;v++)for(let e=-1;e<=1;e++){
  const p={classification:'illustrative',A:[[String(a),String(b)]],y:[String(a*u+b*v+e)],eps:['1'],U:['3','3'],R:[0],w:[String(w)],witnesses:[[String(u),String(v)]]};
  const r=calculate(p);assert.ok(r.witnesses[0].compatible);assert.notEqual(r.result,'no-admissible-model');
  if(r.lowerBound){const [x,y='1']=r.lowerBound.split('/');assert.ok(BigInt(x)<=BigInt(u)*BigInt(y))}
  n++;
 }assert.equal(n,6000);
});