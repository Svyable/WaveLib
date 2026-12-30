// SPDX-License-Identifier: 0BSD
import assert from "node:assert/strict";
import {test} from "node:test";
import {amplitude, model, squared} from "./model.mjs";

test("Three bins, ties, silent data, tiny gaps and rejected inputs", () => {
  const m = model("5, 4, 1","5, 1, 0.5");
  assert.deepEqual(m.order, [1,2,0]);
  assert.equal(m.report(1).risk,"9");
  assert.equal(m.report(1,[0]).risk,"14");
  assert.equal(m.report(1,[2]).risk,"55/4");
  assert.deepEqual(m.report(1).radius.map(amplitude),["5","1","1"]);
  assert.deepEqual(m.rows.map(r=>squared(r.saving)),["0","15","3/4"]);
  assert.equal(model("1,1","0 0").report(1,[1]).optimal,true);
  assert.equal(model("0","0").report(1,[]).optimal,true);
  assert.equal(model("9999999.999999,9999999.999999",".000002 .000001").order[0],1);
  for (const a of ["","-1","1,,2","NaN","1e4","1/2",".1234567",Array(129).fill(2).join(",")])
    assert.throws(()=>model(a,a));
  assert.throws(()=>model("1","1,2"));
  for (const [b,s] of [[0,[1]],[2,[2,2]],[3,[3]],[-1,[]],[1.5,[]],[1,[-1]]])
    assert.throws(()=>m.report(b,s));
});

test("Exhaustive comparison with direct per-mask losses and all smaller budgets", () => {
  const choices = [[0,0],[1,0],[1,2],[2,1],[3,2],[4,0]];
  let arrays = 0, comparisons = 0;
  function check(a,e){
    const n = a.length;
    if(n){
      arrays++;
      const m = model(a.join(" "),e.join(" "));
      const masks = Array.from({length:2**n},(_,bits)=>{
        const indices = [];
        let energy=0;
        for(let i=0;i<n;i++){
          const read = Boolean(bits & (1<<i));
          if(read)indices.push(i);
          energy += (read && e[i]<a[i]?e[i]:a[i])**2;
        }
        return {indices,energy};
      });
      for(let b=0;b<=n;b++){
        const allowed = masks.filter(x=>x.indices.length<=b);
        const optimum = Math.min(...allowed.map(x=>x.energy));
        assert.equal(m.report(b).sum,BigInt(optimum)*1000000000000n);
        for(const q of allowed){
          const c=m.report(b,q.indices);
          assert.equal(c.sum,BigInt(q.energy)*1000000000000n);
          assert.equal(c.optimal,q.energy===optimum);
          comparisons++;
        }
      }
    }
    if(n<5)for(const [A,E] of choices)check([...a,A],[...e,E]);
  }
  check([],[]);
  assert.equal(arrays,9330);
  console.log({arrays,comparisons});
});

test("Independent direct inverse DFT of both all-zero-reply witnesses", () => {
  const a=[5,4,1], e=[5,1,.5], n=a.length;
  for (const k of [0,1,2]) {
    const r=a.map((x,j)=>j===k?Math.min(x,e[j]):x);
    const risk = [14,9,55/4][k];
    const losses = [];
    let excess = 0;
    for(const sign of [-1,1]){
      let energy=0, loss=0;
      for(let t=0;t<n;t++){
        let re=0, im=0;
        for(let j=0;j<n;j++){
          const theta=2*Math.PI*j*t/n;
          re+=sign*r[j]*Math.cos(theta)/n;
          im+=sign*r[j]*Math.sin(theta)/n;
        }
        const u=t-1,v=t/2;
        energy+=re*re+im*im;
        loss+=(re-u)**2+(im-v)**2;
        if(sign===1)excess+=u*u+v*v;
      }
      assert.ok(Math.abs(energy-risk)<1e-10);
      losses.push(loss);
    }
    assert.ok(Math.abs((losses[0]+losses[1])/2-risk-excess)<1e-10);
  }
});

test("Addressed spectra defeat every fixed subset below the stated threshold",()=>{
  let masks=0;
  for(let n=1;n<=10;n++){
    // Both real unit payloads are admissible among complex unit payloads.
    const signals=[];
    for(let i=0;i<n;i++) for(const sign of [-1,1]){
      const spectrum=Array(n+1).fill(0);
      spectrum[0]=i;
      spectrum[i+1]=sign;
      signals.push(spectrum);
      const k=spectrum[0]+1;
      const recovered=Array(n+1).fill(0);
      recovered[0]=k-1;
      recovered[k]=spectrum[k];
      assert.deepEqual(recovered,spectrum);
    }
    for(let mask=0;mask<2**(n+1);mask++){
      const replies=new Set(signals.map(x=>x.filter((_,j)=>mask&(1<<j)).join(",")));
      assert.equal(replies.size===signals.length,(mask>>1)===(1<<n)-1);
      masks++;
    }
  }
  assert.equal(masks,4092);
});

test("Unknown baseline, exact gain penalty, hidden gains and pilot saturation",()=>{
  const traces=n=>n===0?[[]]:traces(n-1).flatMap(x=>[-1,0,1].map(v=>x.concat(v)));
  const sum=x=>x.reduce((s,t)=>s+t,0);
  const inner=(x,y)=>sum(x.map((a,i)=>a*y[i]));
  const energy=x=>inner(x,x);
  const center=x=>x.map(t=>x.length*t-sum(x)); // n times the centered trace
  let checks=0;
  for(let n=1;n<=4;n++)for(const y of traces(n)){
    const v=center(y), w=energy(v);
    assert.equal(w===0,y.every(t=>t===y[0]));
    assert.equal(w===n**3,sum(y)===0&&y.every(t=>Math.abs(t)===1));
    for(const g of [-2,-1,0,1,2]){
      const e=v.map(t=>-g*t);
      assert.equal(energy(e),g*g*w);
      assert.ok(y.every((t,i)=>g*n*t-g*sum(y)+e[i]===0));
    }
    for(const x of traces(n)){
      const u=center(x), p=inner(u,v);
      for(const g of [-1,0,1]) for(const b of [-1,0,1]){
        const err=x.map((a,i)=>a-g*y[i]-b);
        // Clear the n² and template-energy denominators before comparing.
        const lhs=n*n*w*energy(err);
        const rhs=w*energy(u)-p*p+(w*g-p)**2+n*w*sum(err)**2;
        assert.equal(lhs,rhs);
        checks++;
      }
    }
  }
  assert.equal(checks,66420);
});
