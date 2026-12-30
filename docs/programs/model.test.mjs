// SPDX-License-Identifier: 0BSD
import test from "node:test";
import assert from "node:assert/strict";
import {design, sparse, haar, decision, feedback} from "./model.mjs";

test("every binary path reconstructs its hidden state", () => {
  for (let k = 1; k <= 10; k++) for (let x = 0; x < 2 ** k; x++) {
    for (const cube of [true, false]) {
      const r = design(k,x,cube);
      assert.equal(r.found,x);
      assert.equal(r.fixed,cube ? k : 2 ** k - 1);
      r.path.forEach(({lo, hi, answer, mid},i) => {
        assert.ok(lo <= x && x < hi);
        assert.equal(answer,cube ? Boolean((x >> (k-i-1)) & 1) : x > mid-1);
      });
    }
  }
});
test("last moment separates the two sparse signals", () => {
  for (let n = 1; n <= 12; n++) for (let s = 0; s <= n; s++) {
    const {x,y,gaps,m} = sparse(n,s);
    assert.ok(x.filter(Boolean).length <= s && y.filter(Boolean).length <= s);
    assert.equal(gaps.length,m);
    assert.ok(gaps.slice(0,-1).every(g => g === 0));
    if (m) assert.ok(Number.isSafeInteger(gaps.at(-1)) && gaps.at(-1) !== 0);
    else assert.deepEqual(x,y);
  }
});
test("Haar mean, threshold ties and worst-case bound", () => {
  const sum = xs => xs.reduce((a,b) => a+b,0);
  for (let n = 1; n <= 5; n++) for (let t = 0; t <= 4; t += 0.25) {
    for (const sat of [true,false]) {
      const {x,y,kept,mse,bound} = haar(n,t,sat);
      assert.equal(sum(x),sum(y));
      assert.ok(mse <= bound);
      if (sat) { assert.equal(mse,bound); assert.equal(kept,0); }
      if (!t) assert.deepEqual(x,y);
    }
  }
});
test("prediction value detects all missed target conflicts", () => {
  for (let m = 0; m < 8; m++) for (let task = 0; task < 3; task++) {
    const {report,target,score,conflict} = decision([1,2,4].map(b => Boolean(b&m)),task);
    const refines = report.every((r,i) => report.every((s,j) => r !== s || target[i] === target[j]));
    assert.equal(score === 4, refines);
    if (!refines) {
      const [i,j] = conflict;
      assert.equal(report[i],report[j]);
      assert.notEqual(target[i],target[j]);
    }
  }
});
test("compiled feedback example uses the old register and respects the ceiling", () => {
  for (let a = -0.875; a <= 0.875; a += 0.125) for (let g = 0; g <= 3; g += 0.125) {
    const {y,peak,safe} = feedback(a,g);
    assert.equal(y[0],0);
    assert.equal(y[1],0.5*g);
    if (safe) assert.ok(peak <= 1);
  }
  assert.ok(feedback(-0.75,2).peak > 1);
});
