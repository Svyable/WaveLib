// SPDX-License-Identifier: 0BSD
// Floating-point visual model; not the Lean proof.
// Sliders use integer hundredths, so the safety predicate compares integers.
export function compute({a100=80,m100=10,g100=200,shape="step",samples=128}={}) {
  if (![a100,m100,g100,samples].every(Number.isInteger) || Math.abs(a100)>=100 ||
      m100<0 || g100<0 || samples<2) throw new RangeError("invalid sample model");
  const a=a100/100, M=m100/100, gain=g100/100;
  const bound=M/(1-Math.abs(a));
  const safe=g100*m100<=100*(100-Math.abs(a100));
  const x=Array.from({length:samples},(_,n)=>{
    if(shape==="step")return M;
    if(shape==="impulse")return n===0?M:0;
    if(shape==="alternating")return n%2===0?M:-M;
    if(shape==="sine")return M*Math.sin(2*Math.PI*n/24);
    throw new RangeError("unknown input shape");
  });
  const y=[0];
  for(let n=0;n<samples-1;n++) y.push(a*y[n]+x[n]);
  const output=y.map(v=>gain*v);
  return {x,y,output,bound,scaled:gain*bound,safe,peak:Math.max(...output.map(Math.abs))};
}
