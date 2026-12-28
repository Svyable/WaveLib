// SPDX-License-Identifier: 0BSD
// Floating-point visual model; not the Lean proof.
// Taps, bound and gain use integer hundredths, so the safety predicate compares integers.
export const DEFAULTS={taps100:[100,-100],b100:50,g100:100,fs:48000,shape:"sign-aligned",samples:128};

export function tapBudgetHundredths(taps100){
  return taps100.reduce((s,h)=>s+Math.abs(h),0);
}
export function dcGainHundredths(taps100){
  return taps100.reduce((s,h)=>s+h,0);
}
export function certified({taps100=DEFAULTS.taps100,b100=DEFAULTS.b100,g100=DEFAULTS.g100}={}){
  return g100*tapBudgetHundredths(taps100)*b100<=1_000_000;
}
function sign(v){return v>0?1:v<0?-1:0}
function sampleInput(shape,B,n,taps,samples){
  if(shape==="step")return B;
  if(shape==="impulse")return n===0?B:0;
  if(shape==="alternating")return n%2===0?B:-B;
  if(shape==="sine")return B*Math.sin(2*Math.PI*n/24);
  if(shape==="sign-aligned"){
    const target=samples-1;
    if(n>target)return 0;
    const i=target-n;
    if(i>=taps.length)return 0;
    return B*sign(taps[i]);
  }
  throw new RangeError("unknown input shape");
}
export function compute({taps100=DEFAULTS.taps100,b100=DEFAULTS.b100,g100=DEFAULTS.g100,fs=DEFAULTS.fs,shape=DEFAULTS.shape,samples=DEFAULTS.samples}={}){
  if(!Array.isArray(taps100)||taps100.length>8||!taps100.every(h=>Number.isInteger(h)&&Math.abs(h)<=200))
    throw new RangeError("invalid tap list");
  if(![b100,g100,fs,samples].every(Number.isInteger)||b100<0||b100>100||g100<0||fs<1||samples<2)
    throw new RangeError("invalid sample model");
  const taps=taps100.map(h=>h/100), B=b100/100, gain=g100/100;
  const budget=tapBudgetHundredths(taps100)/100;
  const dc=dcGainHundredths(taps100)/100;
  const bound=budget*B;
  const scaled=gain*bound;
  const K=taps.length;
  const startup=K===0?0:K-1;
  const latencyMs=K===0?0:((K-1)/fs)*1000;
  const x=Array.from({length:samples},(_,n)=>sampleInput(shape,B,n,taps,samples));
  const y=Array.from({length:samples},(_,n)=>{
    let acc=0;
    for(let i=0;i<K;i++) acc+=taps[i]*(i<=n?x[n-i]:0);
    return acc;
  });
  const output=y.map(v=>gain*v);
  return {x,y,output,taps,B,gain,budget,dc,bound,scaled,safe:certified({taps100,b100,g100}),
    peak:Math.max(0,...output.map(Math.abs)),startup,latencyMs,K,fs,samples};
}
