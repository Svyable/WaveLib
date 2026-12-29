// SPDX-License-Identifier: 0BSD
// Independent integer-grid regression, not a Lean substitute.
const counts={cases:0,lagVectors:0,prefixVectors:0,extensions:0,twoTapCases:0,startupCases:0,clockComparisons:0,centeredChecks:0,unrestrictedWitnessReversals:0};
function enumSeq(m,B,S,fn){
  const x=[];
  function rec(){if(x.length===m){fn(x.slice());return;}for(let v=-B;v<=B;v++)if(!x.length||Math.abs(v-x.at(-1))<=S){x.push(v);rec();x.pop();}}
  rec();
}
function tap(h,x,n){return h.reduce((s,w,i)=>s+w*(n>=i?x[n-i]:0),0);}
function rad(B,S,d,n){return d<=n?Math.min(2*B,d*S):B;}
for(let n=0;n<=4;n++)for(let K=0;K<=6;K++)for(let B=0;B<=2;B++)for(let S=0;S<=3;S++){
  const m=Math.min(K,n+1),pats=Array.from({length:5},(_,t)=>Array.from({length:K},(_,i)=>((i*7+t*3+i*t*t)%7)-3));
  const a=pats.map(()=>-Infinity),b=pats.map(()=>-Infinity);
  enumSeq(m,B,S,y=>{
    counts.lagVectors++;
    const x=Array.from({length:n+4},(_,k)=>m?y[Math.min(m-1,Math.max(0,n-k))]:0);
    if(x.some(v=>Math.abs(v)>B)||x.slice(1).some((v,k)=>Math.abs(v-x[k])>S))throw Error("extension");
    counts.extensions++;
    for(let t=0;t<pats.length;t++){
      const v=pats[t].reduce((s,h,i)=>s+(i<m?h*y[i]:0),0);
      if(tap(pats[t],x,n)!==v)throw Error("realization");
      a[t]=Math.max(a[t],v);
    }
  });
  const dmax=Array.from({length:7},()=>0);
  enumSeq(n+1,B,S,x=>{
    counts.prefixVectors++;
    for(let t=0;t<pats.length;t++){
      const h=pats[t],v=tap(h,x,n);
      b[t]=Math.max(b[t],Math.abs(v));
      const cb=Math.abs(h.reduce((s,c)=>s+c,0))*B+h.reduce((s,c,i)=>s+Math.abs(c)*rad(B,S,i,n),0);
      if(Math.abs(v)>cb)throw Error("centered");
      counts.centeredChecks++;
    }
    for(let d=0;d<7;d++)dmax[d]=Math.max(dmax[d],Math.abs(x[n]-(d<=n?x[n-d]:0)));
  });
  for(let t=0;t<pats.length;t++){counts.cases++;if(a[t]!==b[t])throw Error("LP equality");}
  if(K===0)for(let d=0;d<7;d++){
    counts.twoTapCases++;if(d>n)counts.startupCases++;
    if(dmax[d]!==rad(B,S,d,n))throw Error("two tap");
    if(d<=n&&d>0&&rad(B,S,d,n)<2*B)counts.unrestrictedWitnessReversals++;
  }
}
for(let n=1;n<=5;n++)for(let B=0;B<=2;B++)for(let S=0;S<=2;S++)enumSeq(n+1,B,S,x=>{
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let a=0;a<=4;a++)for(let b=0;b<=4;b++){
    const y=(4-a)*x[i]+a*x[i+1],z=(4-b)*x[j]+b*x[j+1];
    if(Math.abs(y-z)>S*Math.abs(4*(i-j)+a-b))throw Error("clock");
    counts.clockComparisons++;
  }
});
console.log(JSON.stringify(counts));
