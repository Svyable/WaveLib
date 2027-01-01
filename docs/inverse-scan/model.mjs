// SPDX-License-Identifier: 0BSD
const absInt = n => n < 0n ? -n : n;
function gcd(a,b){a=absInt(a);b=absInt(b);while(b){[a,b]=[b,a%b]}return a}
function rat(n,d=1n){if(!d)throw Error('Zero denominator');if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g]}
export function parse(s){
 if(typeof s!=='string'||s.length>64||!/^[-+]?(?:[0-9]+(?:\.[0-9]+)?|[0-9]+\/[0-9]+)$/.test(s))throw Error('Use quoted integers, finite decimals or fractions (max 64 characters).');
 if(s.includes('/')){const [n,d]=s.split('/');return rat(BigInt(n),BigInt(d))}
 const sign=s.startsWith('-')?-1n:1n;const [a,b='']=s.replace(/^[-+]/,'').split('.');
 return rat(sign*BigInt(a+b),10n**BigInt(b.length));
}
const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]);
const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],z=rat(0n),max=(a,b)=>cmp(a,b)>=0n?a:b,abs=a=>[absInt(a[0]),a[1]];
const sum=a=>a.reduce(add,z),dot=(a,b)=>sum(a.map((v,i)=>mul(v,b[i])));
export const fmt=a=>a[1]===1n?String(a[0]):a.join('/');
const vector=(a,n,label)=>{if(!Array.isArray(a)||a.length!==n)throw Error(label+' must have '+n+' entries.');return a.map(parse)};
const nonnegative=(a,label)=>{if(a.some(v=>cmp(v,z)<0n))throw Error(label+' must be nonnegative.')};
function checkWitness(A,y,eps,U,R,d){
 const residual=y.map((v,i)=>sub(v,dot(A[i],d)));
 const inBox=d.every((v,j)=>cmp(v,z)>=0n&&cmp(v,U[j])<=0n);
 return {d:d.map(fmt),residual:residual.map(fmt),inBox,compatible:inBox&&residual.every((v,i)=>cmp(abs(v),eps[i])<=0n),regionTotal:fmt(sum(R.map(j=>d[j])))};
}
export function calculate(input){
 if(!input||typeof input!=='object'||Array.isArray(input))throw Error('Expected a JSON object.');
 const {A:rawA,y:rawY,eps:rawE,U:rawU,R,w:rawW,witnesses=[],probe=null,classification}=input;
 if(!['illustrative','user-supplied-unverified'].includes(classification))throw Error('Choose the data classification.');
 if(!Array.isArray(rawA)||rawA.length<1||rawA.length>12||!Array.isArray(rawA[0])||rawA[0].length<1||rawA[0].length>12)throw Error('A must be a 1–12 by 1–12 rectangular matrix.');
 const m=rawA.length,n=rawA[0].length,A=rawA.map((a,i)=>vector(a,n,'A row '+i));
 const y=vector(rawY,m,'y'),eps=vector(rawE,m,'eps'),U=vector(rawU,n,'U'),w=vector(rawW,m,'w');
 nonnegative(eps,'eps');nonnegative(U,'U');
 if(!Array.isArray(R)||R.length>n||R.some(j=>!Number.isSafeInteger(j)||j<0||j>=n)||new Set(R).size!==R.length)throw Error('R must contain distinct zero-based column indices.');
 if(!Array.isArray(witnesses)||witnesses.length>2)throw Error('At most two candidate vectors.');
 const ds=witnesses.map((v,i)=>vector(v,n,'candidate '+(i+1))),checks=ds.map(d=>checkWitness(A,y,eps,U,R,d));
 const q=Array.from({length:n},(_,j)=>dot(w,A.map(a=>a[j])));
 const c=R.reduce((a,j)=>max(a,q[j]),z);
 const signal=dot(w,y),noise=dot(w.map(abs),eps),outside=sum(q.map((v,j)=>R.includes(j)?z:mul(max(v,z),U[j])));
 const L=sub(sub(signal,noise),outside);
 const lower=cmp(c,z)>0n&&cmp(L,z)>0n?div(L,c):null;
 const result=cmp(L,z)<=0n?'inconclusive':cmp(c,z)===0n?'no-admissible-model':'conditional-lower-bound';
 let probeCheck=null;
 if(probe!==null){
  if(ds.length!==2||!probe||typeof probe!=='object')throw Error('Added probe requires two candidate vectors.');
  const a=vector(probe.a,n,'probe response'),error=parse(probe.eps);nonnegative([error],'probe eps');
  const u=dot(a,ds[0]),v=dot(a,ds[1]),gap=abs(sub(u,v)),threshold=mul(rat(2n),error);
  probeCheck={a:a.map(fmt),eps:fmt(error),predictions:[fmt(u),fmt(v)],gap:fmt(gap),threshold:fmt(threshold),separates:checks.every(x=>x.compatible)&&cmp(gap,threshold)>0n};
 }
 return {schema:'wavelib-inverse-scan/v1',classification,scope:'Exact finite linear model only; not SAR validation, geometry confirmation, or archaeological evidence.',inputs:{A:A.map(a=>a.map(fmt)),y:y.map(fmt),eps:eps.map(fmt),U:U.map(fmt),R:[...R],w:w.map(fmt),witnesses:ds.map(d=>d.map(fmt)),probe:probeCheck&&{a:probeCheck.a,eps:probeCheck.eps},classification},q:q.map(fmt),c:fmt(c),signal:fmt(signal),noise:fmt(noise),outside:fmt(outside),margin:fmt(L),lowerBound:lower&&fmt(lower),result,witnesses:checks,probe:probeCheck};
}
export const presets={
 ambiguity:{classification:'illustrative',A:[['1','1']],y:['1'],eps:['0'],U:['1','1'],R:[0],w:['1'],witnesses:[['1','0'],['0','1']],probe:{a:['1','0'],eps:'1/4'}},
 separated:{classification:'illustrative',A:[['1','1'],['1','0']],y:['1','1'],eps:['0','1/4'],U:['1','1'],R:[0],w:['0','1'],witnesses:[['1','0'],['0','1']]},
 sharp:{classification:'illustrative',A:[['2','1']],y:['8'],eps:['1'],U:['5','3'],R:[0],w:['1'],witnesses:[['2','3']]},
 contradiction:{classification:'illustrative',A:[['0','1']],y:['3'],eps:['0'],U:['5','2'],R:[0],w:['1'],witnesses:[]}
};
