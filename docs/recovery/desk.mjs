// SPDX-License-Identifier: 0BSD
import {model, ratio, amplitude, squared} from "./model.mjs";
const el = id => document.getElementById(id);
const set = (id,str) => {el(id).textContent=str;};
const count = () => Number(el("budget").value);
let m, mask=[];
function draw() {
  const b=count(), now=m.report(b,mask), best=m.report(b);
  set("budgetText",b+" of "+m.rows.length);
  set("actual",now.risk);
  set("best",best.risk);
  for (const id of ["actual","best"]) el(id).classList.toggle("long",el(id).textContent.length>5);
  set("message", now.optimal ? "This mask reaches the optimal worst-case loss." :
    "Changing the mask can reduce the loss by "+ratio(now.sum-best.sum,m.denominator)+".");
  set("chosen",mask.length+" of "+b+" reads used");
  const max=m.rows[m.order[0]].saving;
  const chart=el("bars");
  chart.replaceChildren();
  for (const {k,A,E,saving} of m.rows) {
    const btn=document.createElement("button");
    const active=mask.includes(k);
    btn.type="button";
    btn.className="line";
    btn.setAttribute("aria-pressed",String(active));
    btn.disabled=!b;
    btn.setAttribute("aria-label","Bin "+k+", cap "+amplitude(A)+", error "+amplitude(E)+
      ", saving "+squared(saving)+", residual "+ amplitude(now.radius[k]));
    const cell = x => {
      const t=document.createElement("span");
      t.textContent=x;
      btn.append(t);
      return t;
    };
    cell((active?"✓ ":"")+k);
    cell(amplitude(A));
    cell(amplitude(E));
    const v=cell(squared(saving));
    v.className="value";
    const bar=document.createElement("i");
    bar.className="fill";
    bar.style.width=(max?Number(saving*10000n/max)/100:0)+"%";
    v.append(bar);
    cell(amplitude(now.radius[k]));
    btn.onclick=()=>{
      if(active)mask=mask.filter(i=>i!==k);
      else mask=[...mask,k].slice(-b);
      draw();
      chart.children[k].focus({preventScroll:true});
    };
    chart.append(btn);
  }
  set("cutoff",b ? "The optimal cutoff is "+best.cutoff+
    ". Choose the highest savings first. Ties are interchangeable." : "No reads. Every residual equals its amplitude cap.");
  set("plus",now.radius.map(amplitude).join(", "));
  set("minus",now.radius.map(r=>amplitude(-r)).join(", "));
}
function pick(order){
  mask=order.slice(0,count());
  draw();
}
function load(b=count()){
  set("error","");
  try{
    m=model(el("amp").value,el("err").value);
    el("budget").max=m.rows.length;
    el("budget").value=Math.min(b,m.rows.length);
    pick(m.order);
  }catch(error){
    m=null;
    set("error",error.message);
    for(const id of ["budgetText","actual","best","message","bars","chosen","plus","minus","cutoff"])set(id,"");
  }
  for(const id of ["budget","optimal","largest","clear"])el(id).disabled=!m;
}
for(const id of ["amp","err"])el(id).oninput=()=>load();
el("budget").oninput=el("optimal").onclick=()=>pick(m.order);
el("largest").onclick=()=>pick(m.largest);
el("clear").onclick=()=>pick([]);
for(const [id,a,e,b] of [
  ["three","5, 4, 1","5, 1, 0.5",1],
  ["field","9, 7, 5, 8, 2, 4, 3, 6","9, 5, 1, 7, 1, 0, 0, 4",3],
  ["equal","5, 4, 4, 4, 3","4, 1, 1, 1, 0",2]
]) el(id).onclick=()=>{el("amp").value=a;el("err").value=e;load(b);};
el("n").oninput=()=>{
  const n=Number(el("n").value);
  set("nt",n);set("fixed",n);
  el("adapt").style.width=(200/n)+"%";
  set("explain","With 1 to "+(n-1)+" fixed reads, the best guaranteed loss is 1/"+(n+1)+
    ". Reading all "+n+" payloads also reveals the header.");
};
el("n").oninput();
load();
