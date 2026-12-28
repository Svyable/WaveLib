// SPDX-License-Identifier: 0BSD
import {compute} from "./model.mjs";
const el=id=>document.getElementById(id);
const controls=["a","amplitude","gain","shape"];
const SVG="http://www.w3.org/2000/svg";
function node(tag,attrs,text) {
  const n=document.createElementNS(SVG,tag);
  for(const [k,v] of Object.entries(attrs))n.setAttribute(k,v);
  if(text!==undefined)n.textContent=text;
  return n;
}
function update(){
  const a100=Number(el("a").value),m100=Number(el("amplitude").value),g100=Number(el("gain").value);
  el("a-value").value=(a100/100).toFixed(2);el("m-value").value=(m100/100).toFixed(2);el("g-value").value=(g100/100).toFixed(2);
  const r=compute({a100,m100,g100,shape:el("shape").value});
  const p={l:72,r:775,t:22,b:302};
  const span=Math.max(1.15,r.scaled*1.08,m100/100*1.08);
  const sx=n=>p.l+n/(r.x.length-1)*(p.r-p.l);
  const sy=v=>(p.t+p.b)/2-v/span*(p.b-p.t)/2;
  el("grid").replaceChildren();el("labels").replaceChildren();
  for(const v of [-span,-span/2,0,span/2,span]){
    el("grid").append(node("line",{x1:p.l,y1:sy(v),x2:p.r,y2:sy(v),class:v===0?"axis":"gridline"}));
    el("labels").append(node("text",{x:p.l-8,y:sy(v)+4,"text-anchor":"end",class:"svg-label"},v.toFixed(2)));
  }
  for(const n of [0,32,64,96,127]){
    el("grid").append(node("line",{x1:sx(n),y1:p.t,x2:sx(n),y2:p.b,class:"gridline"}));
    el("labels").append(node("text",{x:sx(n),y:p.b+22,"text-anchor":"middle",class:"svg-label"},String(n)));
  }
  const path=data=>data.map((v,n)=>(n?"L":"M")+sx(n).toFixed(2)+","+sy(v).toFixed(2)).join(" ");
  const horizontal=v=>`M${p.l},${sy(v)}L${p.r},${sy(v)}`;
  el("input").setAttribute("d",path(r.x));el("output").setAttribute("d",path(r.output));
  el("envelope").setAttribute("d",horizontal(r.scaled)+horizontal(-r.scaled));el("clipping").setAttribute("d",horizontal(1)+horizontal(-1));
  el("bound").textContent=r.bound.toFixed(3);el("scaled").textContent=r.scaled.toFixed(3);el("peak").textContent=r.peak.toFixed(3);
  el("status").textContent=r.safe?"Within bound":"Not certified";
  el("status-box").className=r.safe?"good":"caution";
  el("plot-note").textContent=r.safe?"128 samples · exact rational slider values satisfy gM ≤ 1−|a| · plotted samples approximate":"128 samples · current gain exceeds the sufficient bound; this is not proof of clipping";
}
controls.forEach(id=>el(id).addEventListener("input",update));
el("reset").addEventListener("click",()=>{el("a").value=80;el("amplitude").value=10;el("gain").value=200;el("shape").value="step";update()});
update();
