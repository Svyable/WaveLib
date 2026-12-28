// SPDX-License-Identifier: 0BSD
import {compute,DEFAULTS} from "./model.mjs";
const el=id=>document.getElementById(id);
const SVG="http://www.w3.org/2000/svg";
const PRESETS={
  highpass:[100,-100],
  average:[25,25,25,25],
  echo:[100,0,0,50],
  empty:[]
};
let taps100=DEFAULTS.taps100.slice();
function node(tag,attrs,text){
  const n=document.createElementNS(SVG,tag);
  for(const [k,v] of Object.entries(attrs))n.setAttribute(k,v);
  if(text!==undefined)n.textContent=text;
  return n;
}
function renderTaps(){
  const box=el("taps");
  box.replaceChildren();
  taps100.forEach((h,i)=>{
    const lab=document.createElement("label");
    lab.htmlFor="tap"+i;
    lab.append("Tap h["+i+"] ");
    const out=document.createElement("output");
    out.id="tap"+i+"-value";
    out.htmlFor="tap"+i;
    out.value=(h/100).toFixed(2);
    lab.append(out);
    const inp=document.createElement("input");
    inp.id="tap"+i;inp.type="range";inp.min="-200";inp.max="200";inp.step="1";inp.value=String(h);
    inp.addEventListener("input",()=>{taps100[i]=Number(inp.value);update()});
    box.append(lab,inp);
  });
  el("tap-count").textContent=String(taps100.length);
}
function update(){
  const b100=Number(el("bound-b").value),g100=Number(el("gain").value),fs=Number(el("fs").value);
  el("b-value").value=(b100/100).toFixed(2);
  el("g-value").value=(g100/100).toFixed(2);
  el("fs-value").value=String(fs);
  taps100.forEach((h,i)=>{const o=el("tap"+i+"-value");if(o)o.value=(h/100).toFixed(2)});
  const r=compute({taps100,b100,g100,fs,shape:el("shape").value});
  const p={l:72,r:775,t:22,b:302};
  const span=Math.max(1.15,r.scaled*1.08,r.B*1.08,Math.abs(r.peak)*1.08);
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
  if(r.K>0){
    el("grid").append(node("line",{x1:sx(r.startup),y1:p.t,x2:sx(r.startup),y2:p.b,class:"startupline"}));
    el("labels").append(node("text",{x:sx(r.startup)+4,y:p.t+12,class:"svg-label"},"n=K−1"));
  }
  const path=data=>data.map((v,n)=>(n?"L":"M")+sx(n).toFixed(2)+","+sy(v).toFixed(2)).join(" ");
  const horizontal=v=>`M${p.l},${sy(v)}L${p.r},${sy(v)}`;
  el("input").setAttribute("d",path(r.x));el("output").setAttribute("d",path(r.output));
  el("envelope").setAttribute("d",horizontal(r.scaled)+horizontal(-r.scaled));
  el("clipping").setAttribute("d",horizontal(1)+horizontal(-1));
  el("budget").textContent=r.budget.toFixed(3);
  el("dc").textContent=r.dc.toFixed(3);
  el("peak-bound").textContent=r.bound.toFixed(3);
  el("scaled").textContent=r.scaled.toFixed(3);
  el("peak").textContent=r.peak.toFixed(3);
  el("latency").textContent=r.latencyMs.toFixed(3)+" ms";
  el("status").textContent=r.safe?"Within bound":"Not certified";
  el("status-box").className=r.safe?"good":"caution";
  el("plot-note").textContent=r.safe
    ?"128 samples · exact integer-hundredth taps satisfy g·Σ|hᵢ|·B ≤ 1 · plotted samples approximate"
    :"128 samples · current gain exceeds the sufficient bound; this is not proof of clipping";
}
function applyPreset(name){
  taps100=(PRESETS[name]||DEFAULTS.taps100).slice();
  renderTaps();update();
}
el("preset").addEventListener("change",()=>applyPreset(el("preset").value));
el("add-tap").addEventListener("click",()=>{if(taps100.length<8){taps100.push(0);renderTaps();update()}});
el("remove-tap").addEventListener("click",()=>{if(taps100.length>0){taps100.pop();renderTaps();update()}});
["bound-b","gain","fs","shape"].forEach(id=>el(id).addEventListener("input",update));
el("reset").addEventListener("click",()=>{
  taps100=DEFAULTS.taps100.slice();
  el("bound-b").value=DEFAULTS.b100;el("gain").value=DEFAULTS.g100;el("fs").value=DEFAULTS.fs;
  el("shape").value=DEFAULTS.shape;el("preset").value="highpass";
  renderTaps();update();
});
renderTaps();update();
