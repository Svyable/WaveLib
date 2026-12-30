// SPDX-License-Identifier: 0BSD
import {readCatalogQuery,catalogQueryURL} from "./catalog-query.mjs";
const e=id=>document.getElementById(id);
const make=(tag,txt,cls)=>{const el=document.createElement(tag);if(txt!==undefined)el.textContent=txt;if(cls)el.className=cls;return el};
const addLink=(parent,label,url)=>{if(!url||!url.startsWith("https://"))return;const a=make("a",label);a.href=url;parent.append(a)};
const badges={"named-audit":"Theorem audit · pinned","definition-audit":"Definition audit · pinned","module-replay":"Module replay · pinned","source-only":"Source only"};
async function start(){
 const search=e("catalog-search");
 search.value=readCatalogQuery(location.href).q;
 try{
  const response=await fetch("catalog.json",{cache:"no-store"});
  if(!response.ok)throw Error("inventory not deployed");
  const c=await response.json();
  const rows=c.declarations;
  e("catalog-discovered").textContent=String(c.counts.discovered);
  e("catalog-receipts").textContent=String(c.counts.withReceipt);
  e("catalog-audits").textContent=String(c.counts.namedAudits);
  const families=[...new Set(rows.map(r=>r.family))].sort();
  for(const family of families){
    const o=make("option",family);o.value=family;e("catalog-family").append(o);
  }
  function render(){
    const q=e("catalog-search").value.trim().toLowerCase();
    const family=e("catalog-family").value,status=e("catalog-status").value;
    const hit=rows.filter(r=>!family||r.family===family).filter(r=>!status||r.status===status)
      .filter(r=>[r.name,r.title,r.statement,r.summary,r.family,r.kind].join(" ").toLowerCase().includes(q));
    e("catalog-grid").replaceChildren();
    e("catalog-info").textContent=`${hit.length} of ${rows.length} declarations · source inventory ${c.inventoryHead.slice(0,8)}`;
    if(!hit.length)e("catalog-grid").append(make("p","No declarations match these filters. Try a different term."));
    for(const r of hit){
      const card=make("article",undefined,"theorem-card");
      const flags=make("div",undefined,"card-flags");
      flags.append(make("span",r.family,"family"),make("span",badges[r.status]??"Source only","badge "+r.status));
      card.append(flags,make("h3",r.title),make("code",r.name,"declaration"));
      if(r.statement)card.append(make("p",r.statement,"statement"));
      if(r.summary)card.append(make("p",r.summary));
      const detail=make("details",undefined,"evidence");
      detail.append(make("summary","Evidence & source"));
      const body=make("div",undefined,"evidence-body");
      if(r.evidence){
        const v=r.evidence;
        body.append(make("p",`Pinned checked commit ${v.proofCommit.slice(0,12)}. Source bytes and recorded dependency pins match the inventory. `+
          (v.namedAudit?((r.kind!=="theorem"&&r.kind!=="lemma")?"Audited definition, not an open-task proof. ":"Named theorem audit. ")+(v.audit.axiomsByName?.[r.name]?"Axiom dependencies: "+(v.audit.axiomsByName[r.name].join(", ")||"none"):"Checked allowed axiom set: "+v.audit.allowed.join(", "))+".":"The containing module was replayed; no individual named audit recorded.")));
        if(v.sourceEquivalentHead)body.append(make("p",`Checked merge and source head ${v.sourceEquivalentHead.slice(0,12)} have identical source/dependency blobs.`));
        addLink(body,"Pinned Lean ↗",v.sourceUrl+"#L"+r.line);
        addLink(body,"Build, audit & replay receipt ↗",v.build.run);
      }else{
        body.append(make("p",r.staleReceipt?"A prior receipt exists, but current source or dependency pins have changed. No verified status is inherited.":"Discovered from source; no pinned proof receipt yet."));
        if(r.staleReceipt)addLink(body,"Historical receipt ↗",r.staleReceipt.run);
      }
      addLink(body,"Current source ↗",r.currentUrl);
      detail.append(body);card.append(detail);e("catalog-grid").append(card);
    }
  }
  const statuses=Object.keys(badges);
  function restore(){
   const state=readCatalogQuery(location.href,{families,statuses});
   search.value=state.q;e("catalog-family").value=state.family;e("catalog-status").value=state.status;
   render();
  }
  function edit(){
   const next=catalogQueryURL(location.href,{q:search.value,family:e("catalog-family").value,status:e("catalog-status").value});
   if(next.href!==location.href)history.replaceState(history.state,"",next);
   render();
  }
  for(const id of ["catalog-search","catalog-family","catalog-status"])e(id).addEventListener("input",edit);
  window.addEventListener("popstate",restore);
  restore();
 }catch(err){
   e("catalog-info").textContent="Generated inventory not deployed yet. The mathematical proof source and verification receipt above remain available.";
 }
}
start();
