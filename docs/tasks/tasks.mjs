// SPDX-License-Identifier: 0BSD
// Only a named theorem audit with a matching generator-checked source and closure
// closes a seed challenge. A definition audit, source-only theorem, or stale receipt does not.
export function solutionEvidence(task,inventory){
 const s=task.solution;
 if(!s)return null;
 const row=inventory?.declarations?.find(d=>d.name===s.declaration&&d.module===s.module);
 return (row?.kind==="theorem"||row?.kind==="lemma")&&row.status==="named-audit"&&
  row.evidence?.namedAudit===true&&row.evidence?.build?.conclusion==="success"&&
  Array.isArray(s.auditNames)&&s.auditNames.includes(s.declaration)&&
  s.auditNames.every(n=>row.evidence?.audit?.names?.includes(n))?row:null;
}
export function filterTasks(tasks,{query="",family="",difficulty="",status="",inventory=null}={}){

 const q=query.trim().toLowerCase();
 return tasks.filter(t=>(!family||t.family===family)&&(!difficulty||t.difficulty===difficulty)&&
  (!status||status===(solutionEvidence(t,inventory)?"verified":"open"))&&
  (!q||[t.id,t.title,t.declaration,t.module,t.description,t.statement,t.family,...t.dependencies].join(" ").toLowerCase().includes(q)));
}
// Search links are live discovery shortcuts, not a proof or claim registry.
export function workSearchLinks(task){
 if(!/^W\d{3}$/.test(task?.id??""))return [];
 const base="https://github.com/Svyable/WaveLib/";
 const term='"'+task.id+'"';
 return [
  {label:"Check open PRs ↗",href:base+"pulls?q="+encodeURIComponent("is:pr is:open "+term)},
  {label:"Check open issues ↗",href:base+"issues?q="+encodeURIComponent("is:issue is:open "+term)}
 ];
}
const seedSourcePin="10af31714b537d180633d3f8a5c66c74eb4ac0c5";
export function sourceLink(task, inventory){
 const row=inventory?.declarations?.find(d=>d.name===task.declaration && d.module===task.module);
 const head=inventory?.inventoryHead;
 if(row && typeof head==="string" && /^[a-f0-9]{40}$/.test(head)){
  const path=task.module.replaceAll(".","/")+".lean";
  if(row.source===path && Number.isInteger(row.line)&&row.line>0)
   return "https://github.com/Svyable/WaveLib/blob/"+head+"/"+path+"#L"+row.line;
 }
 const source=task.module.replaceAll(".","/")+".lean";
 return "https://github.com/Svyable/WaveLib/blob/"+seedSourcePin+"/"+source;
}
async function mount(){
 const $=id=>document.getElementById(id), status=$("status"), grid=$("tasks");
 const node=(tag,text,cls)=>{const e=document.createElement(tag);if(text)e.textContent=text;if(cls)e.className=cls;return e;};
 try{
  const response=await fetch("../tasks.json",{cache:"no-store"});
  if(!response.ok)throw Error("Tasks HTTP "+response.status);
  const data=await response.json();
  if(data.schemaVersion!==1||data.library!=="WaveLib"||!Array.isArray(data.tasks))throw Error("Invalid task schema");
  const inv=await fetch("../catalog.json").then(r=>r.ok?r.json():null).catch(()=>null);
  for(const f of [...new Set(data.tasks.map(t=>t.family))]){
   const o=node("option",f);o.value=f;$("family").append(o);
  }
  const render=()=>{
   const selected=filterTasks(data.tasks,{query:$("search").value,family:$("family").value,difficulty:$("difficulty").value,status:$("proof-status").value,inventory:inv});
   grid.replaceChildren();
   for(const t of selected){
    const a=node("article",null,"task");a.id=t.id;
    const resolved=solutionEvidence(t,inv);
    const meta=node("div",null,"meta");meta.append(node("strong",t.id),node("span",t.family),node("span",t.difficulty,"tag"),node("span",resolved?"verified":"open","tag"));a.append(meta,node("h3",t.title),node("code",t.declaration),node("p",t.description),node("p",t.statement,"statement"));
    const row=inv?.declarations?.find(d=>d.name===t.declaration && d.module===t.module);
    const proofState=node("p",resolved?"Solution theorem audited · matching proof receipt":t.solution?"Solution proposed · awaiting matching theorem receipt":row?.status==="definition-audit"?"Definition audited · no mapped verified solution receipt":"No mapped verified solution receipt · see pinned seed source","proof-state");
    a.append(proofState);
    if(resolved){
     const proof=node("a","Open audited Lean solution ↗","source");proof.href=resolved.currentUrl;
     const receipt=node("a","Open exact verification receipt ↗","source");receipt.href=resolved.evidence.build.run;
     a.append(proof,receipt);
    }
    const details=node("details"),summary=node("summary","Acceptance and dependencies"),list=node("ul");
    for(const c of t.acceptance)list.append(node("li",c));
    const deps=node("p",t.dependencies.length?"Prerequisite tasks:":"No prerequisite tasks.","dependency-links");
    for(const id of t.dependencies){const dl=node("a",id,"task-jump");dl.href="#"+id;deps.append(dl);}
    details.append(summary,list,deps);
    const url=sourceLink(t,inv), link=node("a",url.includes("#L")?"Open exact current source ↗":"Open pinned seed module ↗","source");link.href=url;
    a.append(details,link);
    if(!resolved){
     const claims=node("div",null,"claim-links");
     for(const item of workSearchLinks(t)){const check=node("a",item.label);check.href=item.href;claims.append(check);}
     a.append(claims);
    }
    grid.append(a);
   }
   const closed=data.tasks.filter(t=>solutionEvidence(t,inv)).length;
   status.textContent="Showing "+selected.length+" of "+data.tasks.length+" proof challenges · "+(data.tasks.length-closed)+" open (receipt status) · "+closed+" verified.";
  };
  for(const id of ["search","family","difficulty","proof-status"])$(id).addEventListener("input",render);
  const clear=()=>{for(const id of ["search","family","difficulty","proof-status"])$(id).value="";render();};
  $("clear").addEventListener("click",clear);
  document.addEventListener("click",e=>{
   const link=e.target.closest?.("a.task-jump");
   const id=link?.hash?.slice(1);
   if(!id||!data.tasks.some(t=>t.id===id))return;
   e.preventDefault();clear();location.hash=id;$(id)?.scrollIntoView({block:"start"});
  });
  render();
  const id=location.hash.slice(1);
  if(data.tasks.some(t=>t.id===id)){clear();$(id)?.scrollIntoView({block:"start"});}
 }catch(e){status.textContent="Task catalog unavailable: "+e.message+". Read the JSON link above.";}
}
if(typeof document!=="undefined")mount();
