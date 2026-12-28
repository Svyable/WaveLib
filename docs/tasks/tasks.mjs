// SPDX-License-Identifier: 0BSD
export function filterTasks(tasks,{query="",family="",difficulty=""}={}){
 const q=query.trim().toLowerCase();
 return tasks.filter(t=>(!family||t.family===family)&&(!difficulty||t.difficulty===difficulty)&&
  (!q||[t.id,t.title,t.declaration,t.module,t.description,t.statement,t.family,...t.dependencies].join(" ").toLowerCase().includes(q)));
}
export function sourceLink(task, inventory){
 const row=inventory?.declarations?.find(d=>d.name===task.declaration && d.module===task.module);
 const head=inventory?.inventoryHead;
 if(row && typeof head==="string" && /^[a-f0-9]{40}$/.test(head)){
  const path=task.module.replaceAll(".","/")+".lean";
  if(row.source===path && Number.isInteger(row.line)&&row.line>0)
   return "https://github.com/Svyable/WaveLib/blob/"+head+"/"+path+"#L"+row.line;
 }
 return "https://github.com/Svyable/WaveLib";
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
   const selected=filterTasks(data.tasks,{query:$("search").value,family:$("family").value,difficulty:$("difficulty").value});
   grid.replaceChildren();
   for(const t of selected){
    const a=node("article",null,"task");a.id=t.id;
    const meta=node("div",null,"meta");meta.append(node("strong",t.id),node("span",t.family),node("span",t.difficulty,"tag"),node("span",t.status,"tag"));a.append(meta,node("h3",t.title),node("code",t.declaration),node("p",t.description),node("p",t.statement,"statement"));
    const details=node("details"),summary=node("summary","Acceptance and dependencies"),list=node("ul");
    for(const c of t.acceptance)list.append(node("li",c));
    details.append(summary,list,node("p",t.dependencies.length?"Prerequisite tasks: "+t.dependencies.join(", "):"No prerequisite tasks."));
    const url=sourceLink(t,inv), link=node("a",url.endsWith("WaveLib")?"Open source repository ↗":"Open exact source ↗","source");link.href=url;
    a.append(details,link);grid.append(a);
   }
   status.textContent="Showing "+selected.length+" of "+data.tasks.length+" open proposed proof tasks.";
  };
  for(const id of ["search","family","difficulty"])$(id).addEventListener("input",render);
  render();
 }catch(e){status.textContent="Task catalog unavailable: "+e.message+". Read the JSON link above.";}
}
if(typeof document!=="undefined")mount();
