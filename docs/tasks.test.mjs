// SPDX-License-Identifier: 0BSD
import {test} from "node:test";
import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {discover} from "./generate-catalog.mjs";
import {filterTasks,sourceLink,solutionEvidence,workSearchLinks} from "./tasks/tasks.mjs";
const read=p=>readFile(new URL(p,import.meta.url),"utf8");
const data=JSON.parse(await read("./tasks.json"));
test("100 unique seed challenges match 100 real seed declarations, one per definition",async()=>{
 assert.equal(data.schemaVersion,1);assert.equal(data.library,"WaveLib");
 assert.equal(data.tasks.length,100);
 const seen=new Set(), moduleMap=new Map(), families=new Map();
 for(const t of data.tasks){
  assert.equal(t.id,"W"+String(seen.size+1).padStart(3,"0"));assert.equal(t.status,"open");
  assert.ok(["starter","intermediate","advanced"].includes(t.difficulty));
  assert.ok(!seen.has(t.id));seen.add(t.id);
  assert.ok(t.title&&t.description&&t.statement&&t.acceptance.length>=3);
  assert.ok(t.dependencies.every(id=>seen.has(id)&&id!==t.id));
  families.set(t.family,(families.get(t.family)||0)+1);
  if(!moduleMap.has(t.module)){
   const p=t.module.replaceAll(".","/")+".lean", source=await read("../"+p);
   moduleMap.set(t.module,discover(p,source).filter(d=>d.kind==="def"));
  }
  assert.ok(moduleMap.get(t.module).some(d=>d.name===t.declaration));
 }
 assert.equal(families.size,10);assert.ok([...families.values()].every(n=>n===10));
 assert.equal(new Set(data.tasks.map(t=>t.declaration)).size,100);
 assert.equal([...moduleMap.values()].flat().length,100);
 const umbrella=await read("../WaveLib.lean");for(const m of moduleMap.keys())assert.ok(umbrella.includes("public import "+m));
});
test("task filters and exact-source links",async()=>{
 assert.equal(filterTasks(data.tasks).length,100);
 assert.equal(filterTasks(data.tasks,{query:"W068"}).length,1);
 const first=data.tasks[0];assert.equal(filterTasks(data.tasks,{family:first.family}).length,10);
 assert.ok(filterTasks(data.tasks,{difficulty:"advanced"}).length>0);
 assert.equal(filterTasks(data.tasks,{query:"does-not-exist"}).length,0);
 assert.equal(sourceLink(first,null),"https://github.com/Svyable/WaveLib/blob/10af31714b537d180633d3f8a5c66c74eb4ac0c5/WaveLib/Seed/Sampling.lean");
 const head="a".repeat(40), path=first.module.replaceAll(".","/")+".lean";
 assert.equal(sourceLink(first,{inventoryHead:head,declarations:[{name:first.declaration,module:first.module,source:path,line:12}]}),"https://github.com/Svyable/WaveLib/blob/"+head+"/"+path+"#L12");
 assert.match(await read("./index.html"),/href="\.\/tasks\/"/);
 assert.match(await read("./tasks/index.html"),/href="\.\.\/tasks.json"/);
});

test("historical retrieval links, task navigation and visual identity",async()=>{
 const taskPage=await read("./tasks/index.html"), main=await read("./index.html"), mark=await read("./mark.svg");
 for(const id of ["W002","W041","W052","W055","W061","W067","W081"])assert.ok(taskPage.includes('href="#'+id+'"'));
 assert.match(taskPage,/id="clear"/);assert.match(taskPage,/href="\.\.\/mark.svg"/);assert.match(main,/href="mark.svg"/);
 assert.match(mark,/CC0-1\.0/);assert.match(mark,/rotate\(180 32 32\)/);
 for(const name of ["Joseph Fourier","Harry Nyquist","Claude Shannon","Hendrik Bode","Fredric J. Harris"])assert.ok(taskPage.includes(name));
});

test("solution lineage only resolves on a matching named theorem receipt",async()=>{
 const t=data.tasks.find(t=>t.id==="W068");assert.ok(t.solution);
 assert.ok(t.solution.auditNames.includes(t.solution.declaration));
 const source=t.solution.module.replaceAll(".","/")+".lean";
 assert.ok(discover(source,await read("../"+source)).some(d=>d.kind==="theorem"&&d.name===t.solution.declaration));
 const row={name:t.solution.declaration,module:t.solution.module,kind:"theorem",status:"named-audit",evidence:{namedAudit:true,build:{conclusion:"success"},audit:{names:t.solution.auditNames}}};
 assert.equal(solutionEvidence(t,{declarations:[row]}),row);
 const partial={...row,evidence:{...row.evidence,audit:{names:[t.solution.declaration]}}};
 assert.equal(solutionEvidence(t,{declarations:[partial]}),null);
 assert.equal(filterTasks(data.tasks,{status:"verified",inventory:{declarations:[row]}}).length,1);
 assert.equal(filterTasks(data.tasks,{status:"open",inventory:{declarations:[row]}}).length,99);
 assert.equal(solutionEvidence(t,{declarations:[{...row,kind:"def"}]}),null);
 assert.equal(solutionEvidence(t,{declarations:[{...row,status:"source-only",evidence:null}]}),null);
 assert.equal(solutionEvidence(t,{declarations:[{...row,evidence:{...row.evidence,namedAudit:false}}]}),null);
});

test("claim-first links are searches, not ownership or verification claims",async()=>{
 const task=data.tasks.find(t=>t.id==="W004");
 const [pr,issue]=workSearchLinks(task);
 const p=new URL(pr.href),i=new URL(issue.href);
 assert.equal(p.origin,"https://github.com");
 assert.equal(p.pathname,"/Svyable/WaveLib/pulls");
 assert.equal(p.searchParams.get("q"),'is:pr is:open "W004"');
 assert.equal(i.pathname,"/Svyable/WaveLib/issues");
 assert.equal(i.searchParams.get("q"),'is:issue is:open "W004"');
 assert.deepEqual(workSearchLinks({id:"W004&state=closed"}),[]);
 assert.deepEqual(workSearchLinks(null),[]);
 const html=await read("./tasks/index.html");
 for(const id of ["W004","W005","W069","W070","W080"])assert.ok(html.includes('href="#'+id+'"'));
 assert.match(html,/Open is a receipt status, not availability/);
 assert.match(html,/CLAIM FIRST/);
 assert.match(html,/NO LEAN INSTALL/);
 assert.match(html,/href="https:\/\/github.com\/Svyable\/WaveLib\/branches"/);
});

test("each solution points to all its named results in the correct module",async()=>{
 const modules=new Map();
 for(const {id,solution:s} of data.tasks){
  if(!s)continue;
  const p=s.module.replaceAll(".","/")+".lean";
  if(!modules.has(p)) modules.set(p,discover(p,await read("../"+p)));
  const results=modules.get(p);
  assert.ok(s.auditNames.includes(s.declaration),id);
  for(const n of s.auditNames)
   assert.ok(results.some(d=>d.name===n&&d.kind==="theorem"),id+" "+n);
 }
});
