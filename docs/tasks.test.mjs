// SPDX-License-Identifier: 0BSD
import {test} from "node:test";
import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {discover} from "./generate-catalog.mjs";
import {filterTasks,sourceLink} from "./tasks/tasks.mjs";
const read=p=>readFile(new URL(p,import.meta.url),"utf8");
const data=JSON.parse(await read("./tasks.json"));
test("100 unique open tasks match 100 real seed declarations, one per definition",async()=>{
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
 assert.equal(sourceLink(first,null),"https://github.com/Svyable/WaveLib");
 const head="a".repeat(40), path=first.module.replaceAll(".","/")+".lean";
 assert.equal(sourceLink(first,{inventoryHead:head,declarations:[{name:first.declaration,module:first.module,source:path,line:12}]}),"https://github.com/Svyable/WaveLib/blob/"+head+"/"+path+"#L12");
 assert.match(await read("./index.html"),/href="\.\/tasks\/"/);
 assert.match(await read("./tasks/index.html"),/href="\.\.\/tasks.json"/);
});
