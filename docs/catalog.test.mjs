// SPDX-License-Identifier: 0BSD
import test from "node:test";
import assert from "node:assert/strict";
import {readFile,mkdtemp,mkdir,writeFile,rm} from "node:fs/promises";
import {tmpdir} from "node:os";
import path from "node:path";
import {generateCatalog,gitBlob,discover} from "./generate-catalog.mjs";

test("inventory includes exact public source names and the pinned receipt",async()=>{
 const c=await generateCatalog({head:"test"});
 assert.ok(c.declarations.length>0);
 assert.equal(c.counts.withReceipt,c.declarations.filter(d=>d.evidence!==null).length);
 assert.equal(c.counts.namedAudits,c.declarations.filter(d=>d.evidence?.namedAudit).length);
 assert.ok(c.counts.definitionAudits>=100);assert.ok(c.counts.theoremAudits>=6);
 assert.ok(c.counts.namedAudits>=106);assert.ok(c.counts.withReceipt>=109);
 assert.ok(c.declarations.every(d=>!d.evidence || d.sourceBlob===d.evidence.sourceBlob));
});
test("comments, private declarations and anonymous examples are not cataloged",()=>{
 const rows=discover("T.lean","namespace T\n/- theorem ghost : True := trivial -/\nprivate theorem hidden : True := trivial\n@[simp] theorem shown : True := trivial\nexample : True := trivial\nend T");
 assert.deepEqual(rows.map(r=>r.name),["T.shown"]);
});
test("new declaration is discovered but stale receipts never claim verification",async()=>{
 const root=await mkdtemp(path.join(tmpdir(),"wave-catalog-"));
 try{
  await mkdir(path.join(root,"docs"));
  const old="namespace T\ntheorem known : True := trivial\nend T\n";
  const source="T.lean";
  await writeFile(path.join(root,"docs","catalog-meta.json"),"{}");
  await writeFile(path.join(root,"docs","receipts.json"),JSON.stringify({receipts:[{
    source,sourceBlob:gitBlob(Buffer.from(old)),proofCommit:"pinned",build:{conclusion:"success",run:"https://example.invalid"},
    audit:{names:["T.known"]}}]}));
  await writeFile(path.join(root,source),old);
  assert.equal((await generateCatalog({root})).declarations[0].status,"named-audit");
  await writeFile(path.join(root,source),old.replace("end T","theorem fresh : True := trivial\nend T"));
  const c=await generateCatalog({root});
  assert.deepEqual(c.declarations.map(x=>[x.name,x.status]),[["T.known","source-only"],["T.fresh","source-only"]]);
  assert.equal(c.counts.withReceipt,0);
  assert.ok(c.declarations[0].staleReceipt);
 }finally{await rm(root,{recursive:true,force:true})}
});

test("definition audits do not imply theorem completion; dependency pins gate inheritance",async()=>{
 const root=await mkdtemp(path.join(tmpdir(),"wave-closure-"));
 try{
  await mkdir(path.join(root,"docs"));const s="namespace T\ndef model : Nat := 1\nend T\n",dep="namespace U\ndef base : Nat := 1\nend U\n";
  await writeFile(path.join(root,"T.lean"),s);await writeFile(path.join(root,"U.lean"),dep);
  await writeFile(path.join(root,"docs/catalog-meta.json"),"{}");
  const receipt={source:"T.lean",sourceBlob:gitBlob(Buffer.from(s)),proofCommit:"pinned",dependencyBlobs:{"U.lean":gitBlob(Buffer.from(dep))},externalDependencyPins:{mathlib:"m",transitive:[{name:"other",rev:"p"}]},build:{conclusion:"success",run:"https://example.invalid"},audit:{names:["T.model"]}};
  await writeFile(path.join(root,"docs/receipts.json"),JSON.stringify({receipts:[receipt]}));
  const get=async()=>(await generateCatalog({root})).declarations.find(x=>x.name==="T.model");
  assert.equal((await get()).status,"definition-audit");
  await writeFile(path.join(root,"lake-manifest.json"),JSON.stringify({packages:[{name:"mathlib",rev:"m"},{name:"other",rev:"p"}]}));
  assert.equal((await get()).status,"definition-audit");
  await writeFile(path.join(root,"lake-manifest.json"),JSON.stringify({packages:[{name:"mathlib",rev:"m"},{name:"other",rev:"changed"}]}));
  assert.equal((await get()).status,"source-only");
  await rm(path.join(root,"lake-manifest.json"));await writeFile(path.join(root,"U.lean"),dep.replace(":= 1",":= 2"));
  assert.equal((await get()).status,"source-only");
 }finally{await rm(root,{recursive:true,force:true})}
});

test("verification overlay requires a complete evidence chain",async()=>{
 const inventory=await generateCatalog({head:"test"});
 const {tasks}=JSON.parse(await readFile(
   new URL("./tasks.json",import.meta.url),"utf8"));
 const {solutionEvidence}=await import("./tasks/tasks.mjs");
 const resolved=tasks.filter(t=>solutionEvidence(t,inventory));
 console.log("Verified catalog entries",resolved.length,resolved.map(t=>t.id).join(" "));
 for(const t of resolved){
   const row=solutionEvidence(t,inventory);
   assert.ok(t.solution.auditNames.every(n=>inventory.declarations.some(d=>
     d.name===n&&d.module===row.module&&d.status==="named-audit"&&d.kind==="theorem"&&
     d.evidence.proofCommit===row.evidence.proofCommit)),t.id);
   assert.ok(row.evidence.build.run.startsWith("https://github.com/Svyable/WaveLib/actions/runs/"));
 }
});

// Native deep links use exact text, and do not discard unrelated URL state.
test("catalog query URL round trip, allowlisted filters and fragment preservation",async()=>{
 const {readCatalogQuery,catalogQueryURL}=await import("./catalog-query.mjs");
 const options={families:["Signal processing"],statuses:["named-audit","source-only"]};
 const url=catalogQueryURL("https://svyable.github.io/WaveLib/?view=kept#catalog",{q:"  α + <b> & x  ",family:"Signal processing",status:"named-audit"});
 assert.equal(url.hash,"#catalog");assert.equal(url.searchParams.get("view"),"kept");
 assert.deepEqual(readCatalogQuery(url.href,options),{q:"α + <b> & x",family:"Signal processing",status:"named-audit"});
 const invalid=readCatalogQuery("https://svyable.github.io/WaveLib/?q=%3Cscript%3E&family=unknown&status=bad#catalog",options);
 assert.deepEqual(invalid,{q:"<script>",family:"",status:""});
 const cleared=catalogQueryURL(url.href,{});
 assert.equal(cleared.href,"https://svyable.github.io/WaveLib/?view=kept#catalog");
 assert.deepEqual(readCatalogQuery(cleared.href,options),{q:"",family:"",status:""});
});
