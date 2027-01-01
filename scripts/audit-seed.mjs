// SPDX-License-Identifier: 0BSD
// A second audit for seed extensions and certified ATC source outside the task map.
import {execFileSync} from "node:child_process";
import {mkdtemp, readFile, readdir, rm, writeFile} from "node:fs/promises";
import {tmpdir} from "node:os";
import {join} from "node:path";
import assert from "node:assert/strict";
import {discover} from "../docs/generate-catalog.mjs";

const sources = (await readdir("WaveLib/Seed")).filter(x => x.endsWith(".lean")).sort()
  .map(f => "WaveLib/Seed/" + f);
sources.push("WaveLib/ATC/JetCancellation.lean");
const names = new Set();
for (const path of sources) {
  const source = await readFile(path, "utf8");
  for (const d of discover(path, source)) {
    assert(!names.has(d.name), "Duplicate declaration " + d.name);
    names.add(d.name);
  }
}
assert(names.size >= 100);
const dir = await mkdtemp(join(tmpdir(), "wave-audit-"));
try {
  const audit = join(dir, "Audit.lean");
  await writeFile(audit, ["import WaveLib", "import WaveLib.Seed.Regression",
    ...[...names].map(name => "#print axioms " + name), ""].join("\n"));
  const out = execFileSync("lake", ["env","lean","-DwarningAsError=true","-DautoImplicit=false",audit],
    {encoding:"utf8",maxBuffer:8*1024*1024});
  process.stdout.write(out);
  const verified = new Set();
  const allowed = new Set(["propext", "Classical.choice", "Quot.sound"]);
  for (const [,name,list] of out.matchAll(/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)) {
    assert(names.has(name) && !verified.has(name), "Unexpected declaration " + name);
    for (const a of (list || "").split(",").map(s => s.trim()).filter(Boolean)) {
      assert(allowed.has(a), name + " depends on " + a);
    }
    verified.add(name);
  }
  assert.deepEqual(verified, names);
  console.log("Verified", names.size, "named declarations in", sources.length, "audited source modules");
} finally {
  await rm(dir, {recursive:true,force:true});
}
