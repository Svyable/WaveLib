#!/bin/bash
# Runs in lib/ after the build: example, axioms, fresh kernel replay.
set -euo pipefail
M1=MathFinLib.Probability.Analysis.ConvexDecayKernel
M2=MathFinLib.Markets.Execution.PropagatorConvexDecay
mkdir -p ../out
sed -e "s/^public import MathFinLib\$/public import $M2\npublic import Mathlib/" \
  MathFinLibExamples/Applications/PowerLawExecution.lean > ../out/PowerLaw.lean
echo "== example"
lake env lean -DwarningAsError=true ../out/PowerLaw.lean
echo "== axioms"
python3 - <<'P' > ../out/Audit.lean
import re
print("import MathFinLib.Markets.Execution.PropagatorConvexDecay")
for f,ns in (("MathFinLib/Probability/Analysis/ConvexDecayKernel.lean","MathFinLib.ConvexDecay"),("MathFinLib/Markets/Execution/PropagatorConvexDecay.lean","MathFinLib.Propagator")):
    for n in re.findall(r"^(?:noncomputable )?(?:theorem|lemma|def) ([\w.₀-₉']+)", open(f).read(), re.M):
        print(f"#print axioms {ns}.{n}")
P
lake env lean ../out/Audit.lean | tee ../out/axioms.txt
python3 - <<'P'
import re
s=re.sub(r"\n\s+"," ",open("../out/axioms.txt").read()); ok=0
for l in s.splitlines():
    if "does not depend" in l: ok+=1; continue
    m=re.search(r"depends on axioms: \[(.*)\]",l); assert m,l
    assert set(x.strip() for x in m[1].split(","))<= {"propext","Classical.choice","Quot.sound"},l
    ok+=1
n=open("../out/Audit.lean").read().count("#print"); assert ok==n,(ok,n)
print("axiom audit:",ok,"declarations, standard axioms only")
P
echo "== fresh kernel replay"
lake env leanchecker --verbose --fresh $M2 > ../out/replay.txt 2>&1 || { tail -40 ../out/replay.txt; exit 1; }
tail -5 ../out/replay.txt
echo "replay ok"
