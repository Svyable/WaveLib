#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From `mathlib/`, after `lake build`:
#   lake env bash checks/two-stage-unequal.sh [controls|fresh-replay]
# Without an argument both parts run.
set -euo pipefail
part=${1:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
dir=CancerLib/Trials
echo "CANCERLIB=$(git rev-parse HEAD)"
git hash-object $dir/*.lean

if [ "$part" != fresh-replay ]; then
  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() { # module, sed script
    sed "$2" "$dir/$1.lean" > "$out/Edited.lean"
    if cmp -s "$dir/$1.lean" "$out/Edited.lean"; then echo "edit matched nothing: $2"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $2"; exit 1; fi
    echo "== $2"; grep -m2 error "$out/edited.log"
  }
  # The same command has to accept the unedited files first.
  for module in UnequalChances TwoStageWorstCase TwoStageDesigns; do
    lean -R . -DautoImplicit=false -DwarningAsError=true "$dir/$module.lean"
  done
  echo 'The unedited files pass'
  try UnequalChances '/^theorem exists_equal_inside/,/:= by/s/(hg : BlockSymmetric b g) //'
  try UnequalChances '/^theorem exists_equal_inside/,/:= by/s/ (hp : ∀ i, p i ∈ Set.Icc 0 1)//'
  try TwoStageWorstCase '/^theorem meanScore_le_of_worstTwo /,/:= by/s/ (h₂ : ∑ i with b i = true, p i = s₂ \/ d)//'
  try TwoStageWorstCase '/^theorem meanScore_le_of_worstTwo_of_le/,/:= by/s/(hf : .*)$//'
  try TwoStageDesigns '/^theorem meanScore_equal_lt_13_43/,/:= by/s/< 1 \/ 20 := by/< 1 \/ 21 := by/'
  try TwoStageDesigns '/^theorem measureReal_callsActive_lt/,/:= by/s/≤ 30 \* (1 \/ 5)/≤ 30 * (1 \/ 4)/'
  try TwoStageDesigns '/^theorem exists_drift_above/,/:= by/s/67 \/ 1000 </68 \/ 1000 </'
  try TwoStageDesigns '/^theorem randomOrder_le_13_43/,/:= by/s/≤ 1 \/ 20 := by/≤ 1 \/ 21 := by/'
  try TwoStageDesigns '/^theorem randomOrder_le_13_43/,/:= by/s/= 43 \* (1 \/ 5)) :/= 43 * (1 \/ 4)) :/'

  python3 -I - "$out" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
names = []
for module in ("UnequalChances", "TwoStageWorstCase", "TwoStageDesigns"):
    src = pathlib.Path(f"CancerLib/Trials/{module}.lean").read_text()
    assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
    names += re.findall(r"^(?:@\[simp\] )?(?:noncomputable )?(?:theorem|def) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 65, (len(names), names)
names = ["CancerLib.Trials." + n for n in names]
audit = folder / "TrialsAudit.lean"
audit.write_text("import CancerLib.Trials.TwoStageDesigns\n" + "".join(f"#print axioms {n}\n" for n in names))
log = subprocess.check_output(["lean", "-DwarningAsError=true", str(audit)], text=True)
print(log)
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
assert {n for n, _ in rows} == set(names)
for n, a in rows:
    assert set(filter(None, map(str.strip, a.split(",")))) <= {"propext", "Classical.choice", "Quot.sound"}, (n, a)
print("Checked", len(names), "declarations")
PY
fi

if [ "$part" != controls ]; then
  echo 'Replaying the three modules and all their imports from scratch'
  leanchecker --verbose --fresh CancerLib.Trials.TwoStageDesigns > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
