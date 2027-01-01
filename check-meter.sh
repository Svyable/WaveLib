#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build EnergyLib.Foundations.Units`:
#   lake env bash Bridges/check-meter.sh /path/to/WaveLib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
wave=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=0608a929fd1f4e612264b97d69e891b50c1b5153
donor=WaveLib/Sampling/SlipRate
test "$(git -C "$wave" rev-parse HEAD)" = "$donor_rev"
git -C "$wave" diff --exit-code HEAD -- WaveLib
cmp lean-toolchain "$wave/lean-toolchain"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/lib" "$out/src"
cp -r "$wave/WaveLib" "$out/src/"
export LEAN_PATH="$out/lib:$LEAN_PATH"
strict=(-DautoImplicit=false -DwarningAsError=true)
compile() { # source root, module path
  mkdir -p "$out/lib/$(dirname "$2")"
  lean -R "$1" "${strict[@]}" -o "$out/lib/$2.olean" "$1/$2.lean"
}
echo "ENERGYLIB=$(git rev-parse HEAD) BRIDGE=$(git hash-object Bridges/MeterRollover.lean)"
echo "WAVELIB=$donor_rev DONOR=$(git -C "$wave" hash-object "$donor.lean")"
for module in WaveLib/Seed/Sampling WaveLib/Sampling/Slew WaveLib/Sampling/Unwrap "$donor"; do compile "$out/src" "$module"; done
compile Bridges MeterRollover
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  bridge=$(sha256sum Bridges/MeterRollover.lean)
  rename() {
    sed -E "s/\b$1\b/${1}_withdrawn/g" "$wave/$donor.lean" > "$out/src/$donor.lean"
    test "$(grep -c "^theorem ${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" "$donor"
  }
  for name in bestError_mem_Icc isLeast_bestError; do
    echo "== without $name"
    rename "$name"
    code=0; lean -R Bridges "${strict[@]}" Bridges/MeterRollover.lean > "$out/without.log" 2>&1 || code=$?
    cat "$out/without.log"
    test "$code" = 1
    grep -Eq "Unknown (identifier|constant) .*$name" "$out/without.log"
  done
  echo '== without an unrelated theorem, tendsto_bestError_div'
  rename tendsto_bestError_div
  compile Bridges MeterRollover
  echo '== donor restored'
  cp "$wave/$donor.lean" "$out/src/$donor.lean"
  compile "$out/src" "$donor"
  compile Bridges MeterRollover
  test "$(sha256sum Bridges/MeterRollover.lean)" = "$bridge"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" Bridges/MeterRollover.lean > "$out/Edited.lean"
    if cmp -s Bridges/MeterRollover.lean "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try 's/^      energyFromPower (B - A) h + 4 \* ε < P := by/      energyFromPower (B - A) h + 4 * ε ≤ P := by/'
  try 's/^      energyFromPower (B - A) h + 4 \* ε < P := by/      energyFromPower B h + 4 * ε < P := by/'
  try '/^theorem exists_bounded_energyError_iff/s/ (hh : 0 < h)//'
  try '/^theorem exists_bounded_energyError_iff/s/ (hAB : A < B)//'
  try '/^theorem energyError_mem_Icc/,/:= by/s/P \/ 2),/P \/ 3),/'
  try 's|^    n \* (32768 / 1000) ≤ C := by|    n * (32769 / 1000) ≤ C := by|'

  python3 - "$out" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path("Bridges/MeterRollover.lean").read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:theorem|def|abbrev|local instance) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 14, (len(names), names)
names = ["EnergyLib.MeterRollover." + n for n in names]
names += ["WaveLib.Sampling." + n for n in ("bestError_mem_Icc", "isLeast_bestError", "exists_bounded_error_iff", "isLeast_error")]
audit = folder / "MeterAudit.lean"
audit.write_text("import MeterRollover\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  echo 'Replaying the bridge and all its imports from scratch'
  leanchecker --verbose --fresh MeterRollover > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
