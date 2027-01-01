#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build EnergyLib.Foundations.Transmission`:
#   lake env bash Bridges/check-placement.sh /path/to/WaveLib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
wave=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=76de5f074165def3731b93f7a03b0a7336b35200
donor=WaveLib/Sampling/UnwrapNetwork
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
echo "ENERGYLIB=$(git rev-parse HEAD) BRIDGE=$(git hash-object Bridges/PhasorPlacement.lean)"
echo "WAVELIB=$donor_rev DONOR=$(git -C "$wave" hash-object "$donor.lean")"
for module in WaveLib/Seed/Sampling WaveLib/Sampling/Slew WaveLib/Sampling/Unwrap "$donor"; do compile "$out/src" "$module"; done
compile Bridges PhasorPlacement
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  bridge=$(sha256sum Bridges/PhasorPlacement.lean)
  rename() {
    sed -E "s/\b$1\b/${1}_withdrawn/g" "$wave/$donor.lean" > "$out/src/$donor.lean"
    test "$(grep -c "^theorem ${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" "$donor"
  }
  for name in exists_recover_readAt_iff stepDist_const; do
    echo "== without $name"
    rename "$name"
    code=0; lean -R Bridges "${strict[@]}" Bridges/PhasorPlacement.lean > "$out/without.log" 2>&1 || code=$?
    cat "$out/without.log"
    test "$code" = 1
    grep -Eq "Unknown (identifier|constant) .*$name" "$out/without.log"
  done
  echo '== without an unrelated theorem, reliable_boxProd_preconnected'
  rename reliable_boxProd_preconnected
  compile Bridges PhasorPlacement
  echo '== donor restored'
  cp "$wave/$donor.lean" "$out/src/$donor.lean"
  compile "$out/src" "$donor"
  compile Bridges PhasorPlacement
  test "$(sha256sum Bridges/PhasorPlacement.lean)" = "$bridge"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" Bridges/PhasorPlacement.lean > "$out/Edited.lean"
    if cmp -s Bridges/PhasorPlacement.lean "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem exists_angles_iff/,/:= *$/s/ (h : 4 \* ε < π)//'
  try '/^theorem exists_angles_iff/,/:= *$/s/^    (hG : G.Preconnected) (M : Set V) :$/    (M : Set V) :/'
  try '/^theorem reach_adj/,/:= by/s/+ 2 \* ε < π := by/+ 2 * ε ≤ π := by/'
  try '/^theorem five_lines_iff/,/:= by/s/≤ 5 := by/≤ 6 := by/'
  try '/^theorem not_exists_angles_of_six_lines/s/= 6) :/= 5) :/'
  try '/^theorem exists_flows/,/:= by/s/≤ 2 \* |b| \* ε := by/≤ |b| * ε := by/'

  python3 - "$out" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path("Bridges/PhasorPlacement.lean").read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:theorem|def|abbrev|local instance) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 8, (len(names), names)
names = ["EnergyLib.PhasorPlacement." + n for n in names]
names += ["WaveLib.Sampling." + n for n in ("exists_recover_readAt_iff", "stepDist_const", "exists_recover_all_iff_preconnected", "half_sub_le_of_not_reachable")]
audit = folder / "PlacementAudit.lean"
audit.write_text("import PhasorPlacement\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  leanchecker --verbose --fresh PhasorPlacement > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
