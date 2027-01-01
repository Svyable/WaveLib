#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the root of a mathfinlib checkout in which the modules of `donor` below are built:
#   lake env bash /path/to/AgriLib/Bridges/check-well.sh /path/to/AgriLib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
agri=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=3620e3043fc598931bceac674b1c4a65f24718b3
kernel=MathFinLib/Probability/Analysis/FlatDecayKernel
game=MathFinLib/Markets/Execution/MarketImpactGame
slow=MathFinLib/Markets/Execution/CriticalTransactionCostNonconvex
# The donor modules that change below, each after the ones it imports.
chain=($kernel MathFinLib/Probability/Analysis/NearExponentialKernel
  MathFinLib/Probability/Analysis/OscillatingKernel
  MathFinLib/Markets/Execution/CriticalTransactionCost $slow $game)
bridge=$agri/Bridges/SharedWell.lean
test "$(git rev-parse HEAD)" = "$donor_rev"
git diff --exit-code HEAD -- MathFinLib lake-manifest.json lean-toolchain
cmp lean-toolchain "$agri/lean-toolchain"
python3 -I - lake-manifest.json "$agri/lake-manifest.json" <<'PY'
import json, sys
a, b = (next(p["rev"] for p in json.load(open(f))["packages"] if p["name"] == "mathlib")
        for f in sys.argv[1:])
assert a == b, (a, b)
print("MATHLIB=" + a)
PY
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/lib" "$out/src"
cp -r .lake/build/lib/lean/MathFinLib "$out/lib/"
cp -r MathFinLib "$out/src/"
export LEAN_PATH="$out/lib:$LEAN_PATH"
strict=(-DautoImplicit=false -DwarningAsError=true)
compile() { # source root, module path, further options
  mkdir -p "$out/lib/$(dirname "$2")"
  lean -R "$1" -DautoImplicit=false "${@:3}" -o "$out/lib/$2.olean" "$1/$2.lean"
}
bridge() { compile "$agri/Bridges" SharedWell -DwarningAsError=true; }
echo "AGRILIB=$(git -C "$agri" rev-parse HEAD) BRIDGE=$(git hash-object "$bridge")"
echo "MATHFINLIB=$donor_rev GAME=$(git hash-object $game.lean)"
compile "$agri" AgriLib/WaterIrrigation -DwarningAsError=true
bridge
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  before=$(sha256sum "$bridge")
  donor() { # name to withdraw, module that declares it, modules to compile again
    for f in "${chain[@]}"; do sed -E "s/\b$1\b/${1}_withdrawn/g" "$f.lean" > "$out/src/$f.lean"; done
    test "$(grep -c "^theorem ${1}_withdrawn" "$out/src/$2.lean")" = 1
    for f in "${@:3}"; do compile "$out/src" "$f" > /dev/null; done
  }
  without() {
    echo "== without $1"
    donor "$@"
    code=0; lean -R "$agri/Bridges" "${strict[@]}" "$bridge" > "$out/without.log" 2>&1 || code=$?
    grep -m3 error "$out/without.log" || true
    test "$code" = 1
    grep -Eq "Unknown (identifier|constant) .*$1" "$out/without.log"
  }
  without isNashEquilibrium_iff $game $game
  without isNashEquilibrium_const_iff $game $game
  echo '== without an unrelated theorem, isNashEquilibrium_opposite_iff'
  donor isNashEquilibrium_opposite_iff $game $game
  bridge
  without equilibriumFractions_pos_of_slow $slow $slow $game
  without hasNegativeEntry_of_lt $kernel "${chain[@]}"
  echo '== donor restored'
  for f in "${chain[@]}"; do cp "$f.lean" "$out/src/$f.lean"; done
  for f in "${chain[@]}"; do compile "$out/src" "$f" > /dev/null; done
  bridge
  test "$(sha256sum "$bridge")" = "$before"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" "$bridge" > "$out/Edited.lean"
    if cmp -s "$bridge" "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem isStablePlan_iff_isNashEquilibrium/s/ (hg : 0 < g)//'
  try '/^theorem isStablePlan_iff /,/:=$/s/ (hb : 0 ≤ b)//'
  try '/^theorem pos_of_friction/,/:= by/s/^    (hκ : 0 < κ) /    /'
  try '/^theorem pos_of_friction/,/:= by/s|(hb : ((m : ℝ) - 1) / 4 \* a ≤ b)|(hb : ((m : ℝ) - 1) / 5 * a ≤ b)|'
  try '/^theorem pumps_only_iff/,/:= by/s|((m : ℝ) - 1) / 4 \* a ≤ b := by|((m : ℝ) - 1) / 3 * a ≤ b := by|'
  try '/^theorem two_farms /,/:= by/s/800, -100, 400/800, 0, 300/'
  try '/^theorem two_farms_with_friction/,/:= by/s|H (1 / 4)|H (1 / 5)|'

  python3 -I - "$out" "$bridge" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path(sys.argv[2]).read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:theorem|def) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 21, (len(names), names)
names = ["AgriLib.SharedWell." + n for n in names]
names += ["MathFinLib.Propagator." + n for n in (
    "isNashEquilibrium_iff", "isNashEquilibrium_const_iff", "equilibriumFractions_pos_of_slow")]
names.append("MathFinLib.FlatDecay.hasNegativeEntry_of_lt")
audit = folder / "WellAudit.lean"
audit.write_text("import SharedWell\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  leanchecker --verbose --fresh SharedWell > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
