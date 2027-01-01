#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# Compile the exact imported storage modules separately, against WaveLib's mathlib pin.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build WaveLib.Sampling.PeriodMinimax
pin=410ea13e1fa59706c520b8a6514f73425ff1cd76
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git -C "$tmp" init -q
git -C "$tmp" fetch -q --depth=1 https://github.com/Svyable/EnergyLib.git "$pin"
test "$(git -C "$tmp" rev-parse FETCH_HEAD)" = "$pin"
git -C "$tmp" checkout -q FETCH_HEAD -- lean-toolchain lakefile.toml EnergyLib/Storage
cmp lean-toolchain "$tmp/lean-toolchain"
for file in lakefile.toml "$tmp/lakefile.toml"; do
  grep -q 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842' "$file"
done
cp integration/PeriodStorage.lean "$tmp/"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for m in PrefixCapacity SpillCapacity DailyRefill; do
  src="EnergyLib/Storage/$m"
  lean -R "$tmp" -o "$tmp/$src.olean" "$tmp/$src.lean"
done
lean -R "$tmp" -DwarningAsError=true -o "$tmp/PeriodStorage.olean" "$tmp/PeriodStorage.lean"
printf '%s\n' 'import PeriodStorage' '#print axioms WaveLib.Period.classify_storage' > "$tmp/Audit.lean"
lean "$tmp/Audit.lean" | tee "$tmp/audit.log"
python3 - "$tmp/audit.log" <<'PY'
import re, sys
from pathlib import Path
row = re.search(r"'WaveLib.Period.classify_storage' depends on axioms:\s*\[([^\]]*)\]", Path(sys.argv[1]).read_text())
assert row and set(map(str.strip, row[1].split(','))) <= {'propext', 'Classical.choice', 'Quot.sound'}
PY
leanchecker --fresh PeriodStorage
