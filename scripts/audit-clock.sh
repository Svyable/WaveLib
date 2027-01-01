#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
set -euo pipefail
cd "$(dirname "$0")/.."
lake build WaveLib.Sampling.CascadeClock
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Audit.lean" <<'LEAN'
import WaveLib.Sampling.CascadeClock
#print axioms WaveLib.Sampling.geometric_step_limit
#print axioms WaveLib.Sampling.cascade_clock
#print axioms WaveLib.Sampling.cascade_clock_lower
#print axioms WaveLib.Sampling.geometric_clock_attained
LEAN
lake env lean -DwarningAsError=true "$tmp/Audit.lean" | tee "$tmp/results"
python3 - "$tmp/results" <<'PY'
import re, sys
from pathlib import Path
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", Path(sys.argv[1]).read_text())
assert len(rows) == len({n for n, _ in rows}) == 4, rows
for name, deps in rows:
    unexpected = set(filter(None, map(str.strip, deps.split(',')))) - {'propext', 'Classical.choice', 'Quot.sound'}
    assert not unexpected, (name, unexpected)
PY
lake env lean -DwarningAsError=true WaveLib/Sampling/CascadeClock.lean
lake env leanchecker --fresh WaveLib.Sampling.CascadeClock
