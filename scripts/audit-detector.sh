#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
set -euo pipefail
cd "$(dirname "$0")/.."
lake build WaveLib.Sampling.Detector
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Audit.lean" <<'LEAN'
import WaveLib.Sampling.Detector
#print axioms WaveLib.Detector.Limits
#print axioms WaveLib.Detector.Attainable
#print axioms WaveLib.Detector.Cluster
#print axioms WaveLib.Detector.Attainable.cluster
#print axioms WaveLib.Detector.Limits.tendsto_of_exact
#print axioms WaveLib.Detector.Limits.eventually_exact
#print axioms WaveLib.Detector.Limits.exists_exact
#print axioms WaveLib.Detector.Limits.lower
#print axioms WaveLib.Detector.Limits.upper
#print axioms WaveLib.Detector.attainable_of_tendsto
#print axioms WaveLib.Detector.Limits.cluster_bounds
#print axioms WaveLib.Detector.Limits.attainable_iff
#print axioms WaveLib.Detector.Limits.cluster_iff
#print axioms WaveLib.Detector.Limits.uniform_error_iff
#print axioms WaveLib.Detector.Limits.minimax
#print axioms WaveLib.Detector.Limits.optimal_iff
LEAN
lake env lean -DwarningAsError=true "$tmp/Audit.lean" | tee "$tmp/results"
python3 - "$tmp/results" <<'PY'
import re, sys
from pathlib import Path
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", Path(sys.argv[1]).read_text())
assert len(rows) == len({n for n, _ in rows}) == 16, rows
for name, deps in rows:
    unexpected = set(filter(None, map(str.strip, deps.split(',')))) - {'propext', 'Classical.choice', 'Quot.sound'}
    assert not unexpected, (name, unexpected)
PY
lake env lean -DwarningAsError=true WaveLib/Sampling/Detector.lean
lake env leanchecker --fresh WaveLib.Sampling.Detector
