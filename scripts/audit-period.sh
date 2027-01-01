#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
set -euo pipefail
cd "$(dirname "$0")/.."
lake build WaveLib.Sampling.PeriodRecovery WaveLib.Sampling.PeriodCollision WaveLib.Sampling.PeriodMinimax
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Audit.lean" <<'LEAN'
import WaveLib.Sampling.PeriodRecovery
import WaveLib.Sampling.PeriodCollision
import WaveLib.Sampling.PeriodMinimax
#print axioms WaveLib.Period.Fits
#print axioms WaveLib.Period.block
#print axioms WaveLib.Period.rectangle
#print axioms WaveLib.Period.Fits.block_bound
#print axioms WaveLib.Period.rectangle_comm
#print axioms WaveLib.Period.score
#print axioms WaveLib.Period.score_comm
#print axioms WaveLib.Period.periods
#print axioms WaveLib.Period.periods_nonempty
#print axioms WaveLib.Period.score_bound
#print axioms WaveLib.Period.recover
#print axioms WaveLib.Period.recover_of_blocks
#print axioms WaveLib.Period.Fits.recover_bound
#print axioms WaveLib.Period.pulseTrain
#print axioms WaveLib.Period.pulseTrain_periodic
#print axioms WaveLib.Period.pulseTrain_sum
#print axioms WaveLib.Period.pulseTrain_prefix
#print axioms WaveLib.Period.period_collision
#print axioms WaveLib.Period.short_record_impossible
#print axioms WaveLib.Period.fits_echo
#print axioms WaveLib.Period.finiteRecover
#print axioms WaveLib.Period.Guarantees
#print axioms WaveLib.Period.finiteRecover_guarantees
#print axioms WaveLib.Period.Guarantees.noise_floor
#print axioms WaveLib.Period.recovery_iff
LEAN
lake env lean -DwarningAsError=true "$tmp/Audit.lean" | tee "$tmp/results"
python3 - "$tmp/results" <<'PY'
import re, sys
from pathlib import Path
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", Path(sys.argv[1]).read_text())
assert len(rows) == len({n for n, _ in rows}) == 25, rows
for name, deps in rows:
    unexpected = set(filter(None, map(str.strip, deps.split(',')))) - {'propext', 'Classical.choice', 'Quot.sound'}
    assert not unexpected, (name, unexpected)
PY
lake env lean -DwarningAsError=true WaveLib/Sampling/PeriodRecovery.lean
lake env leanchecker --fresh WaveLib.Sampling.PeriodRecovery
lake env lean -DwarningAsError=true WaveLib/Sampling/PeriodCollision.lean
lake env leanchecker --fresh WaveLib.Sampling.PeriodCollision
lake env lean -DwarningAsError=true WaveLib/Sampling/PeriodMinimax.lean
lake env leanchecker --fresh WaveLib.Sampling.PeriodMinimax
