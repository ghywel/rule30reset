#!/usr/bin/env bash
# Check the six supplementary coupled period-three trap-entry results on kit main from verify.sh.
# The portal verifier pin (5fb5915) predates Rule30PeriodThreeEntry.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(cd "$1" && pwd)
cd "$out/main/lean"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
mod=Ruliology.CellularAutomata.Rule30BlackClockReach
lake build Ruliology.CellularAutomata.Rule30PeriodThreeCoupled001 > "$out/traps-build.log" 2>&1
export LEAN_PATH="$PWD/.lake/build/lib/lean:$out"
cp "$here/PeriodThreeTraps.lean" "$out/"
cd "$out"
lean -DwarningAsError=true -o PeriodThreeTraps.olean PeriodThreeTraps.lean
leanchecker PeriodThreeTraps > traps.replay
lean --run main/Check.lean PeriodThreeTraps --claim partial \
  --headline "$mod.coupled_enters_001_log" \
  --headline "$mod.centre_001_coupled_log" \
  --headline "$mod.centre_free_001_coupled_log" \
  --headline "$mod.coupled_enters_011_log" \
  --headline "$mod.centre_011_coupled_log" \
  --headline "$mod.centre_free_011_coupled_log" > traps.check
python3 -I - <<'PY'
import json
from pathlib import Path
s=Path('traps.check').read_text()
r=json.loads(s[s.index('{"claim"'):].splitlines()[0])
assert r['verdict']=='pass' and r['replay']['ok'] and not r['newAxioms'] and r['importsStatements']
assert len(r['headlines'])==6 and all(h['ok'] for h in r['headlines'])
axioms=set(a for h in r['headlines'] for a in h['axioms'])
assert axioms <= {'Classical.choice','propext','Quot.sound'}
Path('traps.json').write_text(json.dumps(r,indent=1)+'\n')
print('Six supplementary period-three trap results passed on kit main.')
PY
