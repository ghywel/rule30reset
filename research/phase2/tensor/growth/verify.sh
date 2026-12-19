#!/usr/bin/env bash
# Usage: bash verify.sh CHECKOUT_WITH_S49 EMPTY_NEW_OUTPUT_DIRECTORY
# Needs built Rule30Prize and Rule30SevenCellChannel at the checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir "$2"
cd "$2"
out=$PWD
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$out:$kit/lean/.lake/build/lib/lean"
base=Ruliology/CellularAutomata
python3 - "$kit/lean/.lake/build/lib/lean/Ruliology" <<'PYEND'
import os,shutil,sys
shutil.copytree(sys.argv[1], 'Ruliology', copy_function=os.symlink,
                ignore=shutil.ignore_patterns('Rule30DiagonalReversal.*'))
PYEND
cp "$kit/lean/$base/Rule30DiagonalReversal.lean" "$base"
test "$(shasum -a 256 "$base/Rule30DiagonalReversal.lean" | cut -d' ' -f1)" = c682afb13101426934d8c3ffc8007f8d919f30208e82d453c629f83da7080e29
lean -DwarningAsError=true -o "$base/Rule30DiagonalReversal.olean" "$base/Rule30DiagonalReversal.lean"
cp "$here"/*.lean "$here/../s49/release/revision/FourLog.lean" .
check_module() {
  local mod=$1 h
  shift
  local names=()
  for h in "$@"; do names+=(--headline "Ruliology.CellularAutomata.Rule30DiagonalReversal.$h"); done
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker "$mod" > "$mod.replay"
  lean --run "$kit/Check.lean" "$mod" --claim partial "${names[@]}" > "$mod.log"
  python3 - "$mod" "$@" <<'PY'
import json,sys
from pathlib import Path
mod = sys.argv[1]
s = Path(mod + '.log').read_text()
r = json.loads(s[s.index('{"claim"'):])
assert r['replay']['ok'] and r['verdict']=='pass' and not r['newAxioms']
assert all(d['standardAxioms'] for d in r['declared'])
assert [h['name'].split('Rule30DiagonalReversal.')[1] for h in r['headlines'] if h['ok']] == sys.argv[2:]
print(mod, len(r['headlines']), r['replay']['constants'])
PY
}
check_module Budget Full.clash Full.restartBound Full.charge Full.halfBill Full.peakBill
check_module Excess Full.payExcess Full.expensive Full.blockExcess Full.logExcess
check_module FourLog sevenCap block1564 fourLogAperiodic
check_module FourExcess Full.fourExcess
check_module Splice EastSplice.openAt exchangeSeparation Full.exchangeAperiodic
check_module Graph InnerGraph.exchange Full.graphAperiodic
check_module FirstError firstEastError_iff
check_module Parity fullOfDual Full.dualAtOpen orient_eq Full.fits_iff_parity
check_module Panels Panels.bothOpen Panels.compulsory Panels.equalOpen Panels.same Panels.noThree
