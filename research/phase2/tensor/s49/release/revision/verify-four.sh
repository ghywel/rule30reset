#!/usr/bin/env bash
# Usage: bash verify-four.sh MAIN_KIT CHECKED_OUTPUT_OF_VERIFY
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
dir=$(cd "$2" && pwd)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
unset LEAN_PATH
cd "$kit/lean"
lake build Ruliology.CellularAutomata.Rule30SevenCellChannel
mkdir -p "$dir/four"
cp -R .lake/build/lib/lean/Ruliology "$dir/four/"
cd "$dir/four"
cp "$here/FourLog.lean" .
p=Ruliology/CellularAutomata/Rule30DiagonalReversal
cp "$dir/Rule30DiagonalReversal.lean" "$p.lean"
export LEAN_PATH="$PWD"
lean -j1 -DwarningAsError=true -o "$p.olean" "$p.lean"
lean -DwarningAsError=true -o FourLog.olean FourLog.lean
leanchecker FourLog
args=()
for t in sevenCap sevenLogAperiodic block1564 fourLogAperiodic Full.fourLogFreeLabelsAperiodic EastSearch.fourLogFlag; do
  args+=(--headline "Ruliology.CellularAutomata.Rule30DiagonalReversal.$t")
done
lean --run "$kit/Check.lean" FourLog --claim partial "${args[@]}" > four.log
python3 - <<'PY'
import json
s=open("four.log").read()
r=json.loads(s[s.index('{"claim"'):])
assert r["verdict"]=="pass" and not r["newAxioms"] and r["replay"]["ok"]
assert len(r['headlines'])==6 and all(t['ok'] for t in r['headlines'])
print(r["verdict"],r["replay"]["constants"],len(r["headlines"]),r["newAxioms"])
PY
