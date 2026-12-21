#!/usr/bin/env bash
# Run on a built kit with both #765 source files in a separate local directory.
# Usage: bash check-split.sh BUILT_KIT PR765_SOURCES NEW_SCRATCH_DIRECTORY
set -euo pipefail
kit=$(cd "$1" && pwd)
pr=$(cd "$2" && pwd)
src=$(cd "$(dirname "$0")/../tensor" && pwd)
mkdir "$3"
cd "$3"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD"
base=Ruliology/CellularAutomata
python3 - "$kit/lean/.lake/build/lib/lean/Ruliology" <<'PY'
import os, shutil, sys
shutil.copytree(sys.argv[1], 'Ruliology', copy_function=os.symlink,
    ignore=shutil.ignore_patterns('Rule30DiagonalReversal.*', 'Rule30ReversalLags.*'))
PY
cp "$pr"/{Rule30DiagonalReversal,Rule30ReversalLags}.lean "$base"
shasum -a 256 -c <<'HASHES'
5dd9a13e829b97074ec8e716b1c1e17a39a433c665dff5291cac228d60ca7f27  Ruliology/CellularAutomata/Rule30DiagonalReversal.lean
398052351bb6ac243b8d14dd9283c32c4ca657bf451cdb1150f2e68d039057f7  Ruliology/CellularAutomata/Rule30ReversalLags.lean
HASHES

# As in the S49 scope test, use the split module's more general Cap.
sed '/public import/s/Rule30DiagonalReversal$/Rule30ReversalLags/' "$src/growth/Budget.lean" >Budget.lean
sed -e '/public import/s/Rule30DiagonalReversal$/Rule30ReversalLags/' \
    -e 's/,sevenCap per bud,/,sevenCap (d:=P) per bud T (Nat.le_refl _) (by simp) id,/' \
    "$src/s49/release/revision/FourLog.lean" >FourLog.lean
cp "$src"/{growth/Excess,growth/FourExcess,visible/Branches,splits/Splits,forcing/Payment}.lean .
# Reuse the shared History definition in the revised dependencies.
sed -e 's/: Orbit (fun i/: Rule30LateObservation.History (fun i/' \
    -e '/^private theorem cutOrbit /,/^$/s/^  intro i j$/  intro i; funext j/' \
    "$src/visible/Gaps.lean" >Gaps.lean

for mod in "$base"/Rule30{DiagonalReversal,ReversalLags} Budget Excess FourLog FourExcess Branches Gaps Splits Payment; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker "${mod//\//.}" > "$mod.replay"
done
check() {
  local mod=$1 name
  shift
  local args=()
  for name in "$@"; do args+=(--headline "Ruliology.CellularAutomata.Rule30$name"); done
  lean --run "$kit/Check.lean" "$mod" --claim partial "${args[@]}" > "$mod.log"
  python3 -I - "$mod" "$@" <<'PY'
from pathlib import Path
import json, sys
mod=sys.argv[1]
s=Path(mod+'.log').read_text()
r=json.loads(s[s.index('{"claim"'):])
assert r['verdict']=='pass' and r['replay']['ok'] and not r['newAxioms']
assert [h['name'] for h in r['headlines'] if h['ok']]==['Ruliology.CellularAutomata.Rule30'+s for s in sys.argv[2:]]
print(mod, 'passed', len(r['headlines']), 'headlines')
PY
}
check FourExcess DiagonalReversal.Full.fourExcess
check Gaps Branches.compulsoryGap
check Payment Branches.Payment.kraft Branches.Payment.combined Branches.Payment.growth
