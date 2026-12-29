#!/bin/sh
# KIT = the lean/ folder of a built kit that has Rule30BulkDensityPrices (kit PR #862). Lean 4.35.0 on PATH.
set -e
here=$(cd "$(dirname "$0")" && pwd); w=$(mktemp -d); lib=$KIT/.lake/build/lib/lean
python3 - "$here/../Rule30WhiteRunAlgebra.lean" "$w/WRA.lean" <<'EOP'
import sys
s=open(sys.argv[1]).read(); n='Ruliology.CellularAutomata.Rule30WhiteRunAlgebra'
s=s.replace('private theorem','theorem').replace('private def','def').replace('namespace '+n,'namespace WRA').replace('end '+n,'end WRA')
open(sys.argv[2],'w').write(s.replace('open Rule30Realization','open Ruliology.CellularAutomata\nopen Rule30Realization',1))
EOP
cp "$here/WhiteRunPrice.lean" "$here/FiveWhites.lean" "$w"; cd "$w"; export LEAN_PATH=$lib:$w
lean -DwarningAsError=true -o WRA.olean WRA.lean
for m in WhiteRunPrice FiveWhites; do lean -DwarningAsError=true -o $m.olean $m.lean & done; wait
for m in WhiteRunPrice FiveWhites; do leanchecker $m && echo "leanchecker $m: exit 0"; done
