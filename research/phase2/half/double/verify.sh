#!/usr/bin/env bash
# Use a clean scratch directory. This leaves the built kit untouched.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
lib="$kit/lean/.lake/build/lib/lean"
export LEAN_PATH="$PWD:$lib"
mkdir -p Ruliology/CellularAutomata
for o in "$lib"/Ruliology/CellularAutomata/*; do
    case "${o##*/}" in
      Rule30LiftedSaturation.*|Rule30AppendPairDensity.*) continue ;;
    esac
    ln -sf "$o" Ruliology/CellularAutomata/
done
for mod in Rule30LiftedSaturation Rule30AppendPairDensity; do
    f=Ruliology/CellularAutomata/$mod
    cp "$kit/lean/$f.lean" "$f.lean"
    lean -o "$f.olean" "$f.lean"
    echo "$mod built"
done
cp "$here/StripeTally.lean" .
lean -DwarningAsError=true -o StripeTally.olean StripeTally.lean
leanchecker StripeTally > StripeTally.replay
names=()
for name in inserted one alternate chain accumulated even_interval pair_row pair_total pair_tie; do
  names+=(--headline "Ruliology.CellularAutomata.Rule30StripeTally.$name")
done
lean --run "$kit/Check.lean" StripeTally --claim partial "${names[@]}" > StripeTally.log
python3 -I - <<'PY'
import json
from pathlib import Path
raw=Path('StripeTally.log').read_text()
data=json.loads(raw[raw.index('{"claim"'):])
assert data['replay']['ok'] and data['verdict']=='pass' and not data['newAxioms']
assert all(d['standardAxioms'] for d in data['declared'])
assert len(data['headlines'])==9 and all(h['ok'] for h in data['headlines'])
print('StripeTally.lean',len(data['headlines']),'headlines',data['replay']['constants'],'constants, no new axioms')
PY
