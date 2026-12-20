#!/usr/bin/env bash
# bash verify.sh BUILT_KIT_CHECKOUT EMPTY_OUTPUT_DIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
cp "$here/Area.lean" .
lean -DwarningAsError=true -o Area.olean Area.lean
leanchecker Area > Area.replay
names=()
for h in advance_total area_shift local_mark mark_tick mark_total area_101 no_isolated_gap; do
   names+=(--headline "Ruliology.CellularAutomata.Rule30Area.$h")
done
for h in persist both reversible_fixed cofinal; do
   names+=(--headline "Ruliology.CellularAutomata.Rule30Film.$h")
done
lean --run "$kit/Check.lean" Area --claim partial "${names[@]}" > Area.log
lean --run "$kit/Check.lean" Area --claim partial --headline Ruliology.CellularAutomata.Rule30Area.noSuchHeadline > control.log 2>&1 || true
python3 -I - <<'PY'
import json, pathlib
for check in ('Area','control'):
    text=pathlib.Path(check+'.log').read_text()
    x=json.loads(text[text.index('{"claim"'):])
    if check=='Area':
        assert x['replay']['ok'] and x['verdict']=='pass' and not x['newAxioms']
        assert all(z['standardAxioms'] for z in x['declared'])
        assert len(x['headlines'])==11 and all(z['ok'] for z in x['headlines'])
        print('Area.lean',len(x['headlines']),'headlines',x['replay']['constants'],'constants, no new axioms')
    else:
        assert x['verdict']=='fail' and x['headlines'][0].get('ok') is None
        print('Missing headline fails as expected')
PY
