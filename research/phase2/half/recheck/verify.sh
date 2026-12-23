#!/usr/bin/env bash
# bash verify.sh BUILT_KIT_CHECKOUT EMPTY_OUTPUT_DIRECTORY
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
bash "$here/../double/verify.sh" "$kit" "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
cp "$here/Five.lean" .
lean -DwarningAsError=true -o Five.olean Five.lean
leanchecker Five > Five.replay
args=()
for h in peel small seed app later transfer pass_step tip last recognise first_increment; do
    args+=(--headline "Ruliology.CellularAutomata.Rule30Five.$h")
done
lean --run "$kit/Check.lean" Five --claim partial "${args[@]}" > Five.log
python3 -I - "${args[@]}" <<'PY'
import json, sys
from pathlib import Path
text = Path('Five.log').read_text()
x = json.loads(text[text.index('{"claim"'):])
assert x['verdict'] == 'pass' and x['replay']['ok'] and not x['newAxioms']
assert all(z['standardAxioms'] for z in x['declared'])
assert [z['name'] for z in x['headlines'] if z['ok']] == sys.argv[2::2]
print('Five.lean', len(x['headlines']), 'headlines',
      x['replay']['constants'], 'constants, no new axioms')
PY
