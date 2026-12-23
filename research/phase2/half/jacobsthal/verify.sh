#!/usr/bin/env bash
# bash verify.sh BUILT_KIT_CHECKOUT EMPTY_OUTPUT_DIRECTORY
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
bash "$here/../recheck/verify.sh" "$kit" "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
cp "$here/Jacobsthal.lean" .
lean -DwarningAsError=true -o Jacobsthal.olean Jacobsthal.lean
leanchecker Jacobsthal > Jacobsthal.replay
args=()
for h in form recJ modJ append build unique five_iff phase next recurrence spacing common doubling seedLow exact_index; do
    args+=(--headline "Ruliology.CellularAutomata.Rule30Jacobsthal.$h")
done
lean --run "$kit/Check.lean" Jacobsthal --claim partial "${args[@]}" > Jacobsthal.log
python3 -I - "${args[@]}" <<'PY'
import json, sys
from pathlib import Path
text = Path('Jacobsthal.log').read_text()
x = json.loads(text[text.index('{"claim"'):])
assert x['verdict'] == 'pass' and x['replay']['ok'] and not x['newAxioms']
assert all(z['standardAxioms'] for z in x['declared'])
assert [z['name'] for z in x['headlines'] if z['ok']] == sys.argv[2::2]
print('Jacobsthal.lean', len(x['headlines']), 'headlines',
      x['replay']['constants'], 'constants, no new axioms')
PY
