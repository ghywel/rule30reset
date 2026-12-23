#!/usr/bin/env bash
# bash verify.sh BUILT_KIT_CHECKOUT TEMP_OUTPUT_DIRECTORY
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
cp "$here/ClockReach.lean" .
lean -DwarningAsError=true -o ClockReach.olean ClockReach.lean
leanchecker ClockReach > ClockReach.replay
args=()
for h in cross stripe_stop quick_slab forbidden_row white_run_of_pair white_run_of_return forced_disagreement advance gap28 boundary run_at geometric run_log every_column seed_log; do
    args+=(--headline "Ruliology.CellularAutomata.Rule30ClockReach.$h")
done
lean --run "$kit/Check.lean" ClockReach --claim partial "${args[@]}" > ClockReach.log
python3 -I - "${args[@]}" <<'PY'
import json, sys
from pathlib import Path
text = Path('ClockReach.log').read_text()
x = json.loads(text[text.index('{"claim"'):])
assert x['verdict'] == 'pass' and x['replay']['ok'] and not x['newAxioms']
assert all(z['standardAxioms'] for z in x['declared'])
assert [z['name'] for z in x['headlines'] if z['ok']] == sys.argv[2::2]
print('ClockReach.lean', len(x['headlines']), 'headlines',
      x['replay']['constants'], 'constants, no new axioms')
PY
