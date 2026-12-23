#!/usr/bin/env bash
# bash verify.sh BUILT_KIT_CHECKOUT TEMP_OUTPUT_DIRECTORY
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
cp "$here/Jumps.lean" .
lean -DwarningAsError=true -o Jumps.olean Jumps.lean
leanchecker Jumps > Jumps.replay
args=()
for h in scan_read scan_write necessary sufficient jump_iff code_unique origin_unique three_origins sharp parser jump_runs_iff row_step rewind history_unique forced_five; do
    args+=(--headline "Rule30.Paired.Jumps.$h")
done
lean --run "$kit/Check.lean" Jumps --claim partial "${args[@]}" > Jumps.log
python3 -I - "${args[@]}" <<'PY'
import json, sys
from pathlib import Path
text = Path('Jumps.log').read_text()
x = json.loads(text[text.index('{"claim"'):])
assert x['verdict'] == 'pass' and x['replay']['ok'] and not x['newAxioms']
assert all(z['standardAxioms'] for z in x['declared'])
assert [z['name'] for z in x['headlines'] if z['ok']] == sys.argv[2::2]
print('Jumps.lean', len(x['headlines']), 'headlines',
      x['replay']['constants'], 'constants, no new axioms')
PY
