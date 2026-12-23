#!/usr/bin/env bash
# bash verify.sh BUILT_KIT_CHECKOUT TEMP_OUTPUT_DIRECTORY
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
cp "$here/../White.lean" "$here/Choice.lean" .
lean -DwarningAsError=true -o White.olean White.lean
lean -DwarningAsError=true -o Choice.olean Choice.lean
leanchecker Choice > Choice.replay
args=()
for h in step transport locks selection third zeroRun stepEarly transportEarly afterChange selectionEarly thirdUpdate afterFall forced; do
    args+=(--headline "Rule30.Paired.Choice.$h")
done
lean --run "$kit/Check.lean" Choice --claim partial "${args[@]}" > Choice.log
python3 -I - "${args[@]}" <<'PY'
import json, sys
from pathlib import Path
text = Path('Choice.log').read_text()
x = json.loads(text[text.index('{"claim"'):])
assert x['verdict'] == 'pass' and x['replay']['ok'] and not x['newAxioms']
assert all(z['standardAxioms'] for z in x['declared'])
assert [z['name'] for z in x['headlines'] if z['ok']] == sys.argv[2::2]
print('Choice.lean', len(x['headlines']), 'headlines',
      x['replay']['constants'], 'constants, no new axioms')
PY
