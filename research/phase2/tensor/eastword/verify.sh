#!/usr/bin/env bash
# bash verify.sh BUILT_KIT NEW_OUTPUT_DIRECTORY
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
bash "$here/../jumps/verify.sh" "$kit" "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
check() {
  local mod=$1 h
  shift
  local names=()
  for h in "$@"; do names+=(--headline "Ruliology.CellularAutomata.Rule30EastWord.$h"); done
  cp "$here/$mod.lean" .
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker "$mod" > "$mod.replay"
  lean --run "$kit/Check.lean" "$mod" --claim partial "${names[@]}" > "$mod.log"
  python3 -I - "$mod" "$@" <<'PY'
import json, sys
from pathlib import Path
mod = sys.argv[1]
s = Path(mod + '.log').read_text()
r = json.loads(s[s.index('{"claim"'):])
assert r['replay']['ok'] and r['verdict'] == 'pass' and not r['newAxioms']
assert all(d['standardAxioms'] for d in r['declared'])
assert [h['name'].split('Rule30EastWord.')[1] for h in r['headlines'] if h['ok']] == sys.argv[2:]
print(mod, len(r['headlines']), r['replay']['constants'])
PY
}
check Forcing play_trace shielded forced
check Windows excludes silent plateau no_band charged window121 fixed_excludes
check Reading phase gap_of_read equivalence recurrent
check Spatial cone foot prescribe shift recover force_row dense_iff translate force_column late_word
