#!/usr/bin/env bash
# Replay the original S49 source and its private continuations in a fresh directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
bash "$here/../predictor/verify.sh" "$kit" "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD"
cp "$here"/{Components,Growing,Exclusion,Interval,Shift}.lean .
check_module() {
  local mod=$1 h
  shift
  local names=()
  for h in "$@"; do names+=(--headline "Ruliology.CellularAutomata.Rule30Branches.$h"); done
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker "$mod" > "$mod.replay"
  lean --run "$kit/Check.lean" "$mod" --claim partial "${names[@]}" > "$mod.log"
  python3 - "$mod" "$@" <<'PY'
import json,sys
from pathlib import Path
mod = sys.argv[1]
s = Path(mod + '.log').read_text()
r = json.loads(s[s.index('{"claim"'):])
assert r['replay']['ok'] and r['verdict']=='pass' and not r['newAxioms']
assert all(d['standardAxioms'] for d in r['declared'])
assert [h['name'].split('Rule30Branches.')[1] for h in r['headlines'] if h['ok']] == sys.argv[2:]
print(mod, len(r['headlines']), r['replay']['constants'])
PY
}
check_module Components Components.component Components.finiteBlock Components.criterion Components.direct Components.delayed Components.pairExcludes Components.fixedStar
check_module Growing Growing.takeStep Growing.infinite
check_module Exclusion Exclusion.inheritPrediction Exclusion.immediate Exclusion.child Exclusion.forced Exclusion.black Exclusion.shorter
check_module Interval Interval.shrink Interval.expand Interval.interval Interval.outer
check_module Shift Shift.window Shift.move Shift.deadline
