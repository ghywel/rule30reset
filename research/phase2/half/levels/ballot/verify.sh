#!/usr/bin/env bash
# Supply a built Rule30PrizeKit and a new output directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
cp "$here/../LeadReturns.lean" "$here/BallotReturns.lean" .
check_module() {
  local mod=$1 ns=$2
  shift 2
  local opts=()
  for h in "$@"; do opts+=(--headline "Ruliology.CellularAutomata.$ns.$h"); done
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker "$mod" > "$mod.check"
  lean --run "$kit/Check.lean" "$mod" --claim partial "${opts[@]}" > "$mod.json"
  lean --run "$kit/Check.lean" "$mod" --claim partial --headline "Ruliology.CellularAutomata.$ns.missing" > "$mod.bad" 2>/dev/null || true
  python3 -I - "$mod" "$ns" "$@" <<'PY'
import json,sys
from pathlib import Path
m,ns=sys.argv[1:3]
def read(ext):
    s=Path(m+ext).read_text()
    return json.loads(s[s.index('{"claim"'):])
r=read(".json")
assert r['verdict']=='pass' and r['replay']['ok'] and not r['newAxioms']
assert all(d['standardAxioms'] for d in r['declared'])
assert [d['name'] for d in r['headlines'] if d['ok']]==['Ruliology.CellularAutomata.'+ns+'.'+h for h in sys.argv[3:]]
assert read(".bad")["verdict"]=="fail"
print(m, len(r['headlines']), 'headlines,',r['replay']['constants'],'constants, standard axioms only, leanchecker passed, missing name rejected')
PY
}
check_module LeadReturns LeadReturns slide_iff locked_iff onset tie_phase wheel_three ends_differ cost no_short_period problem1_of_returns
check_module BallotReturns BallotReturns depart arrive link anywhere late separate_iff problem1_of_separate permanent record high wins_force wins_iff problem1_of_wins height_iff duration problem1_of_swings
bash "$here/codebook.sh" "$kit"
cp "$here/SixTicks.lean" .
check_module Codebook Rule30TemporalPairs.BallotCodes described described_bounded
check_module SixTicks BallotReturns four_lock six seed_control sharp five_by
