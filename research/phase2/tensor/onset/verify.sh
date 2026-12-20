#!/usr/bin/env bash
# bash verify.sh BUILT_KIT_CHECKOUT NEW_OUTPUT_DIRECTORY
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
check() {
  local mod=$1 ns=$2 h
  shift 2
  local names=()
  for h in "$@"; do names+=(--headline "Ruliology.CellularAutomata.Rule30$ns.$h"); done
  cp "$here/$mod.lean" .
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker "$mod" > "$mod.replay"
  lean --run "$kit/Check.lean" "$mod" --claim partial "${names[@]}" > "$mod.log"
  python3 - "$mod" "$ns" "$@" <<'PY'
import json,sys
from pathlib import Path
mod,ns=sys.argv[1:3]
s=Path(mod+'.log').read_text()
r=json.loads(s[s.index('{"claim"'):])
assert r['replay']['ok'] and r['verdict']=='pass' and not r['newAxioms']
assert all(d['standardAxioms'] for d in r['declared'])
assert [h['name'].split('Rule30'+ns+'.')[1] for h in r['headlines'] if h['ok']] == sys.argv[3:]
print(mod,len(r['headlines']),r['replay']['constants'])
PY
}
check Last Last bit match_iff boundary quiet mode twice pullback first_iff allLags joint problem
check Cross Last outer twoTests blackEntry eitherEvent
check WestEntry WestEntry exception edit onset aliasPair invisible
check EntryStreams EntryStreams exterior selected correct noReturn fromZero criterion anyPair noThree
check EntryRecovery EntryRecovery east other pin recover late noPair phase
check EntryZero EntryZero three six five both
check Counterfeit Counterfeit oneFree complete imitate singleton truncate sharp
check ConstantExtended ConstantEntry settles black whiteTail criterion allRows
check EntryResidual EntryResidual identity pass_iff close obstruction falls isolated
check Triple EntryResidual triples noTriples
check Wrong Wrong valid orbit passes falseMatch
