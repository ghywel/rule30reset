#!/usr/bin/env bash
# Run against a built kit checkout containing the original S49 commit.
# Reconstruct the exact original source in a new directory, never in the checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir "$2"
cd "$2"
out=$PWD
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$out"
base=Ruliology/CellularAutomata
ref=fc680a661c7507ccaac806bb9787c053026c90d5
python3 - "$kit/lean/.lake/build/lib/lean/Ruliology" <<'PY'
import os,shutil,sys
shutil.copytree(sys.argv[1], 'Ruliology', copy_function=os.symlink,
                ignore=shutil.ignore_patterns('Rule30DiagonalReversal.*','Rule30ReversalLags.*'))
PY
git -C "$kit" show "$ref:lean/$base/Rule30DiagonalReversal.lean" > "$base/Rule30DiagonalReversal.lean"
test "$(shasum -a 256 "$base/Rule30DiagonalReversal.lean" | cut -d' ' -f1)" = c682afb13101426934d8c3ffc8007f8d919f30208e82d453c629f83da7080e29
lean -DwarningAsError=true -o "$base/Rule30DiagonalReversal.olean" "$base/Rule30DiagonalReversal.lean"
cp "$here"/*.lean "$here"/../growth/{FirstError,Panels,Parity}.lean "$here"/../s49/release/revision/FourLog.lean .
for mod in FirstError Panels Parity FourLog; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
check_module() {
  local mod=$1 h
  shift
  local names=()
  for h in "$@"; do names+=(--headline "Ruliology.CellularAutomata.Rule30DiagonalReversal.$h"); done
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
assert [h['name'].split('Rule30DiagonalReversal.')[1] for h in r['headlines'] if h['ok']] == sys.argv[2:]
print(mod, len(r['headlines']), r['replay']['constants'])
PY
}
check_module Universal Network.refineClock Network.stabilize Network.fill_iff Network.eventually_iff
check_module Chain Network.Joined.turn Network.color Network.Joined.constant Network.obstruction
check_module Pivotal Arrival.hit_iff Arrival.late_iff_limit Arrival.late_iff_prepared Arrival.late_iff_pivotal
check_module Physical Network.persistent_iff Network.physical_test
check_module Direct Network.reverseAt Network.fixedPair Network.phased
check_module Cycle Switches.cyclePair Switches.noClock
check_module Twins Arrival.atOne Arrival.coalesce Arrival.twin_companion Arrival.hit_two Arrival.strictly_more
check_module TwoBack Arrival.twoBack
check_module Merger Arrival.lastBlack Arrival.mergePeriod
check_module Six Six.noFive Six.fitsSeven Six.fitsOther Six.twoClashes Six.onlyTwo Six.fitsEight
check_module Scheduled Network.scheduled_iff
