#!/usr/bin/env bash
# bash verify.sh BUILT_KIT_CHECKOUT NEW_OUTPUT_DIRECTORY
# Compiles gptM5's Last, EntryStreams and EntryResidual from ../onset, then
# M306 and this block with warnings as errors, replays each with
# leanchecker, checks every headline with the kit's Check.lean and confirms
# that a missing headline fails.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
for mod in Last EntryStreams EntryResidual; do
  cp "$here/../onset/$mod.lean" .
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
check() {
  local mod=$1 ns=$2 h
  shift 2
  local names=()
  for h in "$@"; do names+=(--headline "Ruliology.CellularAutomata.Rule30$ns.$h"); done
  case "$mod" in
    Disappear|FalsePass) cp "$here/../entrance/$mod.lean" . ;;
    *) cp "$here/$mod.lean" . ;;
  esac
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker "$mod" > "$mod.replay"
  lean --run "$kit/Check.lean" "$mod" --claim partial "${names[@]}" > "$mod.log"
  python3 -I - "$mod" "$ns" "$@" <<'PY'
import json, sys
from pathlib import Path
mod, ns = sys.argv[1:3]
s = Path(mod + '.log').read_text()
r = json.loads(s[s.index('{"claim"'):])
assert r['replay']['ok'] and r['verdict'] == 'pass' and not r['newAxioms']
assert all(d['standardAxioms'] for d in r['declared'])
assert [h['name'].split('Rule30' + ns + '.')[1] for h in r['headlines'] if h['ok']] == sys.argv[3:]
print(mod, len(r['headlines']), r['replay']['constants'])
PY
}
check Disappear Disappear ones_congr ones_tail sharpWord short lastWord entry_iff back \
  pure_of_recur excluded pure_white problem1_of_recurrence
check FalsePass FalsePass fib_pass white_beside_black run_passes fib_011
check Jump Jump read transfer split stretch two pinned fall across onlyLoss last settle local_iff criterion
check Odd Jump ends exception odd_iff
check Returns Jump missing pure
check FalseLimit FalseLimit marker_unique false_limit two_markers
check FibLimit FibLimit no_marker_fib long_fib fib_shape
check SharpPass SharpPass eligible six
check BirthTen BirthTen gates project five tenth birth anniversary sharp
check GapFive GapFive scan_check readscan encounter counter gap_of_state automaton break12 deadline
check Seven GapFive readMarker marker_deadline covers triples_deadline no111 seven
check FiniteGap GapFive five_in_window physical_marker alternative
check Reset ResetWindow reset inside double_of_wrong exact_of_alt
check Four GapFive nine_deadline nine_or_ten four_even tenth
lean --run "$kit/Check.lean" Jump --claim partial \
  --headline Ruliology.CellularAutomata.Rule30Jump.noSuchName > control.log 2>&1 || true
python3 -I - <<'PY'
import json
from pathlib import Path
s = Path('control.log').read_text()
r = json.loads(s[s.index('{"claim"'):])
assert r['replay']['ok'] and r['verdict'] == 'fail', 'control did not fail'
assert [h.get('ok') for h in r['headlines']] == [None], 'control found the missing name'
PY
echo 'missing-headline control fails, as it should'
