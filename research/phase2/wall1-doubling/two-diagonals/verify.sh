#!/usr/bin/env bash
# Run from research/phase2/wall1-doubling/two-diagonals/.
# Builds the imported kit modules at commit 0577c341 in a temporary copy, compiles
# Wall1Doubling.lean, OneDiagonal.lean, and TwoDiagonals.lean with warnings as
# errors, replays TwoDiagonals with leanchecker, and checks all public headlines
# with a missing-name control.
set -euo pipefail
repo=$(cd ../../../../Rule30PrizeKit && pwd -P)
pin=0577c3411bb33b54fb92ac97b40af6e1656720dc
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
kit="$work/kit"
mkdir "$kit" "$work/src"
git -C "$repo" archive "$pin" lean Check.lean | tar -x -C "$kit"
cp ../Wall1Doubling.lean ../review/OneDiagonal.lean TwoDiagonals.lean "$work/src/"
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat "$kit/lean/lean-toolchain")"
echo "kit $pin, toolchain $ELAN_TOOLCHAIN"
(cd "$kit/lean" && lake build \
  Ruliology.CellularAutomata.Rule30ClockReach \
  Ruliology.CellularAutomata.Rule30ZeroWallDiagonals \
  Ruliology.CellularAutomata.Rule30PeriodTwo \
  Ruliology.CellularAutomata.Rule30PeriodTwoCoupled \
  Ruliology.CellularAutomata.Rule30RightPeriods \
  Ruliology.CellularAutomata.Rule30UndisturbedStarts \
  Ruliology.CellularAutomata.Rule30RayEntropyAndDryCollapse | tail -1)
export LEAN_PATH=".:$kit/lean/.lake/build/lib/lean"
cd "$work/src"
lean -DwarningAsError=true -o Wall1Doubling.olean Wall1Doubling.lean
lean -DwarningAsError=true -o OneDiagonal.olean OneDiagonal.lean
/usr/bin/time -p lean -DwarningAsError=true -o TwoDiagonals.olean TwoDiagonals.lean
echo "all three files compile without warnings"
/usr/bin/time -p leanchecker TwoDiagonals && echo "leanchecker: ok"
python3 - "$kit/Check.lean" <<'PY'
import json, pathlib, re, subprocess, sys
ns = 'Ruliology.CellularAutomata.Rule30TwoDiagonals'
heads = [ns + '.' + h for h in re.findall(r'^theorem (\w+)', pathlib.Path('TwoDiagonals.lean').read_text(), re.M)]
def run(hl):
    p = subprocess.run(['lean', '--run', sys.argv[1], 'TwoDiagonals', '--claim', 'partial',
                        *[x for h in hl for x in ('--headline', h)]], capture_output=True, text=True)
    if '{"claim"' not in p.stdout:
        sys.exit('Check.lean gave no verdict:\n' + p.stdout + p.stderr)
    return json.loads(p.stdout[p.stdout.index('{"claim"'):])
r = run(heads)
assert r['verdict'] == 'pass' and all(h['ok'] for h in r['headlines']) and r['newAxioms'] == [] and r['replay']['ok']
print('Check.lean:', r['verdict'], '| new axioms:', r['newAxioms'], '| constants:', r['replay']['constants'], '| headlines:', len(heads))
for h in heads:
    print('  ', h.split('.')[-1])
bad = run([ns + '.missing'])
assert bad['verdict'] == 'fail'
print('control with a missing name:', bad['verdict'])
PY
