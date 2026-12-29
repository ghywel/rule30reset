#!/usr/bin/env bash
# Run from research/phase2/wall1-doubling/review/.
# Builds the imported kit modules at commit 70ef4af9 in a temporary copy, compiles
# ../Wall1Doubling.lean and OneDiagonal.lean with warnings as errors, replays the
# second with leanchecker, and checks its headlines with a missing-name control.
set -euo pipefail
repo=$(cd ../../../../Rule30PrizeKit && pwd -P)
pin=70ef4af981d7036cdf1d96917bff5ab7bcafeaeb
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
kit="$work/kit"
mkdir "$kit" "$work/src"
git -C "$repo" archive "$pin" lean Check.lean | tar -x -C "$kit"
cp ../Wall1Doubling.lean OneDiagonal.lean "$work/src/"
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat "$kit/lean/lean-toolchain")"
echo "kit $pin, toolchain $ELAN_TOOLCHAIN"
(cd "$kit/lean" && lake build \
  Ruliology.CellularAutomata.Rule30ClockReach \
  Ruliology.CellularAutomata.Rule30ZeroWallDiagonals \
  Ruliology.CellularAutomata.Rule30PeriodTwo \
  Ruliology.CellularAutomata.Rule30PeriodTwoCoupled \
  Ruliology.CellularAutomata.Rule30RightPeriods | tail -1)
export LEAN_PATH=".:$kit/lean/.lake/build/lib/lean"
cd "$work/src"
lean -DwarningAsError=true -o Wall1Doubling.olean Wall1Doubling.lean
lean -DwarningAsError=true -o OneDiagonal.olean OneDiagonal.lean
echo "both files compile without warnings"
leanchecker OneDiagonal && echo "leanchecker: ok"
python3 - "$kit/Check.lean" <<'PY'
import json, pathlib, re, subprocess, sys
ns = 'Ruliology.CellularAutomata.Rule30OneDiagonal'
heads = [ns + '.' + h for h in re.findall(r'^theorem (\w+)', pathlib.Path('OneDiagonal.lean').read_text(), re.M)]
def run(hl):
    p = subprocess.run(['lean', '--run', sys.argv[1], 'OneDiagonal', '--claim', 'partial',
                        *[x for h in hl for x in ('--headline', h)]], capture_output=True, text=True)
    if '{"claim"' not in p.stdout:
        sys.exit('Check.lean gave no verdict:\n' + p.stdout + p.stderr)
    return json.loads(p.stdout[p.stdout.index('{"claim"'):])
r = run(heads)
assert r['verdict'] == 'pass' and all(h['ok'] for h in r['headlines']) and r['newAxioms'] == [] and r['replay']['ok']
print('Check.lean:', r['verdict'], '| new axioms:', r['newAxioms'], '| headlines:', len(heads))
for h in heads:
    print('  ', h.split('.')[-1])
bad = run([ns + '.missing'])
assert bad['verdict'] == 'fail'
print('control with a missing name:', bad['verdict'])
PY
