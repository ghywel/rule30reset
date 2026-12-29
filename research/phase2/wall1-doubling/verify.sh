#!/usr/bin/env bash
# Run from research/phase2/wall1-doubling/.
# Builds the imported kit chain from Rule30PrizeKit commit 70ef4af9 in a fresh
# temp copy, compiles Wall1Doubling.lean with -DwarningAsError=true, runs
# leanchecker and Check.lean (all public headlines + missing-headline control).
set -euo pipefail
repo=$(cd ../../../Rule30PrizeKit && pwd -P)
pin=70ef4af981d7036cdf1d96917bff5ab7bcafeaeb
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
kit="$work/kit"
mkdir "$kit" "$work/src"
git -C "$repo" archive "$pin" lean Check.lean | tar -x -C "$kit"
cp Wall1Doubling.lean "$work/src/"
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat "$kit/lean/lean-toolchain")"
echo "kit $pin"
lean --version
(cd "$kit/lean" && lake build \
  Ruliology.CellularAutomata.Rule30ClockReach \
  Ruliology.CellularAutomata.Rule30ZeroWallDiagonals \
  Ruliology.CellularAutomata.Rule30PeriodTwo \
  Ruliology.CellularAutomata.Rule30PeriodTwoCoupled \
  Ruliology.CellularAutomata.Rule30RightPeriods)
export LEAN_PATH=".:$kit/lean/.lake/build/lib/lean"
cd "$work/src"
time lean -DwarningAsError=true -o Wall1Doubling.olean Wall1Doubling.lean
time leanchecker Wall1Doubling
python3 - "$kit/Check.lean" <<'PY'
import json, pathlib, re, subprocess, sys
ns = 'Ruliology.CellularAutomata.Rule30Wall1Doubling'
src = pathlib.Path('Wall1Doubling.lean').read_text()
heads = [ns + '.' + h for h in re.findall(r'^theorem (\w+)', src, re.M)]
print(f"Checking {len(heads)} public headlines:")
for h in heads:
    print(" ", h)
def run_chk(hl):
    p = subprocess.run(
        ['lean', '--run', sys.argv[1], 'Wall1Doubling', '--claim', 'partial',
         *[x for h in hl for x in ('--headline', h)]],
        capture_output=True, text=True)
    if '{"claim"' not in p.stdout:
        print("STDOUT:", p.stdout)
        print("STDERR:", p.stderr)
        sys.exit(1)
    return json.loads(p.stdout[p.stdout.index('{"claim"'):])
r = run_chk(heads)
print("verdict:", r['verdict'], "replay:", r['replay'], "newAxioms:", r['newAxioms'])
assert r['verdict'] == 'pass' and all(h['ok'] for h in r['headlines']) and r['newAxioms'] == []
assert r['replay']['ok']
bad = run_chk([ns + '.missing'])
assert bad['verdict'] == 'fail'
print("missing-headline control:", bad['verdict'])
PY
