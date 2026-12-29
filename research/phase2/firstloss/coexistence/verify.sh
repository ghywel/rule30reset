#!/usr/bin/env bash
# Run from research/phase2/firstloss/coexistence/.
# Builds the imported kit chain from Rule30PrizeKit commit 6379d230 in a fresh
# temp copy, compiles divider's QuietClock chain + Coexistence.lean with
# -DwarningAsError=true, runs leanchecker and Check.lean (all public headlines
# + missing-headline control).
set -euo pipefail
repo=$(cd ../../../../Rule30PrizeKit && pwd -P)
pin=6379d23068ef448474afa075fd9c3c71b2ab02c8
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
kit="$work/kit"
mkdir "$kit" "$work/src"
git -C "$repo" archive "$pin" lean Check.lean | tar -x -C "$kit"
cp ../divider/WhiteMasks.lean ../divider/Across.lean ../divider/Merge.lean ../divider/QuietClock.lean "$work/src/"
cp Coexistence.lean "$work/src/"
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat "$kit/lean/lean-toolchain")"
echo "kit $pin"
lean --version
(cd "$kit/lean" && lake build Ruliology.CellularAutomata.Rule30FirstLossBounds)
export LEAN_PATH=".:$kit/lean/.lake/build/lib/lean"
cd "$work/src"
for dep in WhiteMasks Across Merge QuietClock; do
  lean -DwarningAsError=true -o "$dep.olean" "$dep.lean"
done
time lean -DwarningAsError=true -o Coexistence.olean Coexistence.lean
time leanchecker Coexistence
python3 - "$kit/Check.lean" <<'PY'
import json, pathlib, re, subprocess, sys
ns = 'Ruliology.CellularAutomata.Rule30Coexistence'
src = pathlib.Path('Coexistence.lean').read_text()
heads = [ns + '.' + h for h in re.findall(r'^theorem (\w+)', src, re.M)]
print(f"Checking {len(heads)} public headlines:")
for h in heads:
    print(" ", h)
def run_chk(hl):
    p = subprocess.run(
        ['lean', '--run', sys.argv[1], 'Coexistence', '--claim', 'partial',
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
