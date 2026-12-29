#!/usr/bin/env bash
# Run from this directory. Build only the imported kit chain in a fresh copy.
set -euo pipefail
repo=$(cd ../../../../Rule30PrizeKit && pwd -P)
pin=6379d23068ef448474afa075fd9c3c71b2ab02c8
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
kit="$work/kit"
mkdir "$kit" "$work/src"
git -C "$repo" archive "$pin" lean Check.lean | tar -x -C "$kit"
cp WhiteMasks.lean RunTable.lean RunCatch.lean Across.lean Merge.lean QuietClock.lean Trail.lean Frontier.lean "$work/src/"
export ELAN_TOOLCHAIN="$(cat "$kit/lean/lean-toolchain")"
echo "kit $pin"
lean --version
(cd "$kit/lean" && lake build Ruliology.CellularAutomata.Rule30FirstLossBounds)
export LEAN_PATH=".:$kit/lean/.lake/build/lib/lean"
cd "$work/src"
python3 - "$kit/Check.lean" <<'PY'
import json, pathlib, re, subprocess, sys
ns='Ruliology.CellularAutomata.Rule30WhiteMasks'
for module in ('WhiteMasks','RunTable','RunCatch','Across','Merge','QuietClock','Trail','Frontier'):
    src=pathlib.Path(module+'.lean')
    subprocess.run(['lean','-DwarningAsError=true','-o',module+'.olean',str(src)],check=True)
    subprocess.run(['leanchecker',module],check=True)
    heads=[ns+'.'+h for h in re.findall(r'^theorem (\w+)',src.read_text(),re.M)]
    if module=='Trail': heads[:2]=[ns+'.Visits.positive',ns+'.Visits.seen']
    def check(heads):
        p=subprocess.run(['lean','--run',sys.argv[1],module,'--claim','partial',*[x for h in heads for x in ('--headline',h)]],capture_output=True,text=True)
        return json.loads(p.stdout[p.stdout.index('{"claim"'):])
    r=check(heads)
    assert r['verdict']=='pass' and all(h['ok'] for h in r['headlines']) and r['newAxioms']==[]
    assert r['replay']['ok']
    bad=check([ns+'.missing'])
    assert bad['verdict']=='fail'
    print(module,len(heads),'headlines',r['replay'],'new axioms',r['newAxioms'],'missing control',bad['verdict'],flush=True)
PY
