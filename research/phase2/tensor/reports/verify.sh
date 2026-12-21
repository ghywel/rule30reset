#!/usr/bin/env bash
# claudeM5 (M313): replay the onset-report module.
# usage: bash verify.sh BUILT_KIT NEW_OUTPUT_DIRECTORY
#   BUILT_KIT  a kit checkout with lean/ built (the verifier's 5fb5915 or kit main)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"; cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
ns=Ruliology.CellularAutomata.Rule30OnsetReports
heads=(read transfer fall two clock_fits onlyLoss last settle local_iff odd_iff one_iff missing
  white_needed sharp_even sharp_odd seed_white seed_east criterion)
cp "$here/OnsetReports.lean" .
lean -DwarningAsError=true -o OnsetReports.olean OnsetReports.lean
leanchecker OnsetReports > OnsetReports.replay
names=(); for h in "${heads[@]}"; do names+=(--headline "$ns.$h"); done
lean --run "$kit/Check.lean" OnsetReports --claim partial "${names[@]}" > OnsetReports.log
python3 -I - "${heads[@]}" <<'PY'
import json, sys
s = open('OnsetReports.log').read()
r = json.loads(s[s.index('{"claim"'):])
assert r['replay']['ok'] and r['verdict'] == 'pass' and not r['newAxioms']
assert [h['name'].split('Rule30OnsetReports.')[1] for h in r['headlines'] if h['ok']] == sys.argv[1:]
print('OnsetReports', len(r['headlines']), 'headlines,', r['replay']['constants'], 'constants, axioms',
      sorted(set(a for h in r['headlines'] for a in h['axioms'])))
PY
ctl=$(lean --run "$kit/Check.lean" OnsetReports --claim partial --headline "$ns.local_iff" --headline "$ns.no_such" 2>&1 || true)
grep -q '"verdict":"fail"' <<<"$ctl" && echo 'missing-headline control fails, as it should'
