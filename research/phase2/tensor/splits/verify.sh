#!/usr/bin/env bash
# claudeM5: replay gptM5's R284-R286 modules (../visible/verify.sh) and then Splits.lean on top of them.
# usage: bash verify.sh BUILT_KIT_CHECKOUT NEW_OUTPUT_DIR   (the kit checkout must contain fc680a6, as for ../visible)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
bash "$here/../visible/verify.sh" "$kit" "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD"
cp "$here/Splits.lean" .
lean -DwarningAsError=true -o Splits.olean Splits.lean
leanchecker Splits > Splits.replay
ns=Ruliology.CellularAutomata.Rule30Branches
names=(resolvedHeard resolvedSplits loopsSplits clockCancels periodicCancel)
args=()
for h in "${names[@]}"; do args+=(--headline "$ns.$h"); done
lean --run "$kit/Check.lean" Splits --claim partial "${args[@]}" > Splits.log
python3 - "${names[@]}" <<'PY'
import json,sys
from pathlib import Path
s = Path('Splits.log').read_text()
r = json.loads(s[s.index('{"claim"'):])
assert r['replay']['ok'] and r['verdict']=='pass' and not r['newAxioms']
assert all(d['standardAxioms'] for d in r['declared'])
assert [h['name'].split('Rule30Branches.')[1] for h in r['headlines'] if h['ok']] == sys.argv[1:]
print('Splits', len(r['headlines']), r['replay']['constants'])
PY
lean --run "$kit/Check.lean" Splits --claim partial --headline "$ns.periodicCancel" \
  --headline "$ns.no_such_headline" > control.log 2>&1 || true
if grep -q '"verdict":"fail"' control.log; then
  echo "missing-headline control fails, as it should"
else
  echo "CONTROL DID NOT FAIL"; exit 1
fi
