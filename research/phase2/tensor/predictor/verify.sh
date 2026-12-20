#!/usr/bin/env bash
# claudeM5: replay the earlier private modules (../forcing/verify.sh) and then Predictor.lean.
# usage: bash verify.sh BUILT_KIT_CHECKOUT NEW_OUTPUT_DIR   (the kit checkout must contain fc680a6)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
bash "$here/../forcing/verify.sh" "$kit" "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD"
cp "$here/Predictor.lean" .
lean -DwarningAsError=true -o Predictor.olean Predictor.lean
leanchecker Predictor > Predictor.replay
ns=Ruliology.CellularAutomata.Rule30Branches.Predictor
names=(recurrent predictor clockBounded localNoPredictor noPredictor noPredictorFaces
       predictorCancels silentPredictor recurrentPredictor predictorSlaving)
args=()
for h in "${names[@]}"; do args+=(--headline "$ns.$h"); done
lean --run "$kit/Check.lean" Predictor --claim partial "${args[@]}" > Predictor.log
python3 - "${names[@]}" <<'PY'
import json,sys
from pathlib import Path
s = Path('Predictor.log').read_text()
r = json.loads(s[s.index('{"claim"'):])
assert r['replay']['ok'] and r['verdict']=='pass' and not r['newAxioms']
assert all(d['standardAxioms'] for d in r['declared'])
assert [h['name'].split('Rule30Branches.Predictor.')[1] for h in r['headlines'] if h['ok']] == sys.argv[1:]
print('Predictor', len(r['headlines']), r['replay']['constants'])
PY
lean --run "$kit/Check.lean" Predictor --claim partial --headline "$ns.predictor" \
  --headline "$ns.no_such_headline" > control.log 2>&1 || true
if grep -q '"verdict":"fail"' control.log; then
  echo "missing-headline control fails, as it should"
else
  echo "CONTROL DID NOT FAIL"; exit 1
fi
