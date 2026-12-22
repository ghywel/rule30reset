#!/usr/bin/env bash
# Use main from verify.sh. The portal pin predates the orbit imports.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(cd "$1" && pwd)
cd "$out/main/lean"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
mod=Ruliology.CellularAutomata.Rule30WindowPeriods
lake build Ruliology.CellularAutomata.Rule30Orbit.Returns > "$out/orbit.log"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$out"
cp "$here/Uniform.lean" "$out"
cd "$out"
lean -DwarningAsError=true -o Uniform.olean Uniform.lean
leanchecker Uniform > uniform.replay
lean --run main/Check.lean Uniform --claim partial \
  --headline "$mod.observed_run_uniform" --headline "$mod.eastern_run_uniform" > uniform.check
python3 -I - <<'PY'
import json
from pathlib import Path
s=Path('uniform.check').read_text()
r=json.loads(s[s.index('{"claim"'):].splitlines()[0])
assert r['verdict']=='pass' and r['replay']['ok'] and not r['newAxioms']
assert len(r['headlines'])==2 and all(h['ok'] for h in r['headlines'])
Path('uniform.json').write_text(json.dumps(r,indent=1)+'\n')
print('Two supplementary results passed on kit main.')
PY
