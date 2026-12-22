#!/usr/bin/env bash
# Pass the kit clone from revision/verify.sh, with the revised Rule30Quiet built.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
kit=$(cd "$1" && pwd)
cmp "$kit/lean/Ruliology/CellularAutomata/Rule30Quiet.lean" "$here/../revision/Rule30Quiet.lean"
mkdir "$2"
out=$(cd "$2" && pwd)
export LEAN_PATH="$kit/lean/.lake/build/lib/lean"
cd "$kit/lean"
mod=Ruliology.CellularAutomata.Rule30WindowPeriods
dst=Ruliology/CellularAutomata/Rule30WindowPeriods
test ! -e "$dst.lean"
cp "$here/Rule30WindowPeriods.lean" "$dst.lean"
lean -DwarningAsError=true -o "$LEAN_PATH/$dst.olean" "$dst.lean"
leanchecker "$mod"
flags=()
for n in moving_periods moving_periods_sharp observed_run_of_settled observed_run_any observed_run eastern_run;do
  flags+=(--headline "$mod.$n")
done
lean --run "$kit/Check.lean" "$mod" --claim partial "${flags[@]}" > "$out/check.log"
python3 -I - "$out/check.log" <<'PY'
import sys,json
from pathlib import Path
p=Path(sys.argv[1])
s=p.read_text()
r=json.loads(s[s.index('{"claim"'):].splitlines()[0])
assert r['importsStatements'] and r['replay']['ok'] and r['verdict']=='pass' and not r['newAxioms']
assert len(r['headlines'])==6 and all(h['ok'] for h in r['headlines'])
p.with_suffix('.json').write_text(json.dumps(r,indent=1)+'\n')
print('Six variable-period claims pass on', r['replay']['constants'],'constants.')
PY
