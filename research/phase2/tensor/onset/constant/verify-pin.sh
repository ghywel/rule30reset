#!/usr/bin/env bash
# bash verify-pin.sh KIT_GIT NEW_OUTPUT
# Build all dependencies at the verifier commit, without altering the kit.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
pin=5fb591588cfa869bfdc47946799b5ddd70a903d1
mkdir -p "$2"
cd "$2"
test ! -e Ruliology && test ! -e inputs || { echo "Use a new output directory" >&2; exit 1; }
mkdir inputs
git -C "$kit" archive "$pin" lean/Ruliology Check.lean lean/lean-toolchain | tar -xf - -C inputs
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN="$(cat inputs/lean/lean-toolchain)"
export LEAN_PATH="$PWD"
python3 "$here/portal.py" "$kit" > Rule30Submission.lean
python3 -I - <<'PY'
import re, subprocess
from pathlib import Path
def deps(s):
    for mod in re.findall(r'^(?:public )?import (Ruliology[.][\w.]+)', s.read_text(), re.M):
        out = Path(mod.replace(".", "/") + ".olean")
        if out.exists():
            continue
        path = out.with_suffix(".lean")
        deps(Path("inputs/lean") / path)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes((Path("inputs/lean")/path).read_bytes())
        subprocess.run(["lean", "-o", out, path], check=True)
deps(Path("Rule30Submission.lean"))
PY
lean -DwarningAsError=true -o Rule30Submission.olean Rule30Submission.lean
leanchecker Rule30Submission > Rule30Submission.replay
names=()
for n in initial_iff two_easts_iff completions completion_iff edge_iff edit_jen; do
  names+=(--headline "Ruliology.CellularAutomata.Rule30Settling.$n")
done
lean --run inputs/Check.lean Rule30Submission --claim partial "${names[@]}" > Rule30Submission.log
python3 -I - "${names[@]}" <<'PY'
import json, sys
from pathlib import Path
s = Path('Rule30Submission.log').read_text()
d = json.loads(s[s.index('{"claim"'):])
assert d['verdict']=='pass' and d['replay']['ok'] and not d['newAxioms']
assert all(x['standardAxioms'] for x in d['declared'])
assert [x['name'] for x in d['headlines'] if x['ok']] == sys.argv[2::2]
print('Rule30Submission.lean', len(d['headlines']), 'headlines',
      d['replay']['constants'], 'constants, no new axioms')
PY
shasum -a 256 Rule30Submission.lean
research="$here/../../.."
for stk in 8192 4096; do
  lean --tstack="$stk" --run "$research/borrowed/s37/claudeM5_deep_scan.lean" Rule30Submission 0 > "scan$stk"
  tail -1 "scan$stk"
done
lean --run "$research/representation/s45/assembly/claudeM5_core_closure.lean" Rule30Submission > closure
head -8 closure
lean --run inputs/Check.lean Rule30Submission --claim partial --headline "${names[1]}" \
  --headline Rule30Submission.missing > negative || true
grep -q '"verdict":"fail"' negative
echo "Negative control detected a missing headline."
