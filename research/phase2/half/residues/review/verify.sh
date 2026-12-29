#!/usr/bin/env bash
# bash verify.sh BUILT_KIT OUTPUT_DIRECTORY   (the kit with its lean/ folder built by lake)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); kit=$(cd "$1" && pwd); mkdir -p "$2"; cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$kit/lean/.lake/build/lib/lean:$PWD"
ns=Ruliology.CellularAutomata.Rule30TwoTicks; names=()
for h in two_tick_pairing two_tick_deficit two_tick_certified legal_evol three_tick_window three_tick_ambiguity; do names+=(--headline "$ns.$h"); done
cp "$here/TwoTicks.lean" .
lean -DwarningAsError=true -o TwoTicks.olean TwoTicks.lean
leanchecker TwoTicks
lean --run "$kit/Check.lean" TwoTicks --claim partial "${names[@]}" > check.log
lean --run "$kit/Check.lean" TwoTicks --claim partial --headline "$ns.missing_name" > control.log 2>&1 || true
python3 -I - <<'PY'
import json
def read(f):
    t=open(f).read(); return json.loads(t[t.index('{"claim"'):].split("\n")[0])
x,c=read("check.log"),read("control.log")
assert x["verdict"]=="pass" and x["replay"]["ok"] and not x["newAxioms"] and all(h["ok"] for h in x["headlines"])
assert c["verdict"]=="fail"
print("TwoTicks.lean", len(x["headlines"]), "headlines", x["replay"]["constants"], "constants, no new axioms; missing name rejected")
PY
