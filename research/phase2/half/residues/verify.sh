#!/usr/bin/env bash
# bash verify.sh KIT_CHECKOUT OUTPUT_DIRECTORY
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD"
base=Ruliology/CellularAutomata
mkdir -p "$base"
for module in Rule30Jen Rule30Prize; do
  cp "$kit/lean/$base/$module.lean" "$base"
  lean -o "$base/$module.olean" "$base/$module.lean"
done
check() {
  local mod=$1 ns="Ruliology.CellularAutomata.Rule30$1" h
  shift
  local names=()
  for h in "$@"; do names+=(--headline "$ns.$h"); done
  cp "$here/$mod.lean" .
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker "$mod" > "$mod.replay"
  lean --run "$kit/Check.lean" "$mod" --claim partial "${names[@]}" > "$mod.log"
  python3 -I - "$mod" "$ns" "$@" <<'PY'
import json, sys
from pathlib import Path
mod, ns = sys.argv[1:3]
text = Path(mod + ".log").read_text()
x = json.loads(text[text.index('{"claim"'):])
assert x["replay"]["ok"] and x["verdict"] == "pass" and not x["newAxioms"]
assert all(z["standardAxioms"] for z in x["declared"])
assert [z["name"] for z in x["headlines"] if z["ok"]] == [ns+"."+h for h in sys.argv[3:]]
print(mod+".lean", len(x["headlines"]), "headlines",
      x["replay"]["constants"], "constants, no new axioms")
PY
}
check Return table first inject charge balanced rigidity
check Wall boundary cut atStep beyond finite events checked extend actual every
lean --run "$kit/Check.lean" Return --claim partial \
  --headline Ruliology.CellularAutomata.Rule30Return.missing > control.log 2>&1 || true
python3 -I - <<'PY'
import json
from pathlib import Path
s=Path('control.log').read_text()
j=json.loads(s[s.index('{"claim"'):])
assert j["replay"]["ok"] and j["verdict"]=="fail" and j["headlines"][0].get("ok") is None
print("Control with missing headline rejected")
PY
