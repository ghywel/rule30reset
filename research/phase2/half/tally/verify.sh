#!/usr/bin/env bash
# bash verify.sh BUILT_KIT_CHECKOUT OUTPUT_DIRECTORY
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
check() {
  local mod=$1 ns="Ruliology.CellularAutomata.Rule30$1" h
  shift
  local names=()
  for h in "$@"; do names+=(--headline "$ns.$h"); done
  case "$mod" in
    Census) cp "$here/../../population/Census.lean" . ;;
    Spacing) cp "$here/../../population/spacing/Spacing.lean" . ;;
    Tally) cp "$here/Tally.lean" . ;;
    *) exit 1 ;;
  esac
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
check Census child_support events survives birth_split left_balance right_balance census seed_padded seed_census
check Spacing rebuild advance pair_count crop balances seed
check Tally east_edge word_inside trim pair step square paired tie odd tie_iff no_preservation
lean --run "$kit/Check.lean" Tally --claim partial \
  --headline Ruliology.CellularAutomata.Rule30Tally.noSuchHeadline > control.log 2>&1 || true
python3 -I - <<'PY'
import json
from pathlib import Path
text = Path("control.log").read_text()
x = json.loads(text[text.index('{"claim"'):])
assert x["replay"]["ok"] and x["verdict"] == "fail" and x["headlines"][0].get("ok") is None
print("Missing headline fails as expected")
PY
