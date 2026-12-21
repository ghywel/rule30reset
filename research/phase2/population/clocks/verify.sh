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
    Census|Twins) cp "$here/../$mod.lean" . ;;
    *) cp "$here/$mod.lean" . ;;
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
check Twins twins_iff evolution_iff pair_persists extra_two twin_lifetime gap_lifetime seed_twins
check Clocks colour decrement unique inherit_west east_birth local_correct tick_correct black_decrements scan_correct encode_correct run_correct start_correct clip_local bounded_run clip_scan clipped_correct seed_correct seed_cell needs_west needs_east
check After shorter step_back phase_step west_at_death after_death east_at_death long_return eight_not_enough
check Events flip rule210 legal_count legal_iff local_correct intertwine tick_correct run_correct initial seed_correct seed_flip inverse recover_correct ambiguity eastward determined unique_tail unique_mask
lean --run "$kit/Check.lean" Events --claim partial \
  --headline Ruliology.CellularAutomata.Rule30Events.noSuchHeadline > control.log 2>&1 || true
python3 -I - <<'PY'
import json
from pathlib import Path
text = Path("control.log").read_text()
x = json.loads(text[text.index('{"claim"'):])
assert x["replay"]["ok"] and x["verdict"] == "fail" and x["headlines"][0].get("ok") is None
print("Missing headline fails as expected")
PY
