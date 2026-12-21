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
  if [[ "$mod" == Rain || "$mod" == Counts ]]; then cp "$here/$mod.lean" .; else cp "$here/../$mod.lean" .; fi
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
check Rain three_iff stripe_iff transfer_iff kept_iff event_iff rain_iff rain_events rain_start evolution_iff rain_lifetime double_iff no_three_starts no_LL bb_iff bb_lived no_BBB bb_deaths
check Counts lost_iff zero_extra one_extra two_or_more split death_site birth_site gap_site crop age_laws seed_laws
lean --run "$kit/Check.lean" Counts --claim partial \
  --headline Ruliology.CellularAutomata.Rule30Counts.noSuchHeadline > control.log 2>&1 || true
python3 -I - <<'PY'
import json
from pathlib import Path
text = Path("control.log").read_text()
x = json.loads(text[text.index('{"claim"'):])
assert x["replay"]["ok"] and x["verdict"] == "fail" and x["headlines"][0].get("ok") is None
print("Missing headline fails as expected")
PY
