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
  local mod=$1 ns="$2" h
  shift 2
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
cp "$here/../Three.lean" .
lean -DwarningAsError=true -o Three.olean Three.lean
check West Ruliology.CellularAutomata.Rule30EventWords.West \
  shadow_eq west_decides forbidden_of_check forbidden_iff_check golden odd_three odd_five \
  odd_seven nine five_black_west table11_forbidden table11_minimal certificate three_cells \
  forces_iff_check white_left east_cannot_force east_quiet late_of_QW seed_of_QW \
  no_quiet_tail_of_late no_period_two_of_QW seed_late_of_forces QWu_iff_check QW_of_QWu \
  QW_of_shadow
