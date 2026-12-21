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
ns=Ruliology.CellularAutomata.Rule30EventWords
east="$ns.EastClock"
forecast="$ns.Forecast"
cp "$here/../Three.lean" .
lean -DwarningAsError=true -o Three.olean Three.lean
check Wave "$east" wave_step time_pos
check EastClock "$east" arrival matches_before
check Finish "$ns" first_exit
check WestClock "$forecast" short_run combined before_west
check Predict "$forecast" regular_ok predict_ok seed_forecast
check Mandatory "$ns" compulsory_site no_outer_pair
check Hidden "$ns" hidden_winner
check Reach "$east" reach_sufficient reach_necessary
check Bounds "$east" clock_bounds heard band_east band_east_next finite_bound band_finite seed_east
check Early "$ns" early_bound early_empty
check Parity "$ns" west_birth west_life east_parity west_parity
check Doubles "$ns" double_pair
check Sharp "$ns" double_sharp
check Sided "$ns" either_birth odd_single alternating ten_east twelve_both
check Decode "$ns.Decode" east_ok recover interruptions
check LogGain "$ns.LogGain" no_strip band_bound centre
check MixedGain "$ns.MixedGain" no_strip band_bound centre
check TwoBits "$forecast" two_bits
check Every "$forecast" any_delay
