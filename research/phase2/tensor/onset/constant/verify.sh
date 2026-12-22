#!/usr/bin/env bash
# bash verify.sh /path/to/Rule30PrizeKit /path/to/new/output
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
events=$(cd "$here/../../../population/events" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN="$(cat "$kit/lean/lean-toolchain")"
export LEAN_PATH="$PWD"
# Use a fresh private scratch tree. Fill missing dependencies when the kit has
# not been completely built. FRESH=1 builds the import closure from sources.
test ! -e Ruliology || { echo "Use a new output directory" >&2; exit 1; }
if [[ ${FRESH:-0} != 1 && -d "$kit/lean/.lake/build/lib/lean/Ruliology" ]]; then
  cp -R "$kit/lean/.lake/build/lib/lean/Ruliology" .
fi
python3 -I - "$kit/lean" "$here" "$events/Three.lean" "$events/west/West.lean" <<'PY'
import re, subprocess, sys
from pathlib import Path
src, here, three, west = map(Path, sys.argv[1:])
def deps(s):
    for mod in re.findall(r'^(?:public )?import (Ruliology[.][\w.]+)',s.read_text(), re.M):
        out = Path(mod.replace(".", "/") + ".olean")
        if out.exists():
            continue
        path = out.with_suffix(".lean")
        deps(src/path)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes((src/path).read_bytes())
        subprocess.run(["lean", "-o", out, path], check=True, stdout=sys.stderr)
for s in [three, west, *sorted(here.glob("*.lean"))]:
    deps(s)
PY
check() {
  local mod=$1 ns="$2" h
  shift 2
  local names=()
  for h in "$@"; do names+=(--headline "$ns.$h"); done
  if [[ $mod == Rule30EasternCompletions ]]; then
    python3 "$here/assemble.py" > "$mod.lean"
  else
    cp "$here/$mod.lean" .
  fi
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
top=Ruliology.CellularAutomata
check Rule30Settling "$top.Rule30Settling" initial_iff dies_iff two_easts_iff completions changes
check Rule30MortalWest "$top.Rule30Settling" completion_iff enters_iff same_date edge_iff edit_jen
check Rule30ConstantSpectrum "$top.Rule30ConstantSpectrum" least_descent possibilities doubled_test descent spectrum
check Invasion "$top.Rule30ConstantCost" black_point white_point
check Sharp "$top.Rule30ConstantCost" black_one black_tip_exact black_exact white_reach white_exact white_one
check WhiteBound "$top.Rule30ConstantCost" white_upper white_one_upper
cp "$events/Three.lean" "$events/west/West.lean" .
lean -DwarningAsError=true -o Three.olean Three.lean
lean -DwarningAsError=true -o West.olean West.lean
check Wave "$top.Rule30EventWords" original same_start unique_launch reach pair_wave triple_wave all_active active_iff
check Defect "$top.Rule30EventWords" all_delays_sharp first_empty5 pair_delay_sharp
check WaveBasin "$top.Rule30EventWords" wave_descent active_spectrum active_ring_iff active_unique active_excludes_settling
check Combined "$top.Rule30EventWords" four_cases qw_iff
check Rule30EasternCompletions "$top.Rule30Settling" initial_iff two_easts_iff completions completion_iff edge_iff edit_jen
