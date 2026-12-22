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
cp "$here/../Three.lean" "$here/../west/West.lean" .
lean -DwarningAsError=true -o Three.olean Three.lean
lean -DwarningAsError=true -o West.olean West.lean
# Read the kit's module directly if this is a partial kit build.
dep=Ruliology/CellularAutomata/Rule30BinaryLimits
if [[ ! -f "$kit/lean/.lake/build/lib/lean/$dep.olean" ]]; then
  libs=Ruliology/CellularAutomata
  mkdir -p "$libs"
  for f in "$kit/lean/.lake/build/lib/lean/$libs"/*; do
    [[ -e "$libs/${f##*/}" ]] || ln -s "$f" "$libs/"
  done
  cp "$kit/lean/$dep.lean" "$dep.lean"
  lean -DwarningAsError=true -o "$dep.olean" "$dep.lean"
fi
ns=Ruliology.CellularAutomata.Rule30EventWords
check Pulse "$ns.Pulse" travel pulse
check Choice "$ns.Choice" quiet locked choice first_deadline
check Transfer "$ns.Choice" echoes short_transfer long_transfer
check Compact "$ns.West" completes_iff completes_iff_check completes_iff_factors \
  QWu_of_QW QW_iff_QWu QW_iff_check QW_iff_factors
check Width "$ns.West" Forces.mono widthCheck_iff QW_iff_width widthCheck_lower
check Prefix "$ns.West" clipped_fits clipped_evol clipped_iff quiet_with_east \
  mem_quietStarts quietStarts_nodup quietStarts_length
check Union "$ns.West" survivors_iff survivors_nodup survivors_le tetra_exp \
  survivors_exp survivors_window survivors_ge
