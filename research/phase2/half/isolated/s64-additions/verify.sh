#!/usr/bin/env bash
# Use the checked-out kit, or pass its root. An optional second argument is a
# prepared Lean build directory containing .lake/build/lib/lean for the same kit.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:-$here/../../../../../Rule30PrizeKit}" && pwd)
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN=$(cat "$kit/lean/lean-toolchain")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ $# -ge 2 ]]; then
  deps=$(cd "$2" && pwd)
  for name in Rule30DensityControl Rule30GapBirthArrival; do
    cmp "$kit/lean/Ruliology/CellularAutomata/$name.lean" "$deps/Ruliology/CellularAutomata/$name.lean"
  done
else
  deps="$tmp/deps"
  mkdir "$deps"
  cp -R "$kit/lean"/{Ruliology,lakefile.toml,lean-toolchain} "$deps/"
  (cd "$deps" && lake build Ruliology.CellularAutomata.Rule30DensityControl \
    Ruliology.CellularAutomata.Rule30GapBirthArrival) >"$tmp/deps.log"
fi
printf 'Kit %s, %s\n' "$(git -C "$kit" rev-parse --short HEAD)" "$ELAN_TOOLCHAIN"
export LEAN_PATH="$deps/.lake/build/lib/lean:."
ns=Rule30ColumnControl
check_module() {
  local m=$1
  shift
  local opts=()
  for h in "$@"; do opts+=(--headline "$ns.$h"); done
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" || { cat "$m.log"; return 1; }
  leanchecker "$m"
  lean --run "$kit/Check.lean" "$m" --claim partial "${opts[@]}" > "$m.json"
  lean --run "$kit/Check.lean" "$m" --claim partial --headline "$ns.noSuchHeadline" > "$m.bad" 2>/dev/null || true
  python3 -I - "$m" "$ns" "$@" <<'PY'
import json
import sys
from pathlib import Path
m, ns = sys.argv[1:3]
def read(ext):
    s = Path(m+ext).read_text()
    return json.loads(s[s.index('{"claim"'):])
r = read(".json")
assert r["verdict"] == "pass" and r["replay"]["ok"] and not r["newAxioms"]
assert all(d["standardAxioms"] for d in r["declared"])
assert [d["name"] for d in r["headlines"] if d["ok"]] == [ns+"."+h for h in sys.argv[3:]]
assert read(".bad")["verdict"] == "fail"
print(m, "·", r["replay"]["constants"], "constants ·", ", ".join(sys.argv[3:]))
PY
}
mkdir "$tmp/original" "$tmp/extended"
cd "$tmp/original"
cp "$here/../review/ColumnControl.lean" .
echo 'M366 as supplied'
check_module ColumnControl control follow_alone isolated restless stages everywhere
cd "$tmp/extended"
cp "$here"/*.lean .
echo 'Proposed replacement and independent extensions'
check_module ColumnControl controlWeighted control soloScale_eq follow_alone isolated restless stages everywhere
check_module LeadCurves trackCurves
check_module Swings swingTimes oscillating
check_module Returns lead_count half_of_lead allReturns
check_module Channel channels channel_separation
echo 'Assembled eight-theorem core in the kit namespace'
python3 "$here/assemble.py" > Rule30ColumnControl.lean
ns=Ruliology.CellularAutomata.Rule30ColumnControl
check_module Rule30ColumnControl controlWeighted control follow_alone isolated restless stages everywhere trackCurves
echo 'All passed leanchecker and Check.lean as partial claims. Standard axioms only. All missing-name controls rejected.'
python3 "$here/check_gate.py"
