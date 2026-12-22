#!/usr/bin/env bash
# Usage: bash replay.sh /path/to/built/Rule30PrizeKit /new/work/directory
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
echo "a09df4f5d2cde3dd7ebda822a9026fbfb3d7d23cfb209905631e5eef8f6e420c  $src/check.py" | shasum -a 256 -c - >/dev/null
python3 -I "$src/check.py" > check.txt
diff -u "$src/check.txt" check.txt
echo 'Finite controls agree'
# A separate packed-word implementation checks the temporal rates.
python3 -I - <<'PY'
def advance(row):
    west=(row>>1)|((row&1)<<15)
    east=((row<<1)&65535)|(row>>15)
    return west^(row|east)
for a,b,period,heads in [(0b1001001010011110,11,6016,3040),(0b1011011010000110,25,40,20)]:
    seq=[a]
    for i in range(b+period):
        seq.append(advance(seq[-1]))
    assert seq[-1]==seq[b] and len(set(seq[:-1]))==b+period
    assert all(sum((n>>j)&1 for n in seq[b:-1])==heads for j in range(16))
    print(f"Packed replay {a:016b}, transient {b}, every column {heads}/{period}")
PY
verify_module() {
  local mod=$1 ns=$2
  shift 2
  local flags=()
  for h in "$@"; do flags+=(--headline "Ruliology.CellularAutomata.$ns.$h"); done
  cp "$src/$mod.lean" .
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker "$mod" > "$mod.replay"
  lean --run "$kit/Check.lean" "$mod" --claim partial "${flags[@]}" > "$mod.log"
  python3 -I - "$mod" "$ns" "$@" <<'PY'
import json,sys
from pathlib import Path
m,n=sys.argv[1:3]
s=Path(m+".log").read_text()
r=json.loads(s[s.index('{"claim"'):])
assert r['verdict']=='pass' and r['replay']['ok'] and not r['newAxioms']
assert all(d["standardAxioms"] for d in r["declared"])
assert [d['name'] for d in r['headlines'] if d['ok']]==['Ruliology.CellularAutomata.'+n+'.'+h for h in sys.argv[3:]]
print(m, len(r['headlines']), 'headlines,',r['replay']['constants'],'constants, no new axioms')
PY
}
verify_module Carry Rule30Half strict_pair_iff no_pair_iff weak_pair
verify_module TwoPoint HalfStudy twoPoint
