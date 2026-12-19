#!/usr/bin/env bash
# Use a built fc680a6 checkout and a fresh output path. The checkout stays untouched.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
tools=$(cd "$here/../../../../../../tools" && pwd)
growth=$(cd "$here/../../../growth" && pwd)
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
mkdir "$2"
cd "$2"
export LEAN_PATH="$PWD"
python3 - "$kit/lean/.lake/build/lib/lean/Ruliology" <<'PY'
import os,shutil,sys
shutil.copytree(sys.argv[1], 'Ruliology', copy_function=os.symlink,
    ignore=shutil.ignore_patterns('Rule30DiagonalReversal.*','Rule30ReversalLags.*'))
PY
base=Ruliology/CellularAutomata
ns=Ruliology.CellularAutomata.Rule30DiagonalReversal
lag=Ruliology.CellularAutomata.Rule30ReversalLags
python3 "$here/split.py" "$kit/lean/$base/Rule30DiagonalReversal.lean"
roots=()
check() {
  local f=$1
  shift
  local args=() h
  for h in "$@"; do
    args+=(--headline "$ns.$h")
    roots+=("$ns.$h")
  done
  wc -l "$base/$f.lean"
  lean -DwarningAsError=true -o "$base/$f.olean" "$base/$f.lean"
  leanchecker "Ruliology.CellularAutomata.$f" > "$f.replay"
  lean --run "$kit/Check.lean" "Ruliology.CellularAutomata.$f" --claim partial "${args[@]}" > "$f.json"
  python3 - "$f" "$#" <<'PY'
import sys,json
s=open(sys.argv[1]+'.json').read()
r=json.loads(s[s.index('{"claim"'):])
assert r['verdict']=='pass' and r['replay']['ok'] and not r['newAxioms']
assert sum(h['ok'] for h in r['headlines']) == int(sys.argv[2])
print(sys.argv[1],r['verdict'],r['replay']['constants'],len(r['headlines']))
PY
}
check Rule30DiagonalReversal decodeTriangle decodes_iff_whiteDual Full.lossless_iff_test \
  decodeDetermined determined_iff_eastFixed EastSearch.flag_iff_determined \
  EastSearch.logarithmicFlag logarithmicAperiodic Full.freeLabelsAperiodic
check Rule30ReversalLags simultaneousLag everyDifferenceSet shorterMasked prescribed
lean -DwarningAsError=true --run "$tools/KitScope.lean" "$ns,$lag" "${roots[@]}" >scope.txt
cat scope.txt | grep -vE '(match_|eq_[0-9]|eq_def)' || true
# Check the new cost argument separately. No research theorem is added to the kit.
sed '/public import/s/Rule30DiagonalReversal$/Rule30ReversalLags/' "$growth/Budget.lean" > Budget.lean
sed -e '/public import/s/Rule30DiagonalReversal$/Rule30ReversalLags/' \
  -e 's/,sevenCap per bud,/,sevenCap (d:=P) per bud T (Nat.le_refl _) (by simp) id,/' \
  "$here/../revision/FourLog.lean" > FourLog.lean
cp "$growth/Excess.lean" "$growth/FourExcess.lean" .
for f in Budget Excess FourLog FourExcess; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
