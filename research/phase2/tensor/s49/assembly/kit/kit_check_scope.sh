#!/bin/zsh
# claudeM5: check the two-module S49 kit revision on a built kit checkout (lake build Ruliology).
# usage: kit_check_scope.sh KIT_MAIN OUT
# Each module gets the stock partial check on the maintainer's main theorems for it (9 and 4) with a planted absent
# name as control, a leanchecker replay, and a timed compile alone with warnings as errors and peak memory.
set -e
KIT=${1:A}; O=${2:A}; mkdir -p $O
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
NS=Ruliology.CellularAutomata.Rule30DiagonalReversal
echo "kit $(git -C $KIT rev-parse --short HEAD) on $(git -C $KIT rev-parse --short HEAD~1)"
cd $KIT/lean
LP=$(lake env printenv LEAN_PATH)
check() {
  local f=$1; shift
  local H=() h
  for h in "$@"; do H+=(--headline $NS.$h); done
  lake env lean --run ../Check.lean Ruliology.CellularAutomata.$f --claim partial $H > $O/$f-check.out 2>&1 || true
  python3 - "$O/$f-check.out" $f $# <<'PY'
import json,sys
t=open(sys.argv[1]).read(); d=json.loads(t[t.find('{"claim"'):].split('\n')[0])
json.dump(d,open(sys.argv[1][:-4]+'.json','w'),indent=1)
ok=sum(1 for h in d['headlines'] if h.get('ok'))
assert d['verdict']=='pass' and not d['newAxioms'] and ok==int(sys.argv[3])
print(sys.argv[2],'check', d['verdict'], d['replay'], 'new axioms', d['newAxioms'], ok, 'of', len(d['headlines']), 'headlines ok')
PY
  lake env lean --run ../Check.lean Ruliology.CellularAutomata.$f --claim partial --headline $NS.$1 \
    --headline $NS.no_such_headline 2>&1 | grep -o '"verdict":"[a-z]*"' | sed "s/^/$f missing-headline control /"
  lake env leanchecker Ruliology.CellularAutomata.$f > $O/$f-leanchecker.out 2>&1 && echo "$f leanchecker exit 0" || echo "$f leanchecker FAILED"
  LEAN_PATH="$LP" /usr/bin/time -l lean -DwarningAsError=true -o $O/$f.olean Ruliology/CellularAutomata/$f.lean > $O/$f-compile.out 2>&1
  echo "$f alone: $(grep ' real' $O/$f-compile.out | awk '{print $1}') s, peak $(grep 'maximum resident' $O/$f-compile.out | awk '{printf "%.2f GB", $1/1e9}'), warnings $(grep -c 'warning' $O/$f-compile.out || true), $(wc -l < Ruliology/CellularAutomata/$f.lean | tr -d ' ') lines"
}
check Rule30DiagonalReversal decodeTriangle decodes_iff_whiteDual Full.lossless_iff_test decodeDetermined \
  determined_iff_eastFixed EastSearch.flag_iff_determined EastSearch.logarithmicFlag logarithmicAperiodic \
  Full.freeLabelsAperiodic alignedAge
check Rule30ReversalLags simultaneousLag everyDifferenceSet shorterMasked prescribed
