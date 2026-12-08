#!/bin/zsh
# claudeM5: assemble the portal source of this entry from the research modules and compile it at the verifier's pin.
# usage: build_portal.sh KIT_PIN MATHLIB_PIN OUT
#   KIT_PIN      a built checkout of the kit at the verifier's commit (5fb5915), with lean/.lake/build
#   MATHLIB_PIN  a built kit at the same commit with the pinned Mathlib packages in .lake/packages
#   OUT          a new directory for Rule30Submission.lean and the receipts
set -e
HERE=${0:A:h}; R=${HERE:h:h:h:h}; KIT=${1:A}; K=${2:A}; W=${3:A}; mkdir -p $W
cd $HERE/../intel
FILES=()
for m in FlipRecord CubeBoundary CubeTable PhysicalEntropy CubeRotation OriginMean TracePairs PairFibre DrivenCollision \
    ShannonRecord CollisionBits CubeCollision CubeFin DrivenCollisionBits EastDependence CornerOrder CornerDeficit \
    CornerGates EastCorner CornerPhysical CornerGateCore CornerPhysicalCount CornerBits CornerPhysicalFinal CornerSharp \
    FirstHitLower FirstHitMean ForecastBits HealingRecord ArrivalMultiplicity; do
  if [ $m = TracePairs ]; then FILES+=../../entangled-pairs/TracePairs.lean
  elif [ -f $HERE/src/$m.lean ]; then FILES+=$HERE/src/$m.lean
  else FILES+=$m.lean; fi
done
# The sources open Ruliology.CellularAutomata themselves; a second open makes `evol` ambiguous.
OWN_NO_OPEN=1 python3 -I $R/research/phase2/revisions/claudeM5_portal_assemble.py $R/Rule30PrizeKit/lean $KIT/lean \
  $HERE/header.lean $W/Rule30Submission.lean $FILES | head -1
# Mathlib declares the tokens `≤i` and `<i` (initial and principal segments): `n≤i` and `j.val<i.val` stop
# parsing once Mathlib is in scope. Add the space.
python3 -I -c "import re,sys;p=sys.argv[1];t=open(p,encoding='utf-8').read();u,k=re.subn(r'(≤|<)i',r'\1 i',t);open(p,'w',encoding='utf-8').write(u);print('normalised ≤i and <i:',k)" $W/Rule30Submission.lean
cp $HERE/headlines.txt $W/headlines.txt
LP="$KIT/lean/.lake/build/lib/lean"
for d in $K/.lake/packages/*; do [ -d $d/.lake/build/lib/lean ] && LP="$LP:$d/.lake/build/lib/lean"; done
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
cd $W; s=$(date +%s)
LEAN_PATH="$LP" lean -o Rule30Submission.olean Rule30Submission.lean > compile.out 2>&1 && st=0 || st=$?
echo "compile at the pin: exit $st in $(( $(date +%s)-s )) s, warnings $(grep -c warning compile.out || true)"
[ $st = 0 ] || exit $st
# Pin checks with Mathlib on the path: stock partial check, missing-headline control, leanchecker, deep scan.
SC=$R/research/phase2/borrowed/s37/claudeM5_deep_scan.lean; cd $K
H=(); while read -r h; do H+=(--headline $h); done < $W/headlines.txt
LEAN_PATH="$LP:$W" lean --run Check.lean Rule30Submission --claim partial $H > $W/check-pin.out 2>&1
python3 - "$W/check-pin.out" <<'PY'
import json,sys
t=open(sys.argv[1]).read(); i=t.find('{"claim"'); d=json.loads(t[i:].split('\n')[0])
json.dump(d,open(sys.argv[1][:-4]+'.json','w'),indent=1)
print('stock check', d['verdict'], d['replay'], 'new axioms', d['newAxioms'], sum(1 for h in d['headlines'] if h.get('ok')), 'of', len(d['headlines']), 'headlines ok')
PY
LEAN_PATH="$LP:$W" lean --run Check.lean Rule30Submission --claim partial --headline $(head -1 $W/headlines.txt) \
  --headline Rule30Submission.no_such_headline 2>&1 | grep -o '"verdict":"[a-z]*"' | sed 's/^/missing-headline control /'
LEAN_PATH="$LP:$W" leanchecker Rule30Submission > $W/leanchecker.out 2>&1; echo "leanchecker exit $?"
for stk in 8192 4096; do LEAN_PATH="$LP:$W" lean --tstack=$stk --run $SC Rule30Submission 0 2>&1 | tail -1 | sed "s/^/deep scan $stk: /"; done
