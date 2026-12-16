#!/bin/zsh
# claudeM5: derive the S45 portal source from the K146 draft and check it at the verifier's pin.
# usage: build_portal.sh KIT_PIN OUT [direct]
#   KIT_PIN  a checkout of the kit at the verifier's commit (5fb5915) with `lake build Rule30PrizeKit` done, so
#            Mathlib and the equivalents are built as well as the catalogue modules the source imports
#   OUT      a new directory for Rule30Submission.lean and the receipts
#   direct   packet a's form, importing `Rule30Prize` itself in place of the root (the owner's choice, M278)
# The source imports the kit root, as the portal asks, and two catalogue modules. The root brings Mathlib; the
# closure check at the end lists the modules the proof's constants actually come from (packet b, R216).
set -e
HERE=${0:A:h}; R=${HERE:h:h:h:h:h}; KIT=${1:A}; W=${2:A}; V=${3:-}; mkdir -p $W
test "$(git -C $KIT rev-parse HEAD)" = 5fb591588cfa869bfdc47946799b5ddd70a903d1
python3 -I $HERE/claudeM5_portal_form.py $HERE/../../k146/Rule30Submission.lean $W/Rule30Submission.lean $V
cp $HERE/../headlines.txt $W/headlines.txt
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
LP=$(cd $KIT && lake env printenv LEAN_PATH)
test -f $KIT/.lake/build/lib/lean/Rule30PrizeKit.olean
cd $W; s=$(date +%s)
LEAN_PATH="$LP" lean -o Rule30Submission.olean Rule30Submission.lean > compile.out 2>&1 && st=0 || st=$?
echo "compile at the pin: exit $st in $(( $(date +%s)-s )) s, warnings $(grep -c warning compile.out || true)"
[ $st = 0 ] || exit $st
# Pin checks: stock partial check, missing-headline control, leanchecker, deep scans.
SC=$R/research/phase2/borrowed/s37/claudeM5_deep_scan.lean; cd $KIT
H=(); while read -r h; do H+=(--headline $h); done < $W/headlines.txt
s=$(date +%s)
LEAN_PATH="$LP:$W" lean --run Check.lean Rule30Submission --claim partial $H > $W/check-pin.out 2>&1 || true
echo "stock check run in $(( $(date +%s)-s )) s"
python3 - "$W/check-pin.out" <<'PY'
import json,sys
t=open(sys.argv[1]).read(); i=t.find('{"claim"'); d=json.loads(t[i:].split('\n')[0])
json.dump(d,open(sys.argv[1][:-4]+'.json','w'),indent=1)
print('stock check', d['verdict'], d['replay'], 'new axioms', d['newAxioms'], 'importsStatements', d.get('importsStatements'),
      sum(1 for h in d['headlines'] if h.get('ok')), 'of', len(d['headlines']), 'headlines ok')
PY
LEAN_PATH="$LP:$W" lean --run Check.lean Rule30Submission --claim partial --headline $(head -1 $W/headlines.txt) \
  --headline Rule30Submission.no_such_headline 2>&1 | grep -o '"verdict":"[a-z]*"' | sed 's/^/missing-headline control /'
LEAN_PATH="$LP:$W" leanchecker Rule30Submission > $W/leanchecker.out 2>&1; echo "leanchecker exit $?"
for stk in 8192 4096; do LEAN_PATH="$LP:$W" lean --tstack=$stk --run $SC Rule30Submission 0 2>&1 | tail -1 | sed "s/^/deep scan $stk: /"; done
LEAN_PATH="$LP:$W" lean --run $HERE/claudeM5_core_closure.lean Rule30Submission > $W/closure.out 2>&1; echo "closure exit $?"
head -6 $W/closure.out
# Core control: the same source with `Rule30Prize` in place of the root, on the catalogue's path alone (no Mathlib).
if [ -z "$V" ]; then
  mkdir -p $W/core; sed '1s/^import Rule30PrizeKit$/import Ruliology.CellularAutomata.Rule30Prize/' $W/Rule30Submission.lean > $W/core/Rule30Submission.lean
  (cd $W/core && LEAN_PATH="$KIT/lean/.lake/build/lib/lean" lean Rule30Submission.lean > compile.out 2>&1) && st=0 || st=$?
  echo "core control (root replaced by Rule30Prize, no Mathlib on the path): exit $st, errors $(grep -c 'error' $W/core/compile.out || true)"
fi
