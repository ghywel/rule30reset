#!/bin/zsh
# claudeM5: derive the S45 portal source from the K146 draft and check it at the verifier's pin.
# usage: build_portal.sh KIT_PIN OUT
#   KIT_PIN  a built checkout of the kit at the verifier's commit (5fb5915), with lean/.lake/build
#   OUT      a new directory for Rule30Submission.lean and the receipts
# The source is core Lean: it imports the official statement module and two catalogue modules, no Mathlib.
set -e
HERE=${0:A:h}; R=${HERE:h:h:h:h:h}; KIT=${1:A}; W=${2:A}; mkdir -p $W
test "$(git -C $KIT rev-parse HEAD)" = 5fb591588cfa869bfdc47946799b5ddd70a903d1
python3 -I $HERE/claudeM5_portal_form.py $HERE/../../k146/Rule30Submission.lean $W/Rule30Submission.lean
cp $HERE/../headlines.txt $W/headlines.txt
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
LP="$KIT/lean/.lake/build/lib/lean"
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
