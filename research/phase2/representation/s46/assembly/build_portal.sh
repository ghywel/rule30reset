#!/bin/zsh
# claudeM5: derive the S46 portal source and check it at the verifier's pin.
# usage: build_portal.sh KIT_PIN OUT
#   KIT_PIN  a checkout of the kit at the verifier's commit (5fb5915), its lean/ built with Rule30Jen and
#            Rule30Diagonals
#   OUT      a new directory for Rule30Submission.lean and the receipts
# The source imports the official statements `Rule30Prize` directly, with the catalogue modules `Rule30Jen` and
# `Rule30Diagonals`, as S45's posted form did (the owner's choice, M278). The closure check lists the modules the
# proof's constants come from.
set -e
HERE=${0:A:h}; R=${HERE:h:h:h:h:h}; KIT=${1:A}; W=${2:A}; mkdir -p $W
test "$(git -C $KIT rev-parse HEAD)" = 5fb591588cfa869bfdc47946799b5ddd70a903d1
python3 -I $HERE/portal_form.py $W/Rule30Submission.lean
cp $HERE/headlines.txt $W/headlines.txt
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
LP=$(cd $KIT/lean && lake env printenv LEAN_PATH)
cd $W; s=$(date +%s)
LEAN_PATH="$LP" /usr/bin/time -l lean -DwarningAsError=true -o Rule30Submission.olean Rule30Submission.lean > compile.out 2>&1 && st=0 || st=$?
echo "compile at the pin: exit $st in $(( $(date +%s)-s )) s, warnings $(grep -c 'warning' compile.out || true), peak $(grep 'maximum resident' compile.out | awk '{printf "%.2f GB", $1/1e9}')"
[ $st = 0 ] || { tail -30 compile.out; exit $st; }
# Pin checks: stock partial check, missing-headline control, leanchecker, deep scans, closure.
SC=$R/research/phase2/borrowed/s37/claudeM5_deep_scan.lean; CL=$R/research/phase2/representation/s45/assembly/claudeM5_core_closure.lean
cd $KIT/lean
H=(); while read -r h; do H+=(--headline $h); done < $W/headlines.txt
s=$(date +%s)
LEAN_PATH="$LP:$W" lean --run ../Check.lean Rule30Submission --claim partial $H > $W/check-pin.out 2>&1 || true
echo "stock check run in $(( $(date +%s)-s )) s"
python3 - "$W/check-pin.out" <<'PY'
import json,sys
t=open(sys.argv[1]).read(); i=t.find('{"claim"'); d=json.loads(t[i:].split('\n')[0])
json.dump(d,open(sys.argv[1][:-4]+'.json','w'),indent=1)
print('stock check', d['verdict'], d['replay'], 'new axioms', d['newAxioms'], 'importsStatements', d.get('importsStatements'),
      sum(1 for h in d['headlines'] if h.get('ok')), 'of', len(d['headlines']), 'headlines ok')
ax=set(a for h in d['headlines'] for a in h.get('axioms',[])); print('headline axioms', sorted(ax))
PY
LEAN_PATH="$LP:$W" lean --run ../Check.lean Rule30Submission --claim partial --headline $(head -1 $W/headlines.txt) \
  --headline Rule30Submission.no_such_headline 2>&1 | grep -o '"verdict":"[a-z]*"' | sed 's/^/missing-headline control /'
LEAN_PATH="$LP:$W" leanchecker Rule30Submission > $W/leanchecker.out 2>&1; echo "leanchecker exit $?"
for stk in 8192 4096; do LEAN_PATH="$LP:$W" lean --tstack=$stk --run $SC Rule30Submission 0 2>&1 | tail -1 | sed "s/^/deep scan $stk: /"; done
LEAN_PATH="$LP:$W" lean --run $CL Rule30Submission > $W/closure.out 2>&1; echo "closure exit $?"
head -6 $W/closure.out
