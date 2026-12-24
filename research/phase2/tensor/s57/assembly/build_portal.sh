#!/bin/zsh
# claudeM5 (S57 assembly, M334): check the S57 portal source at the verifier's pin.
# usage: build_portal.sh KIT_PIN KIT_MAIN OUT
#   KIT_PIN   a checkout of the kit at the verifier's commit (5fb5915), its lean/ built
#   KIT_MAIN  a kit clone at 2c7ae5e (a7c9e3c gives the same files) whose closure of Rule30ClockReach's imports is built
#   OUT       a new directory for Rule30Submission.lean and the receipts
# Rule30Submission.lean beside this script is portal_form.py's output from the kit form and carry-base.txt; it is
# regenerated here and must agree byte for byte, and its digest is asserted. The checks follow S53's: compile
# with warnings as errors, the stock partial check, a missing-headline control, leanchecker, the deep scans and
# the closure by module. Then every declaration of the portal form is compared with the kit's after the namespace
# move (fidelity.lean): equal types for all, equal values for every definition.
set -e
HERE=${0:A:h}; R=${HERE:h:h:h:h:h}; KIT=${1:A}; KMAIN=${2:A}; W=${3:A}; mkdir -p $W
test "$(git -C $KIT rev-parse HEAD)" = 5fb591588cfa869bfdc47946799b5ddd70a903d1
git -C $KIT diff --quiet HEAD -- Check.lean lean
python3 -I $HERE/portal_form.py $KMAIN $HERE/Rule30ClockReach.lean $HERE/carry-base.txt > $W/Rule30Submission.lean
cmp $W/Rule30Submission.lean $HERE/Rule30Submission.lean
echo "71a5d9c072dd6f6f4d1eb2c96e76fa9b9b6293581aff49a8892e23d02a3a03e7  $W/Rule30Submission.lean" | shasum -a 256 -c - >/dev/null
echo "portal source: $(wc -c < $W/Rule30Submission.lean | tr -d ' ') bytes, sha256 71a5d9c0…, regenerated identically"
cp $HERE/headlines.txt $W/headlines.txt
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
LP=$(cd $KIT/lean && lake env printenv LEAN_PATH)
cd $W; s=$(date +%s)
LEAN_PATH="$LP" /usr/bin/time -l lean -DwarningAsError=true -o Rule30Submission.olean Rule30Submission.lean > compile.out 2>&1 && st=0 || st=$?
echo "compile at the pin: exit $st in $(( $(date +%s)-s )) s, warnings $(grep -c 'warning' compile.out || true), peak $(grep 'maximum resident' compile.out | awk '{printf "%.2f GB", $1/1e9}')"
[ $st = 0 ] || { tail -30 compile.out; exit $st; }
SC=$R/research/phase2/borrowed/s37/claudeM5_deep_scan.lean; CL=$R/research/phase2/representation/s45/assembly/claudeM5_core_closure.lean
cd $KIT/lean
H=(); while read -r h; do H+=(--headline $h); done < $W/headlines.txt
s=$(date +%s)
LEAN_PATH="$LP:$W" /usr/bin/time -l lean --run ../Check.lean Rule30Submission --claim partial $H > $W/check-pin.out 2>&1 || true
echo "stock check run in $(( $(date +%s)-s )) s, peak $(grep 'maximum resident' $W/check-pin.out | awk '{printf "%.2f GB", $1/1e9}')"
python3 -I - "$W/check-pin.out" <<'PY'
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
for stk in 8192 6144 4096; do LEAN_PATH="$LP:$W" lean --tstack=$stk --run $SC Rule30Submission 0 > $W/deep-$stk.txt 2>&1; tail -1 $W/deep-$stk.txt | sed "s/^/deep scan $stk KB: /"; done
LEAN_PATH="$LP:$W" lean --run $CL Rule30Submission > $W/closure.out 2>&1; echo "closure exit $?"
head -8 $W/closure.out
# Fidelity: the kit form compiled at main, then both sides hashed after the namespace move.
KLP=$(cd $KMAIN/lean && lake env printenv LEAN_PATH)
mkdir -p $W/main; cp $HERE/Rule30ClockReach.lean $W/main/ClockReach.lean
(cd $W/main && LEAN_PATH="$KLP" lean -DwarningAsError=true -o ClockReach.olean ClockReach.lean > compile.out 2>&1)
cd $W
LEAN_PATH="$LP:$W" lean --run $HERE/fidelity.lean Rule30Submission fid-pin.tsv > /dev/null
LEAN_PATH="$KLP:$W/main" lean --run $HERE/fidelity.lean ClockReach fid-main.tsv fid-pin.tsv > /dev/null
python3 -I $HERE/fid_compare.py fid-pin.tsv fid-main.tsv | tee fidelity.txt
