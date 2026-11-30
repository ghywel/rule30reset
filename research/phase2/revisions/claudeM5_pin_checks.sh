#!/bin/bash
# claudeM5: the pin checks for a portal source already compiled in DIR (Rule30Submission.olean beside it): the stock
# partial check with DIR/headlines.txt, a missing-headline control, leanchecker, and the deep scan at 8 and 4 MB.
# Usage: claudeM5_pin_checks.sh DIR PIN_KIT DEEP_SCAN.lean
export PATH=$HOME/.elan/bin:$PATH
D=$1; K=$2; SC=$3; cd "$K"
H=""; while read -r h; do H="$H --headline $h"; done < "$D/headlines.txt"
s=$(date +%s); lake env bash -c "LEAN_PATH=\$LEAN_PATH:$D lean --run Check.lean Rule30Submission --claim partial $H" </dev/null > "$D/check-pin.out" 2>&1; e=$(date +%s)
python3 - "$D/check-pin.out" "$((e-s))" <<'PY'
import json,sys
t=open(sys.argv[1]).read(); i=t.find('{"claim"'); d=json.loads(t[i:].split('\n')[0])
json.dump(d,open(sys.argv[1][:-4]+'.json','w'),indent=1)
print('stock check', d['verdict'], d['replay'], 'new axioms', d['newAxioms'], sum(1 for h in d['headlines'] if h.get('ok')), 'of', len(d['headlines']), 'headlines ok;', sys.argv[2], 's')
for h in d['headlines']:
    if not h.get('ok'): print('  FAILED', h)
PY
first=$(head -1 "$D/headlines.txt")
lake env bash -c "LEAN_PATH=\$LEAN_PATH:$D lean --run Check.lean Rule30Submission --claim partial --headline $first --headline Rule30Submission.no_such_headline" </dev/null 2>&1 | grep -o '"verdict":"[a-z]*"' | sed 's/^/missing-headline control /'
s=$(date +%s); lake env bash -c "LEAN_PATH=\$LEAN_PATH:$D leanchecker Rule30Submission" </dev/null > "$D/leanchecker.out" 2>&1; echo "leanchecker exit $? in $(( $(date +%s)-s )) s"
for st in 8192 4096; do lake env bash -c "LEAN_PATH=\$LEAN_PATH:$D lean --tstack=$st --run $SC Rule30Submission 0" </dev/null 2>&1 | tail -1 | sed "s/^/deep scan $st: /"; done
