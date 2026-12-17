#!/bin/zsh
# claudeM5: check the S47 kit form on a kit checkout whose catalogue is built (lake build Ruliology).
# usage: kit_check.sh KIT_MAIN OUT
#   KIT_MAIN  the kit checkout with kit_form.py's files, built
#   OUT       a directory for kit-row-check.json and the logs
# The stock partial check runs on the module with the portal entry's 20 headlines under the module's namespace
# (the portal's Rule30Submission.SplitForecast becomes Ruliology.CellularAutomata.Rule30WesternReferences); a
# planted absent name must fail it. leanchecker replays the module, which is then compiled alone, timed, with the
# peak resident memory.
set -e
HERE=${0:A:h}; KIT=${1:A}; O=${2:A}; mkdir -p $O
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
M=Ruliology.CellularAutomata.Rule30WesternReferences
echo "kit $(git -C $KIT rev-parse --short HEAD) on $(git -C $KIT rev-parse --short HEAD~1)"
cd $KIT/lean
H=(); while read -r h; do H+=(--headline ${h/Rule30Submission.SplitForecast/$M}); done < $HERE/../headlines.txt
lake env lean --run ../Check.lean $M --claim partial $H > $O/kit-row-check.out 2>&1 || true
python3 - "$O/kit-row-check.out" <<'PY'
import json,sys
t=open(sys.argv[1]).read(); i=t.find('{"claim"'); d=json.loads(t[i:].split('\n')[0])
json.dump(d,open(sys.argv[1][:-4]+'.json','w'),indent=1)
print('row check', d['verdict'], d['replay'], 'new axioms', d['newAxioms'],
      sum(1 for h in d['headlines'] if h.get('ok')), 'of', len(d['headlines']), 'headlines ok')
PY
lake env lean --run ../Check.lean $M --claim partial --headline $M.Visibility.visible_iff \
  --headline $M.no_such_headline 2>&1 | grep -o '"verdict":"[a-z]*"' | sed 's/^/missing-headline control /'
lake env leanchecker $M > $O/leanchecker.out 2>&1 && echo "leanchecker exit 0" || echo "leanchecker FAILED"
LP=$(lake env printenv LEAN_PATH)
LEAN_PATH="$LP" /usr/bin/time -l lean -DwarningAsError=true -o $O/Rule30WesternReferences.olean \
  Ruliology/CellularAutomata/Rule30WesternReferences.lean > $O/compile.out 2>&1
echo "Rule30WesternReferences alone: $(grep ' real' $O/compile.out | awk '{print $1}') s, peak $(grep 'maximum resident' $O/compile.out | awk '{printf "%.2f GB", $1/1e9}'), warnings $(grep -c 'warning' $O/compile.out || true)"
