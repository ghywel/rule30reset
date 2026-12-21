#!/bin/zsh
# claudeM5: check the S50 kit form on a kit checkout whose catalogue is built (lake build Ruliology).
# usage: kit_check.sh KIT_MAIN OUT
#   KIT_MAIN  the kit checkout with kit_form.py's files, built
#   OUT       a directory for kit-row-check.json and the logs
# The stock partial check runs on the module with the 10 common headlines under the module's namespace
# (Rule30Submission.Rule30ForcingWords becomes Ruliology.CellularAutomata.Rule30ForcingWords); a planted
# absent name must fail it. leanchecker replays the module, which is then compiled alone, timed, with the
# peak resident memory.
set -e
HERE=${0:A:h}; KIT=${1:A}; O=${2:A}; mkdir -p $O
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
M=Ruliology.CellularAutomata.Rule30ForcingWords
echo "kit $(git -C $KIT rev-parse --short HEAD) on $(git -C $KIT rev-parse --short HEAD~1)"
cd $KIT/lean
H=()
while read -r h; do
  [[ "$h" == *.moving ]] && continue  # The kit takes the public diagonal from WesternReferences.
  h=${h/Rule30Submission.Rule30ForcingWords./$M.}
  H+=(--headline $h)
done < $HERE/../headlines.txt
print -l ${H:#--headline} > $O/kit-headlines.txt
lake env lean --run ../Check.lean $M --claim partial $H > $O/kit-row-check.out 2>&1 || true
python3 - "$O/kit-row-check.out" <<'PY'
import json,sys
t=open(sys.argv[1]).read(); i=t.find('{"claim"'); d=json.loads(t[i:].split('\n')[0])
json.dump(d,open(sys.argv[1][:-4]+'.json','w'),indent=1)
print('row check', d['verdict'], d['replay'], 'new axioms', d['newAxioms'],
      sum(1 for h in d['headlines'] if h.get('ok')), 'of', len(d['headlines']), 'headlines ok')
PY
lake env lean --run ../Check.lean $M --claim partial --headline $M.force \
  --headline $M.no_such_headline 2>&1 | grep -o '"verdict":"[a-z]*"' | sed 's/^/missing-headline control /'
lake env leanchecker $M > $O/leanchecker.out 2>&1 && echo "leanchecker exit 0" || echo "leanchecker FAILED"
LP=$(lake env printenv LEAN_PATH)
LEAN_PATH="$LP" /usr/bin/time -l lean -DwarningAsError=true -o $O/Rule30ForcingWords.olean \
  Ruliology/CellularAutomata/Rule30ForcingWords.lean > $O/compile.out 2>&1
echo "Rule30ForcingWords alone: $(grep ' real' $O/compile.out | awk '{print $1}') s, peak $(grep 'maximum resident' $O/compile.out | awk '{printf "%.2f GB", $1/1e9}'), warnings $(grep -c 'warning' $O/compile.out || true)"
# The kit form reuses Rule30EasternRuns.Patch and Rule30WesternReferences.Stripe.diagonal; the dependency check lists
# the module's declarations outside the closure of the row's headlines.
R=${HERE:h:h:h:h:h:h}
NS=$M; roots=($NS.force $NS.agree_iff $NS.dense_iff $NS.late_word $NS.late_patch $NS.force_column)
LEAN_PATH="$LP" lean --run $R/tools/KitScope.lean $M "${roots[@]}" > $O/kitscope.txt 2>&1 || true
grep -vE '(match_|eq_[0-9]|eq_def|proof_[0-9])' $O/kitscope.txt
