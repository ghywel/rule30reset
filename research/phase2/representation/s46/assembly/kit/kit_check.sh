#!/bin/zsh
# claudeM5: check the S46 kit form on a kit checkout whose catalogue is built (lake build Ruliology).
# usage: kit_check.sh KIT_MAIN OUT
#   KIT_MAIN  the kit checkout with kit_form.py's files, built
#   OUT       a directory for kit-row-check.json and the logs
# The stock partial check runs on the module with the portal entry's 18 headlines under the module's namespace;
# a planted absent name must fail it. leanchecker replays both modules. Each module is then compiled alone, timed,
# with the peak resident memory, as the kit's README asks of certificate data (under a minute and 4 GB).
set -e
HERE=${0:A:h}; KIT=${1:A}; O=${2:A}; mkdir -p $O
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
M=Ruliology.CellularAutomata.Rule30SignedDamage
echo "kit $(git -C $KIT rev-parse --short HEAD) on $(git -C $KIT rev-parse --short HEAD~1)"
cd $KIT/lean
H=(); while read -r h; do H+=(--headline ${h/Rule30Submission/$M}); done < $HERE/../headlines.txt
lake env lean --run ../Check.lean $M --claim partial $H > $O/kit-row-check.out 2>&1 || true
python3 - "$O/kit-row-check.out" <<'PY'
import json,sys
t=open(sys.argv[1]).read(); i=t.find('{"claim"'); d=json.loads(t[i:].split('\n')[0])
json.dump(d,open(sys.argv[1][:-4]+'.json','w'),indent=1)
print('row check', d['verdict'], d['replay'], 'new axioms', d['newAxioms'],
      sum(1 for h in d['headlines'] if h.get('ok')), 'of', len(d['headlines']), 'headlines ok')
PY
lake env lean --run ../Check.lean $M --claim partial --headline $M.six_maps_expose_a_flip \
  --headline $M.no_such_headline 2>&1 | grep -o '"verdict":"[a-z]*"' | sed 's/^/missing-headline control /'
for m in Ruliology.CellularAutomata.Rule30Certificates.MaskHistories $M; do
  lake env leanchecker $m > $O/leanchecker-${m##*.}.out 2>&1 && echo "leanchecker ${m##*.} exit 0" || echo "leanchecker ${m##*.} FAILED"
done
LP=$(lake env printenv LEAN_PATH)
for f in Rule30Certificates/MaskHistories Rule30SignedDamage; do
  LEAN_PATH="$LP" /usr/bin/time -l lean -o $O/${f##*/}.olean Ruliology/CellularAutomata/$f.lean > $O/compile-${f##*/}.out 2>&1
  echo "$f alone: $(grep ' real' $O/compile-${f##*/}.out | awk '{print $1}') s, peak $(grep 'maximum resident' $O/compile-${f##*/}.out | awk '{printf "%.2f GB", $1/1e9}'), warnings $(grep -c 'warning' $O/compile-${f##*/}.out || true)"
done
