#!/bin/zsh
# claudeM5: check the one-triangle revision of #782 on a kit checkout whose catalogue is built.
# usage: kit_check_edge.sh KIT OUT
# Both changed modules get the stock partial check: Rule30SharpPrefix with the entry's 16 headlines less
# agree_edge (now Rule30ForcingWords.agree_iff_rows), Rule30ForcingWords with its 12 results. A planted
# absent name must fail each. leanchecker replays each module, and each is compiled alone and timed.
set -e
HERE=${0:A:h}; KIT=${1:A}; O=${2:A}; mkdir -p $O
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
P=Ruliology.CellularAutomata
echo "kit $(git -C $KIT rev-parse --short HEAD) on $(git -C $KIT rev-parse --short HEAD~1)"
cd $KIT/lean
LP=$(lake env printenv LEAN_PATH)
sharp=($(sed 's/.*\.//' $HERE/../headlines.txt | grep -v '^agree_edge$'))
force=(boundary edge_of_black east west cell_iff agree_iff_rows agree_iff force dense_iff force_column
  late_word late_patch)
one() {
  local n=$1 M=$P.$1 h; shift
  local H=(); for h in "$@"; do H+=(--headline $M.$h); done
  lake env lean --run ../Check.lean $M --claim partial $H > $O/$n.check 2>&1 || true
  python3 -I - "$O/$n.check" "$n" <<'PY'
import json,sys
t=open(sys.argv[1]).read(); d=json.loads(t[t.find('{"claim"'):].split('\n')[0])
ax=sorted({a for h in d['headlines'] for a in (h.get('axioms') or [])})
print(sys.argv[2], d['verdict'], d['replay'], 'new axioms', d['newAxioms'],
      sum(1 for h in d['headlines'] if h.get('ok')), 'of', len(d['headlines']), 'headlines ok, axioms', ax)
PY
  lake env lean --run ../Check.lean $M --claim partial --headline $M.$1 --headline $M.no_such_headline 2>&1 \
    | grep -o '"verdict":"[a-z]*"' | sed 's/^/  missing-headline control /'
  lake env leanchecker $M > $O/$n.replay 2>&1 && echo "  leanchecker exit 0" || echo "  leanchecker FAILED"
  LEAN_PATH="$LP" /usr/bin/time -l lean -DwarningAsError=true -o $O/$n.olean \
    Ruliology/CellularAutomata/$n.lean > $O/$n.compile 2>&1
  echo "  alone: $(awk '/ real/{print $1}' $O/$n.compile) s, peak $(awk '/maximum resident/{printf "%.2f GB", $1/1e9}' $O/$n.compile), warnings $(grep -c warning $O/$n.compile || true)"
}
one Rule30ForcingWords $force
one Rule30SharpPrefix $sharp
R=${HERE:h:h:h:h:h:h}; M=$P.Rule30SharpPrefix
roots=($M.forces_iff $M.worst_target $M.sharp_east $M.sharp $M.uniform $M.paired_radii $M.budget_iff)
LEAN_PATH="$LP" lean --run $R/tools/KitScope.lean $M "${roots[@]}" > $O/kitscope.txt 2>&1 || true
grep -vE '(match_|eq_[0-9]|eq_def|proof_[0-9])' $O/kitscope.txt
