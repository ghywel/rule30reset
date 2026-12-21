#!/usr/bin/env bash
# claudeM5 (M309): replay the forcing-word module and the least-prefix search.
# usage: bash verify.sh BUILT_KIT NEW_OUTPUT_DIRECTORY
#   BUILT_KIT  a kit checkout with lean/ built (the verifier's 5fb5915 or kit main)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"; cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
ns=Ruliology.CellularAutomata.Rule30ForcingWords
heads=(shield moving boundary east west cell_iff agree_iff_rows agree_iff force dense_iff force_column late_word late_patch)
cp "$here/ForcingWords.lean" .
lean -DwarningAsError=true -o ForcingWords.olean ForcingWords.lean
leanchecker ForcingWords > ForcingWords.replay
names=(); for h in "${heads[@]}"; do names+=(--headline "$ns.$h"); done
lean --run "$kit/Check.lean" ForcingWords --claim partial "${names[@]}" > ForcingWords.log
python3 -I - "${heads[@]}" <<'PY'
import json, sys
s = open('ForcingWords.log').read()
r = json.loads(s[s.index('{"claim"'):])
assert r['replay']['ok'] and r['verdict'] == 'pass' and not r['newAxioms']
assert [h['name'].split('Rule30ForcingWords.')[1] for h in r['headlines'] if h['ok']] == sys.argv[1:]
print('ForcingWords', len(r['headlines']), 'headlines,', r['replay']['constants'], 'constants, axioms',
      sorted(set(a for h in r['headlines'] for a in h['axioms'])))
PY
ctl=$(lean --run "$kit/Check.lean" ForcingWords --claim partial --headline "$ns.force" --headline "$ns.no_such" 2>&1 || true)
grep -q '"verdict":"fail"' <<<"$ctl" && echo 'missing-headline control fails, as it should'
cc -O2 -Wall -Werror -o shortforce "$here/shortforce.c"
cc -O2 -Wall -Werror -o driven "$here/driven.c"
{ echo "# Least black prefix. Radius j, prefix K: do the 2j+1 readings after K black ticks fix the patch on -j..j at tick K+j"
  echo "# for every row, one to one? cc -O2 shortforce.c / driven.c; shortforce enumerates whole rows, driven the east."
  echo "## whole rows (shortforce.c)"
  for j in 1 2; do for K in 7 8 9; do ./shortforce $j $K; done; done
  echo "## east-driven (driven.c), K = 1 to 16"
  for j in 1 2 3 4; do for K in $(seq 1 16); do ./driven $j $K; done; done; } > least.txt
diff least.txt "$here/least.txt" && echo 'least.txt reproduced'
