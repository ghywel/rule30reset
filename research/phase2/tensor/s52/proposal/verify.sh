#!/usr/bin/env bash
# Rebuild both S52 proof forms. Supply a kit clone and a new empty output path.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../.." && pwd)
kit=$(cd "$1" && pwd)
mkdir "$2"
cd "$2"
out=$PWD
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export PYTHONDONTWRITEBYTECODE=1
for path in pin main; do
  git clone --local -q --no-checkout "$kit" "$path"
done
git -C pin checkout -q --detach 5fb591588cfa869bfdc47946799b5ddd70a903d1
git -C main checkout -q --detach 5193a04f6c356a346399439c300263ffdd617cb6
ns=Ruliology.CellularAutomata
dst=Ruliology/CellularAutomata
mod=Rule30SharpPrefix
unzip -p "$here/../../s50/release/S50-review-files.zip" S50-review-files/kit/Rule30ForcingWords.lean > "main/lean/$dst/Rule30ForcingWords.lean"
echo "2212b38df2db9b5f5ea9b380c124761f0f1ece345660197499c48ddaa0d11ffd  main/lean/$dst/Rule30ForcingWords.lean" | shasum -a 256 -c -
cp "$here/$mod.lean" "main/lean/$dst/"
mkdir portal
python3 -I "$here/portal_form.py" main portal/Rule30Submission.lean
cmp "$here/Rule30Submission.lean" portal/Rule30Submission.lean
(cd pin/lean && lake build "$ns.Rule30WhitePulse" "$ns.Rule30Prize") > pin.log 2>&1 || { tail -30 pin.log; exit 1; }
(cd main/lean && lake build "$ns.$mod") > main.log 2>&1 || { tail -30 main.log; exit 1; }
check() {
  local path=$1 module=$2 prefix=$3 file=$4
  local flags=()
  while read -r name; do flags+=(--headline "$prefix.$mod.${name##*.}"); done < "$here/headlines.txt"
  export LEAN_PATH="$out/portal:$out/$path/lean/.lake/build/lib/lean"
  lean -DwarningAsError=true -o "$file.olean" "$file.lean"
  leanchecker "$module" > "$out/$path.replay"
  lean --run "$out/$path/Check.lean" "$module" --claim partial "${flags[@]}" > "$out/$path.check"
  lean --run "$out/$path/Check.lean" "$module" --claim partial --headline "$prefix.$mod.forces_iff" \
    --headline "$prefix.$mod.no_such" > "$out/$path.control" 2>&1 || true
  grep -q '"verdict":"fail"' "$out/$path.control"
  python3 -I - "$out/$path" "${flags[@]}" <<'PY'
from pathlib import Path
import json,sys
stem=sys.argv[1]
s=Path(stem+'.check').read_text()
r=json.loads(s[s.index('{"claim"'):].splitlines()[0])
assert r['replay']['ok'] and r['verdict']=='pass' and not r['newAxioms']
assert [h['name'] for h in r['headlines'] if h['ok']]==sys.argv[3::2]
axioms=set(a for h in r['headlines'] for a in h['axioms'])
assert axioms <= {'Classical.choice','propext','Quot.sound'}
Path(stem+'.json').write_text(json.dumps(r,indent=1)+'\n')
print(Path(stem).name,len(r['headlines']),'headlines',r['replay']['constants'],'constants, missing name rejected')
PY
}
(cd portal && check pin Rule30Submission Rule30Submission Rule30Submission
  for stack in 4096 8192; do
    lean --tstack="$stack" --run "$root/research/phase2/borrowed/s37/claudeM5_deep_scan.lean" Rule30Submission 0 > "$out/$stack.log"
    tail -1 "$out/$stack.log" | grep -E ', 0 rejected'
  done
  lean --run "$root/research/phase2/representation/s45/assembly/claudeM5_core_closure.lean" Rule30Submission > "$out/closure.txt"
  head -6 "$out/closure.txt")
(cd main/lean && check main "$ns.$mod" "$ns" "$dst/$mod"
  roots=()
  for h in worst_target sharp_east sharp uniform paired_radii budget_iff; do roots+=("$ns.$mod.$h"); done
  lean --run "$root/tools/KitScope.lean" "$ns.$mod" "${roots[@]}" > "$out/scope.txt"
  tail -1 "$out/scope.txt")
