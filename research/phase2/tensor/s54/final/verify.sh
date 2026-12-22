#!/usr/bin/env bash
# Rebuild both S54 proof forms. Supply a kit clone and a new empty output path.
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
git -C main checkout -q --detach 89a5cce47c98980d9b0cf29176bb81c6856790dd
ns=Ruliology.CellularAutomata
dst=Ruliology/CellularAutomata
mod=Rule30Quiet
# Use the local kit cache when available. Lake checks the dependency traces.
if [[ -d "$kit/lean/.lake/build" && "${FRESH:-0}" != 1 ]]; then
  mkdir -p main/lean/.lake
  cp -R "$kit/lean/.lake/build" main/lean/.lake/
fi
z="$here/../S54-packet-c.zip"
test "$(shasum -a 256 "$z" | cut -d' ' -f1)" = f9c2c928fe3c0e98965ae601f0106fb1d2bc2e6c7595da168ba1efa57cf40f6b
unzip -q "$z"
p="$out/S54-packet-c"
(cd "$p"; cmp SHA256SUMS "$here/packet-c.sha256"; shasum -a 256 -c SHA256SUMS > "$out/checksums.txt")
git -C main apply --check "$p/kit/s54-kit.patch"
git -C main apply --index "$p/kit/s54-kit.patch"
git -C main diff --cached --check
test "$(git -C main write-tree)" = a1795daa2a0fcf0a444982aac2f7bfd9a9c5055c
git -C main write-tree
cmp "main/lean/$dst/$mod.lean" "$p/build/sources/$mod.lean"
cmp "$p/build/sources/$mod.lean" "$here/../assembly/$mod.lean"
cmp "$p/packet/Rule30Submission.lean" "$here/../assembly/Rule30Submission.lean"
mkdir portal
python3 -I "$here/../assembly/portal_form.py" main > portal/Rule30Submission.lean
cmp "$p/packet/Rule30Submission.lean" portal/Rule30Submission.lean
(cd pin/lean && lake build "$ns.Rule30Prize" "$ns.Rule30FourFronts") > pin.log 2>&1 || { tail -30 pin.log; exit 1; }
(cd main/lean && lake build "$ns.$mod") > main.log 2>&1 || { tail -30 main.log; exit 1; }
check() {
  local path=$1 module=$2 prefix=$3 file=$4
  local flags=()
  local names="$p/packet/headlines.txt"
  if [[ $path == main ]]; then names="$p/kit/headlines.txt"; fi
  while read -r name; do flags+=(--headline "$prefix.$mod.${name##*.}"); done < "$names"
  export LEAN_PATH="$out/$path/lean/.lake/build/lib/lean"
  if [[ $path == pin ]]; then export LEAN_PATH="$LEAN_PATH:$out/portal"; fi
  lean -DwarningAsError=true -o "$file.olean" "$file.lean"
  leanchecker "$module" > "$out/$path.replay"
  lean --run "$out/$path/Check.lean" "$module" --claim partial "${flags[@]}" > "$out/$path.check"
  lean --run "$out/$path/Check.lean" "$module" --claim partial --headline "$prefix.$mod.identify" \
    --headline "$prefix.$mod.no_such" > "$out/$path.control" 2>&1 || true
  grep -q '"verdict":"fail"' "$out/$path.control"
  python3 -I - "$out/$path" "${flags[@]}" <<'PY'
from pathlib import Path
import json,sys
stem=sys.argv[1]
s=Path(stem+'.check').read_text()
r=json.loads(s[s.index('{"claim"'):].splitlines()[0])
assert r['importsStatements'] and r['replay']['ok'] and r['verdict']=='pass' and not r['newAxioms']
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
  while read -r h; do roots+=("$ns.$mod.${h##*.}"); done < "$p/kit/headlines.txt"
  lean --run "$root/tools/KitScope.lean" "$ns.$mod" "${roots[@]}" > "$out/scope.txt"
  tail -1 "$out/scope.txt")
python3 -I - "$out" <<'PY'
import json,sys
from pathlib import Path
def claims(name):
    d=json.loads((Path(sys.argv[1])/(name+'.json')).read_text())
    return [(x['name'].split('.')[-1],x['axioms']) for x in d['headlines']]
assert set(h for h,a in claims('main')) <= set(h for h,a in claims('pin'))
print('Every catalogue claim appears in the portal list.')
PY
# Compare the full Lean types in fresh imports, replacing only the namespace prefix.
for target in pin main; do
  prefix="$ns"
  library="$out/$target/lean/.lake/build/lib/lean"
  proof="$ns.$mod"
  if [[ $target == pin ]]; then
    prefix=Rule30Submission
    library="$library:$out/portal"
    proof=Rule30Submission
  fi
  {
    echo "import $proof"
    echo 'set_option pp.fullNames true'
    echo 'set_option format.width 8192'
    while read -r h; do echo "#check @$prefix.$mod.${h##*.}"; done < "$p/kit/headlines.txt"
  } > "$target-claims.lean"
  LEAN_PATH="$library" lean "$target-claims.lean" > "$target.types"
done
python3 -I - <<'PY'
from pathlib import Path
def read(target):
    text=Path(target+'.types').read_text()
    return text.replace("Rule30Submission.", "Ruliology.CellularAutomata.").split()
assert read('pin') == read('main')
print("All shared headline types agree after namespace and whitespace alignment.")
PY

cmp "$p/packet/receipts/check-pin.json" "$out/pin.json"
cmp "$p/build/proofs/main.json" "$out/main.json"
# The row checker omits the final line break used by the proof checker.
{ cat "$p/kit/check-row-headlines.json"; echo; } | cmp - "$out/main.json"
echo "All three sealed checker receipts match."
