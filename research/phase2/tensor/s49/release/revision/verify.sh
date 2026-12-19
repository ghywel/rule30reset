#!/usr/bin/env bash
# Usage: bash verify.sh PIN_KIT MAIN_KIT NEW_OUTPUT_DIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
pin=$(cd "$1" && pwd)
kit=$(cd "$2" && pwd)
test "$(git -C "$pin" rev-parse HEAD)" = 5fb591588cfa869bfdc47946799b5ddd70a903d1
test "$(git -C "$kit" rev-parse HEAD)" = 946f54776392f71b2caa9fe1068996aee5aab50e
test ! -e "$3"
mkdir -p "$3"
out=$(cd "$3" && pwd)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
unset LEAN_PATH
python3 -I "$here/combine.py" "$out"
check_source() (
    root=$1
    mod=$2
    heads=$3
    form=$4
    git -C "$root" diff --quiet HEAD -- Check.lean lean
    cd "$root/lean"
    lake build Ruliology.CellularAutomata.Rule30Prize
    mkdir "$out/$form"
    cp -R .lake/build/lib/lean/Ruliology "$out/$form/"
    cd "$out/$form"
    export LEAN_PATH="$PWD"
    file=${mod//./\/}
    cp "$out/${file##*/}.lean" "$file.lean"
    time lean -j1 -DwarningAsError=true -o "$file.olean" "$file.lean"
    args=()
    while read -r h; do args+=(--headline "$h"); done < "$out/$heads"
    time lean --run "$root/Check.lean" "$mod" --claim partial "${args[@]}" > result.log
    leanchecker "$mod"
    lean --run "$root/Check.lean" "$mod" --claim partial --headline "$mod.MissingControl" > planted.log || :
    python3 - "$out/$heads" <<'PY'
import json,sys
from pathlib import Path
def read(f):
    s=Path(f).read_text()
    return json.loads(s[s.index('{"claim"'):])
r=read("result.log")
assert r["claim"]=="partial" and r["verdict"]=="pass" and r["replay"]["ok"]
assert r["importsStatements"] and not r["newAxioms"]
assert [i["name"] for i in r["headlines"] if i["ok"]]==Path(sys.argv[1]).read_text().splitlines()
assert all(d["standardAxioms"] for d in r["declared"])
q=read("planted.log")
assert q['verdict']=='fail' and q['headlines'][0]['found'] is False
print(r["module"],len(r["headlines"]),r["replay"]["constants"],len(r["declared"]),"OK, absent headline rejected")
PY
)
check_source "$pin" Rule30Submission headlines.txt portal
check_source "$kit" Ruliology.CellularAutomata.Rule30DiagonalReversal kit-headlines.txt kit
