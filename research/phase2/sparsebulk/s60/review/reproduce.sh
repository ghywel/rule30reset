#!/usr/bin/env bash
# S60 review. Build a trial in a fresh directory. No network or posting.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=${KIT:-"$here/../../../../../Rule30PrizeKit"}
base=f7e50ffedabd851f193436087b6ff0155e5e49bf
work=$(mktemp -d "${TMPDIR:-/tmp}/s60-review.XXXXXX")
echo "Trial in $work"
cd "$work"
verify() {
  python3 - "$1" "$2" <<'PY'
import hashlib, pathlib, sys
h = hashlib.sha256(pathlib.Path(sys.argv[2]).read_bytes()).hexdigest()
if h != sys.argv[1]:
    raise ValueError((h,sys.argv[1]))
print(h,sys.argv[2])
PY
}
verify d34f1382650149fd213117decb63be65e34e90df900c0fd79df9054b4efafdf4 "$here/../S60-packet-a.zip"
unzip -q "$here/../S60-packet-a.zip"
cd S60-packet-a
shasum -a 256 -c SHA256SUMS > ../verified.txt
mv SHA256SUMS ORIGINAL-SHA256SUMS
# Leave no stale notebook, posting controls or receipts in the trial directory.
mkdir ../original
mv packet/{post.sh,post.wl,pins.json,build.json,essay.nb,receipts} ../original/
sed "s/ *$//" build/gen.py > gen.tmp
mv gen.tmp build/gen.py
for patch in generator diagnostics exhibits; do git apply --ignore-space-change "$here/$patch.patch"; done
cd ..
mkdir trial-kit
git -C "$kit" archive "$base" lean | tar -x -C trial-kit
cd trial-kit
git apply ../S60-packet-a/kit/s60-kit.patch
git apply "$here/reuse.patch"
git apply "$here/thresholds.patch"
cd ..
b="$work/S60-packet-a/build"
p="$work/S60-packet-a/packet"
cxx=${CXX:-c++}
"$cxx" -std=c++20 -O3 "$here/symbolic.cpp" -o symbolic
./symbolic 24 "$here/automaton24.txt" mini24 17
verify fada003e4a4579dcb1a18da7777eaf00e8b79fe7a6098692b2dce5a305321001 mini24
out="trial-kit/lean/Ruliology/CellularAutomata/Rule30Certificates/GateCover.lean"
python3 "$b/gen.py" mini24 "$out"
verify c0d8b9ccb4dbe9cbf706e33abdc97cd3971d2341b3f7bac72f170d557f1b324d "$out"
for h in "$b/heads_portal.txt" "$p/headlines.txt" "$work/S60-packet-a/kit/headlines.txt"; do
  sed 's/one_in_twentynine/one_in_thirty/g' "$h" > heads.tmp
  mv heads.tmp "$h"
done
cp "$here/Control24.lean" "$b/Control.lean"
if [[ ${1:-} == --full ]]; then
  "$cxx" -std=c++20 -O3 "$b/gatef.cpp" -o gatef
  "$cxx" -std=c++20 -O3 "$here/allcheck.cpp" -o allcheck
  ./gatef 24 all24 -1
  ./allcheck all24
  python3 "$here/rate.py" all24
  ./gatef 24 g24 35
  python3 "$here/rate.py" g24
  "$cxx" -std=c++20 -O3 "$b/typical.cpp" -o sample
  ./sample 20000 40 4000 | tail -3
fi
cd trial-kit/lean
ca=Ruliology.CellularAutomata
lake build "$ca.Rule30WesternGateCount" "$ca.Rule30WesternLegalBudget" > "$work/build.log" || { tail -25 "$work/build.log"; exit 1; }
tail -2 "$work/build.log"
export LEAN_PATH="$PWD/.lake/build/lib/lean"
lean -DwarningAsError=true "$b/Control.lean"
mods="$(cut -d' ' -f1 "$b/reach.txt" | sort -u | paste -sd, -),$ca.Rule30DrivenRightCode"
lean --run "$b/reach.lean" "$mods" $(sed "s/^/$ca./" "$b/heads_portal.txt") > "$work/reach.txt"
python3 -I "$b/portal_form.py" "$PWD" "$work/reach.txt" > "$p/Rule30Submission.lean"
verify 1e90263f9b0d518b988625d00d3fc22ffe830817efe80c61a79dd4ec96a83b56 "$p/Rule30Submission.lean"
python3 -I "$b/claudeM5_fill_essay.py" "$b/essay-draft.md" "$p"
verify 9da6d7876c987dca99233dfb09e534c561e41b1a57dfda15db55060caee76bcd "$p/essay.md"
echo "Trial complete in $work. Catalogue, PR text and posting packet still belong to assembly."
