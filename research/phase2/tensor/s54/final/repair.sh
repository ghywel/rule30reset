#!/usr/bin/env bash
# Supply an empty scratch path and the freshly built verifier clone. No submission.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../.." && pwd)
pin=$(cd "$2" && pwd)
test "$(git -C "$pin" rev-parse HEAD)" = 5fb591588cfa869bfdc47946799b5ddd70a903d1
git -C "$pin" diff --quiet HEAD -- lean Check.lean
zip="$here/../S54-packet-c.zip"
test "$(shasum -a 256 "$zip" | cut -d' ' -f1)" = f9c2c928fe3c0e98965ae601f0106fb1d2bc2e6c7595da168ba1efa57cf40f6b
mkdir "$1"
out=$(cd "$1" && pwd)
unzip -q "$zip" -d "$out"
cd "$out"
mv S54-packet-c S54-packet-c-reviewed
p="$out/S54-packet-c-reviewed"
(cd "$p" && shasum -a 256 -c SHA256SUMS > "$out/original-checks.txt")
python3 -I - "$p/build/essay-draft.md" <<'PY'
from pathlib import Path
import sys
f = Path(sys.argv[1])
t = f.read_text()
old = ' has the same trap.'
new = ' shares the 26 prefixes in Condrey’s set and adds a different prefix, 65607986.'
assert t.count(old) == 1
f.write_text(t.replace(old, new))
PY
python3 -I "$p/build/claudeM5_fill_essay.py" "$p/build/essay-draft.md" "$p/packet"
wolframscript -file "$root/tools/portal/build_notebook.wl" "$p/packet" "$pin"
python3 -I "$p/build/claudeM5_seal.py" "$p" 5fb591588cfa869bfdc47946799b5ddd70a903d1 - 1
