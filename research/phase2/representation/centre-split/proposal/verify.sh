#!/bin/bash
# Replay a proposal on an already built verifier checkout. No Wolfram or portal calls.
# Arguments: CHECKOUT NEW_OUTPUT_DIRECTORY [--original]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
pin=5fb591588cfa869bfdc47946799b5ddd70a903d1
test "$(git -C "$kit" rev-parse HEAD)" = "$pin"
git -C "$kit" diff --quiet HEAD -- Check.lean lean
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
python3 -I "$here/preflight.py" "${@:2}"
lp=$(cd "$kit/lean" && lake env printenv LEAN_PATH)
cd "$2"
export LEAN_PATH="$PWD:$lp"
shasum -a 256 Rule30Submission.lean headlines.txt
lean -DwarningAsError=true -o Rule30Submission.olean Rule30Submission.lean
args=()
while read -r h; do args+=("--headline" "$h"); done < headlines.txt
lean --run "$kit/Check.lean" Rule30Submission --claim partial "${args[@]}" > result.log
python3 - <<'PY'
import json
from pathlib import Path
text = Path('result.log').read_text()
report = json.loads(text[text.index('{"claim"'):])
names = Path('headlines.txt').read_text().splitlines()
assert 0 < len(names) <= 20 and len(names) == len(set(names))
assert report['verdict'] == 'pass' and report['claim'] == 'partial'
assert report['importsStatements'] and report['replay']['ok']
assert report['newAxioms'] == [] and all(d['standardAxioms'] for d in report['declared'])
assert [d['name'] for d in report['headlines'] if d['ok']] == names
print(len(names), 'headlines passed.', report['replay']['constants'], 'replayed constants.')
PY
leanchecker Rule30Submission
